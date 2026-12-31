//! Audited `wasm32` host-boundary glue: exported entry points and `extern fn` host imports.
//!
//! A `.qme` program is checked under the assumption that every value has its declared type:
//! `Nat` is non-negative, a `{ x: T | pred }` parameter satisfies `pred`, a `Bool` is `0` or `1`.
//! Inside `.qme` code the checker discharges those facts at each call site. A Wasm host is not
//! checked, so this glue re-establishes them dynamically at the only two places untrusted
//! values enter:
//!
//! - **export parameters** (host calls into `.qme`), and
//! - **import results** (`.qme` calls an `extern fn` implemented by the host).
//!
//! A value that violates its declared type traps the instance (`unreachable`) before any
//! `.qme` code observes it, so range proofs that elided an overflow check (ADR-030) and every
//! other refinement-derived fact keep holding in the compiled module.
//!
//! Only plain scalars cross the boundary:
//!
//! | `.qme` type                         | Wasm type | Validation on the way in            |
//! | :---------------------------------- | :-------- | :---------------------------------- |
//! | `Int`, `I64`                        | `i64`     | none (`Int` at `i128` width widens) |
//! | `Nat`, `U8`, `U32`, `U64`, `Usize`  | `i64`     | must fit the unsigned range         |
//! | `Bool`                              | `i32`     | must be `0` or `1`                  |
//! | `Float`                             | `f64`     | none                                |
//!
//! The only `unsafe` token emitted is the `unsafe extern "C"` import block itself; its items
//! are declared `safe fn` because a Wasm import taking and returning scalars cannot violate
//! memory safety, and every result is validated before use. All `.qme` user code stays under
//! `#[forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

use crate::codegen_rust::IntWidth;
use crate::lang::ast::{BinOp, Expr, ExternFnDecl, FnDecl, Item, Program, TypeExpr, TypeKind, UnOp};
use std::fmt::Write as _;

/// Scalar categories that may cross the host boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Int,
    Nat,
    I64,
    U8,
    U32,
    U64,
    Usize,
    Bool,
    Float,
}

impl Scalar {
    /// Wasm-level (`extern "C"`) Rust type.
    fn abi_ty(self) -> &'static str {
        match self {
            Self::Bool => "i32",
            Self::Float => "f64",
            _ => "i64",
        }
    }

    /// Rust type the Rust backend lowers this `.qme` type to.
    fn rust_ty(self, int_ty: &'static str) -> &'static str {
        match self {
            Self::Int | Self::Nat => int_ty,
            Self::I64 => "i64",
            Self::U8 => "u8",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::Usize => "usize",
            Self::Bool => "bool",
            Self::Float => "f64",
        }
    }

    fn is_integer(self) -> bool {
        !matches!(self, Self::Bool | Self::Float)
    }
}

/// A boundary type: its scalar category plus every refinement predicate wrapped around it.
struct BoundaryTy<'a> {
    scalar: Scalar,
    refinements: Vec<(&'a str, &'a Expr)>,
}

fn boundary_ty<'a>(ty: &'a TypeExpr, what: &str) -> Result<BoundaryTy<'a>, String> {
    let mut refinements = Vec::new();
    let mut cur = ty;
    while let TypeKind::Refined { var, base, pred } = &cur.kind {
        refinements.push((var.as_str(), pred.as_ref()));
        cur = base;
    }
    let scalar = match cur.kind {
        TypeKind::Int => Scalar::Int,
        TypeKind::Nat => Scalar::Nat,
        TypeKind::I64 => Scalar::I64,
        TypeKind::U8 => Scalar::U8,
        TypeKind::U32 => Scalar::U32,
        TypeKind::U64 => Scalar::U64,
        TypeKind::Usize => Scalar::Usize,
        TypeKind::Bool => Scalar::Bool,
        TypeKind::Float => Scalar::Float,
        _ => {
            return Err(format!(
                "{what} has a type that cannot cross the host boundary (only `Int`, `Nat`, fixed-width integers, `Bool` and `Float` can)"
            ));
        }
    };
    if !refinements.is_empty() && !scalar.is_integer() {
        return Err(format!(
            "{what} has a refinement on a non-integer type, which cannot be validated at the host boundary"
        ));
    }
    Ok(BoundaryTy { scalar, refinements })
}

/// Translates an integer refinement predicate to a Rust `bool` expression over `{var}_wide`
/// (an `i128`). Arithmetic is checked: an intermediate overflow makes the predicate false, so
/// the value is rejected rather than accepted on a wrapped result.
fn pred_bool(expr: &Expr, var: &str, wide: &str) -> Result<String, String> {
    match expr {
        Expr::Bool(b, _) => Ok(b.to_string()),
        Expr::Unary { op: UnOp::Not, operand, .. } => {
            Ok(format!("(!{})", pred_bool(operand, var, wide)?))
        }
        Expr::Binary { op, lhs, rhs, .. } => match op {
            BinOp::And | BinOp::Or => {
                let sym = if matches!(op, BinOp::And) { "&&" } else { "||" };
                Ok(format!("({} {sym} {})", pred_bool(lhs, var, wide)?, pred_bool(rhs, var, wide)?))
            }
            BinOp::Implies => {
                Ok(format!("(!{} || {})", pred_bool(lhs, var, wide)?, pred_bool(rhs, var, wide)?))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => Ok(format!(
                "matches!(({}, {}), (Some(__a), Some(__b)) if __a {op} __b)",
                pred_int(lhs, var, wide)?,
                pred_int(rhs, var, wide)?
            )),
            _ => Err(format!("operator `{op}` is not supported in a boundary refinement")),
        },
        other => Err(format!("`{other}` is not supported in a boundary refinement")),
    }
}

/// Translates an integer term to a Rust `Option<i128>` expression (`None` on overflow).
fn pred_int(expr: &Expr, var: &str, wide: &str) -> Result<String, String> {
    match expr {
        Expr::Int(n, _) => Ok(format!("Some({n}_i128)")),
        Expr::Var(name, _) if name == var => Ok(format!("Some({wide})")),
        Expr::Var(name, _) => Err(format!(
            "refinement mentions `{name}`; a boundary refinement may only mention its own variable `{var}` and integer literals"
        )),
        Expr::Unary { op: UnOp::Neg, operand, .. } => {
            Ok(format!("{}.and_then(i128::checked_neg)", pred_int(operand, var, wide)?))
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let method = match op {
                BinOp::Add => "checked_add",
                BinOp::Sub => "checked_sub",
                BinOp::Mul => "checked_mul",
                _ => return Err(format!("operator `{op}` is not supported in a boundary refinement")),
            };
            Ok(format!(
                "{}.zip({}).and_then(|(__a, __b)| __a.{method}(__b))",
                pred_int(lhs, var, wide)?,
                pred_int(rhs, var, wide)?
            ))
        }
        other => Err(format!("`{other}` is not supported in a boundary refinement")),
    }
}

/// Statements converting untrusted ABI value `{name}` into a validated `.qme` value bound to
/// `{name}` (shadowing), trapping on any violation of the declared type.
fn emit_inbound(
    out: &mut String,
    name: &str,
    ty: &BoundaryTy<'_>,
    int_ty: &'static str,
    what: &str,
) -> Result<(), String> {
    let rust_ty = ty.scalar.rust_ty(int_ty);
    match ty.scalar {
        Scalar::Float => {}
        Scalar::Bool => {
            let _ = writeln!(
                out,
                "    let {name}: bool = match {name} {{ 0 => false, 1 => true, _ => __qme_host_trap() }};"
            );
        }
        Scalar::Int | Scalar::I64 => {
            let _ = writeln!(out, "    let {name}: {rust_ty} = {name} as {rust_ty};");
        }
        Scalar::Nat => {
            let _ = writeln!(out, "    if {name} < 0 {{ __qme_host_trap() }}");
            let _ = writeln!(out, "    let {name}: {rust_ty} = {name} as {rust_ty};");
        }
        Scalar::U8 | Scalar::U32 | Scalar::U64 | Scalar::Usize => {
            let _ = writeln!(
                out,
                "    let {name}: {rust_ty} = match <{rust_ty}>::try_from({name}) {{ Ok(v) => v, Err(_) => __qme_host_trap() }};"
            );
        }
    }
    for (var, pred) in &ty.refinements {
        let wide = format!("__{name}_wide");
        let cond = pred_bool(pred, var, &wide).map_err(|e| format!("{what}: {e}"))?;
        let _ = writeln!(out, "    let {wide}: i128 = {name} as i128;");
        let _ = writeln!(out, "    if !{cond} {{ __qme_host_trap() }}");
    }
    Ok(())
}

/// Expression converting trusted `.qme` value `{expr}` to its ABI representation. A value
/// that does not fit `i64` (only possible for `Int`/`Nat` at `i128` width, or huge `U64`)
/// traps instead of being truncated.
fn outbound(expr: &str, scalar: Scalar) -> String {
    match scalar {
        Scalar::Float => expr.to_string(),
        Scalar::Bool => format!("({expr}) as i32"),
        Scalar::I64 => expr.to_string(),
        _ => format!(
            "match i64::try_from({expr}) {{ Ok(v) => v, Err(_) => __qme_host_trap() }}"
        ),
    }
}

fn rust_ident(name: &str) -> String {
    // `.qme` identifiers that are Rust keywords are emitted raw by the Rust backend.
    const KW: &[&str] = &[
        "as", "async", "await", "box", "const", "crate", "dyn", "extern", "final", "gen", "impl",
        "loop", "macro", "mod", "move", "mut", "override", "priv", "pub", "ref", "static",
        "super", "trait", "try", "type", "typeof", "unsafe", "unsized", "use", "virtual",
        "where", "yield",
    ];
    if KW.contains(&name) { format!("r#{name}") } else { name.to_string() }
}

/// Options for [`emit_host_glue`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostGlueOptions {
    /// Integer width the user module was emitted with.
    pub int_width: IntWidth,
    /// `.qme` function names to export under their own names.
    pub exports: Vec<String>,
    /// Rust module path of the emitted user module (e.g. `__qme_mod`).
    pub user_module: String,
    /// Wasm import module name for `extern fn` declarations.
    pub import_module: String,
}

/// Emits the crate-root glue for a host-driven `wasm32` module: the `__qme_host` import shim
/// (one validated wrapper per `extern fn`) and one validated `extern "C"` export per entry in
/// [`HostGlueOptions::exports`]. Fails closed on any signature it cannot validate.
pub fn emit_host_glue(program: &Program, opts: &HostGlueOptions) -> Result<String, String> {
    let int_ty: &'static str = match opts.int_width {
        IntWidth::I64 => "i64",
        IntWidth::I128 => "i128",
    };
    let mut out = String::new();
    out.push_str(
        "// On wasm32 a bare `unreachable` trap aborts the instance; elsewhere (host-side unit tests) it panics.\n#[cold]\n#[inline(never)]\nfn __qme_host_trap() -> ! {\n    #[cfg(target_arch = \"wasm32\")]\n    core::arch::wasm32::unreachable();\n    #[cfg(not(target_arch = \"wasm32\"))]\n    panic!(\"qme host boundary violation\");\n}\n\n",
    );

    let externs: Vec<&ExternFnDecl> = program
        .items
        .iter()
        .filter_map(|i| if let Item::ExternFn(ef) = i { Some(ef) } else { None })
        .collect();
    if !externs.is_empty() {
        emit_imports(&mut out, &externs, int_ty, &opts.import_module)?;
    }

    if opts.exports.is_empty() {
        return Err("no functions to export (pass at least one `--export <fn>`)".to_string());
    }
    let mut seen = std::collections::BTreeSet::new();
    for name in &opts.exports {
        if !seen.insert(name.as_str()) {
            return Err(format!("`{name}` is exported more than once"));
        }
        if externs.iter().any(|ef| ef.name == *name) {
            return Err(format!("`{name}` is an `extern fn` import and cannot also be exported"));
        }
        let func = program
            .items
            .iter()
            .find_map(|i| match i {
                Item::Fn(f) if f.name == *name => Some(f),
                _ => None,
            })
            .ok_or_else(|| format!("cannot export `{name}`: no such function"))?;
        emit_export(&mut out, func, int_ty, &opts.user_module)?;
    }
    Ok(out)
}

fn emit_imports(
    out: &mut String,
    externs: &[&ExternFnDecl],
    int_ty: &'static str,
    import_module: &str,
) -> Result<(), String> {
    let mut decls = String::new();
    let mut wrappers = String::new();
    for ef in externs {
        let what = |part: &str| format!("extern fn `{}` {part}", ef.name);
        if !ef.effects.is_empty() {
            return Err(what("declares effects and cannot be a host import"));
        }
        let mut abi_params = Vec::new();
        let mut rust_params = Vec::new();
        let mut call_args = Vec::new();
        for p in &ef.params {
            let bt = boundary_ty(&p.ty, &what(&format!("parameter `{}`", p.name)))?;
            let ident = rust_ident(&p.name);
            abi_params.push(format!("{ident}: {}", bt.scalar.abi_ty()));
            rust_params.push(format!("{ident}: {}", bt.scalar.rust_ty(int_ty)));
            call_args.push(outbound(&ident, bt.scalar));
        }
        let ret = if matches!(ef.ret_ty.kind, TypeKind::Unit) {
            None
        } else {
            Some(boundary_ty(&ef.ret_ty, &what("result"))?)
        };
        let import_ident = format!("__import_{}", ef.name);
        let abi_ret = ret.as_ref().map_or(String::new(), |r| format!(" -> {}", r.scalar.abi_ty()));
        let _ = writeln!(
            decls,
            "        #[link_name = {:?}]\n        safe fn {import_ident}({}){abi_ret};",
            ef.name,
            abi_params.join(", ")
        );
        let rust_ret =
            ret.as_ref().map_or(String::new(), |r| format!(" -> {}", r.scalar.rust_ty(int_ty)));
        let _ = writeln!(
            wrappers,
            "    #[inline]\n    pub fn {}({}){rust_ret} {{",
            rust_ident(&ef.name),
            rust_params.join(", ")
        );
        for (p, arg) in ef.params.iter().zip(&call_args) {
            let _ = writeln!(wrappers, "    let {}_abi = {arg};", p.name);
        }
        let abi_args: Vec<String> = ef.params.iter().map(|p| format!("{}_abi", p.name)).collect();
        match &ret {
            None => {
                let _ = writeln!(wrappers, "    {import_ident}({});", abi_args.join(", "));
            }
            Some(bt) => {
                // The host's answer is untrusted: validate it against the declared result type.
                let _ = writeln!(
                    wrappers,
                    "    let __qme_ret = {import_ident}({});",
                    abi_args.join(", ")
                );
                emit_inbound(&mut wrappers, "__qme_ret", bt, int_ty, &what("result"))?;
                wrappers.push_str("    __qme_ret\n");
            }
        }
        wrappers.push_str("    }\n");
    }
    let _ = write!(
        out,
        "pub mod __qme_host {{\n    use super::__qme_host_trap;\n\n    // SAFETY: scalar-only Wasm imports cannot violate memory safety, so they are declared\n    // `safe`; every result is range- and refinement-checked below before `.qme` code sees it.\n    #[link(wasm_import_module = {import_module:?})]\n    unsafe extern \"C\" {{\n{decls}    }}\n\n{wrappers}}}\n\n"
    );
    Ok(())
}

fn emit_export(
    out: &mut String,
    func: &FnDecl,
    int_ty: &'static str,
    user_module: &str,
) -> Result<(), String> {
    let name = &func.name;
    let what = |part: &str| format!("cannot export `{name}`: {part}");
    if func.is_comptime {
        return Err(what("it is a `comptime fn`"));
    }
    if !func.type_params.is_empty() {
        return Err(what("it is generic"));
    }
    if !func.effects.is_empty() {
        return Err(what(&format!(
            "it has unhandled effects (`! {}`); handle them inside a wrapper function",
            func.effects.join(" + ")
        )));
    }
    if func.ret_ty.is_secret {
        return Err(what("it returns a `secret` value; `declassify_ct` it explicitly first"));
    }
    let mut abi_params = Vec::new();
    let mut body = String::new();
    let mut call_args = Vec::new();
    for p in &func.params {
        if p.grade.is_erased() {
            return Err(what(&format!("parameter `{}` is grade-0 (erased)", p.name)));
        }
        let bt = boundary_ty(&p.ty, &what(&format!("parameter `{}`", p.name)))?;
        let ident = rust_ident(&p.name);
        abi_params.push(format!("{ident}: {}", bt.scalar.abi_ty()));
        emit_inbound(&mut body, &ident, &bt, int_ty, &what(&format!("parameter `{}`", p.name)))?;
        call_args.push(ident);
    }
    let call = format!("{user_module}::{}({})", rust_ident(name), call_args.join(", "));
    let (abi_ret, tail) = if matches!(func.ret_ty.kind, TypeKind::Unit) {
        (String::new(), format!("    {call};\n"))
    } else {
        let bt = boundary_ty(&func.ret_ty, &what("its result"))?;
        (
            format!(" -> {}", bt.scalar.abi_ty()),
            format!("    let __qme_ret = {call};\n    {}\n", outbound("__qme_ret", bt.scalar)),
        )
    };
    let _ = write!(
        out,
        "#[unsafe(export_name = {name:?})]\npub extern \"C\" fn __qme_export_{name}({}){abi_ret} {{\n{body}{tail}}}\n\n",
        abi_params.join(", ")
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::parse_program;

    fn glue(src: &str, exports: &[&str]) -> Result<String, String> {
        let program = parse_program(src).expect("parse");
        emit_host_glue(
            &program,
            &HostGlueOptions {
                int_width: IntWidth::I64,
                exports: exports.iter().map(ToString::to_string).collect(),
                user_module: "__qme_mod".to_string(),
                import_module: "env".to_string(),
            },
        )
    }

    #[test]
    fn exports_validate_nat_bool_unsigned_and_refinements_before_calling_user_code() {
        let g = glue(
            "fn step(n: { n: Nat | n <= 100 }, on: Bool, b: U8, x: Float) -> Int { 0 }\n",
            &["step"],
        )
        .expect("glue");
        assert!(g.contains("#[unsafe(export_name = \"step\")]"));
        assert!(g.contains("pub extern \"C\" fn __qme_export_step(n: i64, on: i32, b: i64, x: f64) -> i64"));
        assert!(g.contains("if n < 0 { __qme_host_trap() }"));
        assert!(g.contains("match on { 0 => false, 1 => true, _ => __qme_host_trap() }"));
        assert!(g.contains("match <u8>::try_from(b)"));
        assert!(g.contains("(Some(__n_wide), Some(100_i128)), (Some(__a), Some(__b)) if __a <= __b"));
        // Validation precedes the call into user code.
        assert!(g.find("__qme_host_trap() }").unwrap() < g.find("__qme_mod::step(").unwrap());
    }

    #[test]
    fn import_results_are_validated_and_only_the_extern_block_is_unsafe() {
        let g = glue(
            "extern fn host_rand(bound: Nat) -> { r: Nat | r < 6 };\nextern fn host_draw(x: Int, on: Bool);\nfn roll() -> Nat { host_rand(6) }\n",
            &["roll"],
        )
        .expect("glue");
        assert!(g.contains("#[link(wasm_import_module = \"env\")]\n    unsafe extern \"C\" {"));
        assert!(g.contains("#[link_name = \"host_rand\"]\n        safe fn __import_host_rand(bound: i64) -> i64;"));
        assert!(g.contains("safe fn __import_host_draw(x: i64, on: i32);"));
        assert!(g.contains("if __qme_ret < 0 { __qme_host_trap() }"));
        assert!(g.contains("(Some(____qme_ret_wide), Some(6_i128)), (Some(__a), Some(__b)) if __a < __b"));
        assert_eq!(g.matches("unsafe").count(), 2, "one `unsafe extern` + one `#[unsafe(export_name)]`:\n{g}");
    }

    #[test]
    fn unsupported_boundaries_fail_closed() {
        let cases: [(&str, &[&str], &str); 8] = [
            ("fn f(a: Array<Int, 4>) -> Int { 0 }\n", &["f"], "cannot cross the host boundary"),
            ("fn f() -> (Int, Int) { (0, 0) }\n", &["f"], "cannot cross the host boundary"),
            ("fn f<T>(x: Int) -> Int { x }\n", &["f"], "generic"),
            ("effect E : LinearOneShot { op o() -> Int }\nfn f(c: Cap<E>) -> Int ! E { 0 }\n", &["f"], "unhandled effects"),
            ("fn f(k: Int, n: { n: Int | n < k }) -> Int { n }\n", &["f"], "may only mention its own variable"),
            ("fn f(n: { n: Int | n / 2 < 5 }) -> Int { n }\n", &["f"], "not supported in a boundary refinement"),
            ("fn f() -> Int { 0 }\n", &["g"], "no such function"),
            ("extern fn h(a: Array<Int, 4>) -> Int;\nfn f() -> Int { 0 }\n", &["f"], "cannot cross the host boundary"),
        ];
        for (src, exports, needle) in cases {
            let err = glue(src, exports).expect_err(src);
            assert!(err.contains(needle), "`{src}` -> {err}");
        }
        assert!(glue("fn f() -> Int { 0 }\n", &[]).is_err());
        assert!(glue("fn f() -> Int { 0 }\n", &["f", "f"]).is_err());
        assert!(glue("fn f() -> secret Int { 0 }\n", &["f"]).unwrap_err().contains("secret"));
    }
}
