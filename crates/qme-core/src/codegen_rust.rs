//! Zero-Overhead Grade-0-Erased Native Rust Backend for Core-QME.
//!
//! Lowers statically checked `.qme` programs into safe (`#![forbid(unsafe_code)]`),
//! idiomatic Rust source suitable for ahead-of-time compilation with
//! `rustc -C opt-level=3 -C target-cpu=native`:
//!
//! - **Grade-0 Erasure (`0 B` overhead):** Drops all `obs { ... }`, `proof { ... }`,
//!   `spec`, `zoom`, `zoom_chain`, `effect`, and grade-0 bindings prior to emission,
//!   ensuring byte-for-byte identical Rust source and `.text` machine code with or
//!   without observational probes.
//! - **Read-Only vs. Owned Parameter Analysis:** Fixed-point interprocedural analysis
//!   lowers non-mutated, non-escaping `Array` / `Struct` / `Enum` parameters to zero-copy
//!   borrows (`&[T]`, `&Struct`, `&Enum`).
//! - **Backward Place-Level Liveness:** Moves owned values directly at call sites and
//!   assignments when dead afterward, emitting `.clone()` only when a binding or field
//!   is live past the move.
//! - **Perceus `unique` In-Place Mutation:** Lowers `h = h.set_inplace(i, v)` and
//!   `h[i] = v` directly into in-place slice/vector index writes with zero allocations.
//! - **Recursive ADT Boxing & Stable Two-Phase Pattern Matching:** Automatically detects
//!   direct recursive `enum` cycles, wraps recursive payload fields in `Box<Enum>`, and
//!   compiles arbitrary nested patterns over boxed enums into zero-clone stable Rust.

#![forbid(unsafe_code)]

use crate::effects::ControlFlowLinearity;
use crate::lang::ast::{
    BinOp, Block, EffectDecl, EnumDecl, Expr, ExternFnDecl, FnDecl, HandlerOpClause, Item,
    MatchArm, Pattern, Program, Stmt, StructDecl, TypeExpr, TypeKind, UnOp,
};
use crate::lang::checker::check_program;
use crate::lang::comptime::fold_comptime_program;
use crate::lang::eval::erase_fn_grade0;
use crate::lang::parser::parse_program;
use crate::modes::{Linearity, Uniqueness};
use crate::qtt::Grade;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Target machine integer width for Core-QME `Int` and `Nat` values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntWidth {
    I64,
    I128,
}

impl IntWidth {
    fn rust_type(self) -> &'static str {
        match self {
            Self::I64 => "i64",
            Self::I128 => "i128",
        }
    }
}

/// Configuration options for the Core-QME native Rust backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustCodegenOptions {
    pub int_width: IntWidth,
    pub fold_comptime: bool,
    pub emit_forbid_unsafe: bool,
}

impl Default for RustCodegenOptions {
    fn default() -> Self {
        Self {
            int_width: IntWidth::I64,
            fold_comptime: true,
            emit_forbid_unsafe: true,
        }
    }
}

/// Output artifact produced by the Core-QME native Rust backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedRust {
    pub rust_source: String,
    pub erased_obs_stmts: usize,
    pub folded_comptime_calls: usize,
    pub sha256_hex: String,
}

/// Parses, statically checks (fail-closed), erases Grade-0 constructs, optionally folds
/// `comptime fn` calls, and emits safe native Rust source from `.qme` source text.
pub fn emit_rust_from_source(src: &str, opts: &RustCodegenOptions) -> Result<EmittedRust, String> {
    emit_rust_from_source_mode(src, opts, false)
}

/// Optional `#![no_std]` (`core` + `alloc`) variant of [`emit_rust_from_source`].
///
/// Fails closed if the program uses `! IO` host builtins (`print_*`, `read_file`, `write_file`)
/// or `extern fn` hooks that require `std`. Emits a module that compiles cleanly inside a
/// `#![no_std]` + `extern crate alloc;` crate (e.g., via [`emit_wasm_no_std_crate`]).
pub fn emit_rust_no_std_from_source(
    src: &str,
    opts: &RustCodegenOptions,
) -> Result<EmittedRust, String> {
    emit_rust_from_source_mode(src, opts, true)
}

fn emit_rust_from_source_mode(
    src: &str,
    opts: &RustCodegenOptions,
    no_std: bool,
) -> Result<EmittedRust, String> {
    let program = parse_program(src).map_err(|e| format!("parse error at {}: {}", e.span, e.message))?;
    let report = check_program(&program);
    if !report.is_ok() {
        let diag_lines: Vec<String> = report.diagnostics.iter().map(ToString::to_string).collect();
        return Err(format!(
            "static check failed ({} diagnostic(s)):\n{}",
            diag_lines.len(),
            diag_lines.join("\n")
        ));
    }
    emit_rust_program_mode(&program, opts, no_std)
}

/// Erases Grade-0 constructs, optionally folds `comptime fn` calls, and emits safe native
/// Rust source from an already-parsed (and checked) [`Program`].
pub fn emit_rust_program(program: &Program, opts: &RustCodegenOptions) -> Result<EmittedRust, String> {
    emit_rust_program_mode(program, opts, false)
}

/// Optional `#![no_std]` (`core` + `alloc`) variant of [`emit_rust_program`].
pub fn emit_rust_no_std_program(
    program: &Program,
    opts: &RustCodegenOptions,
) -> Result<EmittedRust, String> {
    emit_rust_program_mode(program, opts, true)
}

fn emit_rust_program_mode(
    program: &Program,
    opts: &RustCodegenOptions,
    no_std: bool,
) -> Result<EmittedRust, String> {
    // Step 1: Count Grade-0 / Obs_0 constructs before erasure.
    let erased_obs_stmts = count_grade0_in_program(program);

    // Step 2: Optional pure `TS` comptime folding BEFORE erasing `proof { decreases ...; }`
    // hints so `fold_comptime_program` can verify `TS` termination on `while` loops in
    // `comptime fn`s (e.g. `ntt_kyber.qme::mod_pow`).
    let (folded_program, folded_comptime_calls) = if opts.fold_comptime {
        let fold_report = fold_comptime_program(program);
        if !fold_report.is_ok() {
            let diag_lines: Vec<String> = fold_report
                .diagnostics
                .iter()
                .map(ToString::to_string)
                .collect();
            return Err(format!(
                "comptime folding failed ({} diagnostic(s)):\n{}",
                diag_lines.len(),
                diag_lines.join("\n")
            ));
        }
        (fold_report.program, fold_report.folded_calls.len())
    } else {
        (program.clone(), 0)
    };

    // Step 3: Erase all Grade-0 constructs (`obs`, `proof`, grade-0 bindings) and drop
    // `spec`/`zoom`/`zoom_chain` items BEFORE Rust codegen so observational probes produce
    // byte-for-byte identical Rust source and `.text` machine code (`0 B` overhead).
    // Preserve `Effect` and `ExternFn` declarations for compiled algebraic effect lowering.
    let mut erased_items = Vec::new();
    for item in &folded_program.items {
        match item {
            Item::Struct(st) => erased_items.push(Item::Struct(st.clone())),
            Item::Enum(en) => erased_items.push(Item::Enum(en.clone())),
            Item::Effect(eff) => erased_items.push(Item::Effect(eff.clone())),
            Item::ExternFn(ef) => erased_items.push(Item::ExternFn(ef.clone())),
            Item::Fn(func) => {
                if !func.ret_ty.is_view() {
                    erased_items.push(Item::Fn(erase_fn_grade0(func)));
                }
            }
            Item::Spec(_) | Item::Zoom(_) | Item::ZoomChain(_) => {}
        }
    }
    let final_program = Program {
        items: erased_items,
        expected_errors: Vec::new(),
    };

    // Step 4: Emit deterministic, zero-overhead Rust source.
    let emitter = RustEmitter::new(&final_program, opts, no_std);
    let rust_source = emitter.emit_module()?;
    let sha256_hex = sha256_hex(rust_source.as_bytes());

    Ok(EmittedRust {
        rust_source,
        erased_obs_stmts,
        folded_comptime_calls,
        sha256_hex,
    })
}

/// Assembles one or more `#![no_std]` emitted Core-QME modules into a complete standalone
/// `wasm32-unknown-unknown` `#![no_std]` + `extern crate alloc;` crate source.
///
/// The audited `WASM_NO_STD_RUNTIME_SHIM` allocator + `unreachable()` panic handler is
/// isolated inside `mod __qme_runtime_tcb`, while every generated user `.qme` module
/// remains strictly wrapped in `#[forbid(unsafe_code)]`.
pub fn emit_wasm_no_std_crate(modules: &[(&str, &str)], entry_body_rust: &str) -> String {
    let mut out = String::new();
    out.push_str("#![no_std]\n");
    out.push_str("#![allow(dead_code, unused_variables, unused_parens, unused_mut, unreachable_code, non_camel_case_types, clippy::all)]\n");
    out.push_str("extern crate alloc;\n");
    out.push_str("use alloc::{boxed::Box, format, string::{String, ToString}, vec, vec::Vec};\n");
    out.push_str(crate::runtime_tcb::wasm_alloc::WASM_NO_STD_RUNTIME_SHIM);
    out.push('\n');

    for (mod_name, body) in modules {
        out.push_str("#[forbid(unsafe_code)]\n");
        let _ = writeln!(out, "pub mod {mod_name} {{");
        for line in body.lines() {
            let trimmed = line.trim();
            if trimmed == "#![forbid(unsafe_code)]" || trimmed.starts_with("#![allow(") {
                continue;
            }
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("}\n\n");
    }

    out.push_str(entry_body_rust);
    if !entry_body_rust.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// Emits a complete standalone Rust binary source file by appending a `fn main()` harness
/// around the emitted Core-QME module.
pub fn emit_rust_binary_source(
    src: &str,
    main_body_rust: &str,
    opts: &RustCodegenOptions,
) -> Result<EmittedRust, String> {
    let mut emitted = emit_rust_from_source(src, opts)?;
    emitted.rust_source.push_str("\nfn main() {\n");
    for line in main_body_rust.lines() {
        if line.is_empty() {
            emitted.rust_source.push('\n');
        } else {
            emitted.rust_source.push_str("    ");
            emitted.rust_source.push_str(line);
            emitted.rust_source.push('\n');
        }
    }
    emitted.rust_source.push_str("}\n");
    emitted.sha256_hex = sha256_hex(emitted.rust_source.as_bytes());
    Ok(emitted)
}

// ============================================================================
// Grade-0 Statement & Expression Counter (for EmittedRust telemetry)
// ============================================================================

fn count_grade0_in_program(program: &Program) -> usize {
    let mut count = 0usize;
    for item in &program.items {
        if let Item::Fn(f) = item {
            count += count_grade0_in_block(&f.body);
        }
    }
    count
}

fn count_grade0_in_block(block: &Block) -> usize {
    let mut count = 0usize;
    for stmt in &block.stmts {
        match stmt {
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => {
                count += 1;
            }
            Stmt::Let {
                grade, ty, value, ..
            }
            | Stmt::LetTuple {
                grade, ty, value, ..
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(TypeExpr::is_view) {
                    count += 1;
                } else {
                    count += count_grade0_in_expr(value);
                }
            }
            Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. } => {
                count += count_grade0_in_expr(value);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                count += count_grade0_in_expr(index) + count_grade0_in_expr(value);
            }
            Stmt::Defer { cleanup, body, .. } => {
                count += count_grade0_in_expr(cleanup) + count_grade0_in_block(body);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                count += count_grade0_in_expr(start)
                    + count_grade0_in_expr(end)
                    + count_grade0_in_block(body);
            }
            Stmt::While { cond, body, .. } => {
                count += count_grade0_in_expr(cond) + count_grade0_in_block(body);
            }
            Stmt::Loop { body, .. } => {
                count += count_grade0_in_block(body);
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                count += count_grade0_in_expr(cond) + count_grade0_in_block(then_block);
                if let Some(eb) = else_block {
                    count += count_grade0_in_block(eb);
                }
            }
            Stmt::Expr { expr, .. } => {
                count += count_grade0_in_expr(expr);
            }
        }
    }
    if let Some(tail) = &block.tail_expr {
        count += count_grade0_in_expr(tail);
    }
    count
}

fn count_grade0_in_expr(expr: &Expr) -> usize {
    match expr {
        Expr::ObsProbe { .. } | Expr::ObsDiagram { .. } | Expr::DefEq { .. } => 1,
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::Forall { .. }
        | Expr::Exists { .. } => 0,
        Expr::Binary { lhs, rhs, .. } => count_grade0_in_expr(lhs) + count_grade0_in_expr(rhs),
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => count_grade0_in_expr(operand),
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => args.iter().map(count_grade0_in_expr).sum(),
        Expr::MethodCall { receiver, args, .. } => {
            count_grade0_in_expr(receiver) + args.iter().map(count_grade0_in_expr).sum::<usize>()
        }
        Expr::Index { base, index, .. } => count_grade0_in_expr(base) + count_grade0_in_expr(index),
        Expr::StructLit { fields, base, .. } => {
            base.as_deref().map_or(0, count_grade0_in_expr)
                + fields
                    .iter()
                    .map(|(_, v)| count_grade0_in_expr(v))
                    .sum::<usize>()
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            count_grade0_in_expr(scrutinee)
                + arms
                    .iter()
                    .map(|a| {
                        a.guard.as_ref().map_or(0, count_grade0_in_expr)
                            + count_grade0_in_expr(&a.body)
                    })
                    .sum::<usize>()
        }
        Expr::Region { body, .. } | Expr::Block(body) => count_grade0_in_block(body),
        Expr::Provide { clauses, body, .. } => {
            clauses
                .iter()
                .map(|c| count_grade0_in_block(&c.body))
                .sum::<usize>()
                + count_grade0_in_block(body)
        }
    }
}

// ============================================================================
// Lowered Type System & Metadata
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum LoweredTy {
    Unit,
    Bool,
    Int,
    Float,
    U8,
    U32,
    U64,
    I64,
    Usize,
    Str,
    Cap(String),
    TypeParam(String),
    Array(Box<LoweredTy>),
    Struct(String, Vec<LoweredTy>),
    Enum(String, Vec<LoweredTy>),
    Tuple(Vec<LoweredTy>),
    LazyOnce(Box<LoweredTy>),
    LazyMany(Box<LoweredTy>),
    Stream(Box<LoweredTy>),
    Closure(Vec<LoweredTy>, Box<LoweredTy>),
    Unknown,
}

impl LoweredTy {
    fn is_copy(&self) -> bool {
        match self {
            Self::Unit
            | Self::Bool
            | Self::Int
            | Self::Float
            | Self::U8
            | Self::U32
            | Self::U64
            | Self::I64
            | Self::Usize
            | Self::Unknown => true,
            Self::Tuple(elems) => elems.iter().all(Self::is_copy),
            Self::Str
            | Self::Cap(_)
            | Self::TypeParam(_)
            | Self::Array(_)
            | Self::Struct(_, _)
            | Self::Enum(_, _)
            | Self::LazyOnce(_)
            | Self::LazyMany(_)
            | Self::Stream(_)
            | Self::Closure(_, _) => false,
        }
    }

    fn is_array(&self) -> bool {
        matches!(self, Self::Array(_))
    }

    fn is_fixed_int(&self) -> bool {
        matches!(
            self,
            Self::U8 | Self::U32 | Self::U64 | Self::I64 | Self::Usize
        )
    }

    fn is_unsigned_int(&self) -> bool {
        matches!(self, Self::U8 | Self::U32 | Self::U64 | Self::Usize)
    }

    fn is_any_int(&self) -> bool {
        matches!(self, Self::Int) || self.is_fixed_int()
    }

    fn has_unknown(&self) -> bool {
        match self {
            Self::Unknown
            | Self::LazyOnce(_)
            | Self::LazyMany(_)
            | Self::Stream(_)
            | Self::Closure(_, _) => true,
            Self::Array(e) => e.has_unknown(),
            Self::Struct(_, args) | Self::Enum(_, args) | Self::Tuple(args) => {
                args.iter().any(Self::has_unknown)
            }
            _ => false,
        }
    }

    fn to_owned_rust(&self, int_ty: &str) -> String {
        match self {
            Self::Unit | Self::Unknown => "()".to_string(),
            Self::Bool => "bool".to_string(),
            Self::Int => int_ty.to_string(),
            Self::Float => "f64".to_string(),
            Self::U8 => "u8".to_string(),
            Self::U32 => "u32".to_string(),
            Self::U64 => "u64".to_string(),
            Self::I64 => "i64".to_string(),
            Self::Usize => "usize".to_string(),
            Self::Str => "String".to_string(),
            Self::Cap(eff) => format!("QmeDefaultHandler_{eff}"),
            Self::TypeParam(t) => escape_ident(t),
            Self::Array(elem) => format!("Vec<{}>", elem.to_owned_rust(int_ty)),
            Self::Struct(name, args) | Self::Enum(name, args) => {
                if args.is_empty() {
                    escape_ident(name)
                } else {
                    let arg_s: Vec<String> = args.iter().map(|a| a.to_owned_rust(int_ty)).collect();
                    format!("{}<{}>", escape_ident(name), arg_s.join(", "))
                }
            }
            Self::Tuple(elems) => {
                if elems.is_empty() {
                    "()".to_string()
                } else if elems.len() == 1 {
                    format!("({},)", elems[0].to_owned_rust(int_ty))
                } else {
                    let parts: Vec<String> =
                        elems.iter().map(|e| e.to_owned_rust(int_ty)).collect();
                    format!("({})", parts.join(", "))
                }
            }
            Self::LazyOnce(inner) => format!("impl FnOnce() -> {}", inner.to_owned_rust(int_ty)),
            Self::LazyMany(inner) => format!("impl QmeLazyForce<{}>", inner.to_owned_rust(int_ty)),
            Self::Stream(inner) => {
                format!("impl Iterator<Item = {}>", inner.to_owned_rust(int_ty))
            }
            Self::Closure(params, ret) => {
                let ps: Vec<String> = params.iter().map(|p| p.to_owned_rust(int_ty)).collect();
                format!("impl Fn({}) -> {}", ps.join(", "), ret.to_owned_rust(int_ty))
            }
        }
    }

    fn to_borrowed_rust(&self, int_ty: &str) -> String {
        match self {
            Self::Str => "&str".to_string(),
            Self::Array(elem) => format!("&[{}]", elem.to_owned_rust(int_ty)),
            Self::TypeParam(t) => format!("&{}", escape_ident(t)),
            Self::LazyMany(inner) => {
                format!("&impl QmeLazyForce<{}>", inner.to_owned_rust(int_ty))
            }
            Self::LazyOnce(_) | Self::Stream(_) | Self::Closure(_, _) => self.to_owned_rust(int_ty),
            Self::Struct(_, _) | Self::Enum(_, _) | Self::Tuple(_) => {
                format!("&{}", self.to_owned_rust(int_ty))
            }
            other => other.to_owned_rust(int_ty),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ParamPassMode {
    Copy,
    Borrowed,
    Owned { mutable: bool },
    Cap(String),
}

#[derive(Debug, Clone)]
struct FnSig {
    type_params: Vec<String>,
    params: Vec<(String, LoweredTy, ParamPassMode)>,
    ret_ty: LoweredTy,
    can_abort: bool,
    multishot_effect: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CaptureKind {
    Local,
    /// `&'__qme_h mut T` field on a local LinearOneShot handler struct (`(*self.x)`).
    SelfMutRef,
    /// Read-only `T` (Copy) field on a local LinearOneShot handler struct (`self.x`).
    SelfVal,
    /// Read-only `&'__qme_h T` field on a local LinearOneShot handler struct (`(*self.x)`).
    SelfRef,
    /// `&'__qme_h std::cell::RefCell<T>` field on a local LinearOneShot handler struct.
    SelfCell,
    /// Local `std::cell::RefCell<T>` inside a `provide` body when shared with handler clauses.
    LocalCell(String),
    /// `&mut T` field on a Multishot runner state struct (`(*__qme_st.x)`).
    StateMutRef,
}

#[derive(Debug, Clone)]
struct VarInfo {
    ty: LoweredTy,
    is_borrowed: bool,
    is_mut_slice: bool,
    is_cap_ref: bool,
    capture: CaptureKind,
    usize_alias: Option<String>,
    is_nonneg: bool,
    /// True if statically declared with a `Nat` (or unsigned) QME type (always >= 0 across mutations).
    is_nat_typed: bool,
    /// Sound closed interval guaranteed by the variable's declared QME type / refinement.
    decl_bounds: Option<(i128, i128)>,
    /// Current sound closed interval at this program point (narrowed by init/loops/guards, reset to `decl_bounds` on mutation).
    bounds: Option<(i128, i128)>,
}

impl VarInfo {
    fn owned(ty: LoweredTy) -> Self {
        let is_nonneg = ty.is_unsigned_int();
        Self {
            ty,
            is_borrowed: false,
            is_mut_slice: false,
            is_cap_ref: false,
            capture: CaptureKind::Local,
            usize_alias: None,
            is_nonneg,
            is_nat_typed: is_nonneg,
            decl_bounds: None,
            bounds: None,
        }
    }

    fn owned_with_bounds(
        ty: LoweredTy,
        is_nonneg: bool,
        is_nat_typed: bool,
        decl_bounds: Option<(i128, i128)>,
        bounds: Option<(i128, i128)>,
    ) -> Self {
        let nat = is_nat_typed || ty.is_unsigned_int();
        let nonneg = is_nonneg || nat || bounds.is_some_and(|(lo, _)| lo >= 0);
        Self {
            ty,
            is_borrowed: false,
            is_mut_slice: false,
            is_cap_ref: false,
            capture: CaptureKind::Local,
            usize_alias: None,
            is_nonneg: nonneg,
            is_nat_typed: nat,
            decl_bounds,
            bounds,
        }
    }

    fn loop_index(ty: LoweredTy, usize_var: String, bounds: Option<(i128, i128)>) -> Self {
        Self {
            ty,
            is_borrowed: false,
            is_mut_slice: false,
            is_cap_ref: false,
            capture: CaptureKind::Local,
            usize_alias: Some(usize_var),
            is_nonneg: true,
            is_nat_typed: true,
            decl_bounds: bounds,
            bounds,
        }
    }

    fn borrowed(ty: LoweredTy) -> Self {
        Self {
            ty,
            is_borrowed: true,
            is_mut_slice: false,
            is_cap_ref: false,
            capture: CaptureKind::Local,
            usize_alias: None,
            is_nonneg: false,
            is_nat_typed: false,
            decl_bounds: None,
            bounds: None,
        }
    }

    fn mut_slice(ty: LoweredTy) -> Self {
        Self {
            ty,
            is_borrowed: false,
            is_mut_slice: true,
            is_cap_ref: false,
            capture: CaptureKind::Local,
            usize_alias: None,
            is_nonneg: false,
            is_nat_typed: false,
            decl_bounds: None,
            bounds: None,
        }
    }

    fn cap_ref(eff: String) -> Self {
        Self {
            ty: LoweredTy::Cap(eff),
            is_borrowed: false,
            is_mut_slice: false,
            is_cap_ref: true,
            capture: CaptureKind::Local,
            usize_alias: None,
            is_nonneg: false,
            is_nat_typed: false,
            decl_bounds: None,
            bounds: None,
        }
    }

    fn cap_local(eff: String) -> Self {
        Self {
            ty: LoweredTy::Cap(eff),
            is_borrowed: false,
            is_mut_slice: false,
            is_cap_ref: false,
            capture: CaptureKind::Local,
            usize_alias: None,
            is_nonneg: false,
            is_nat_typed: false,
            decl_bounds: None,
            bounds: None,
        }
    }

    fn captured(ty: LoweredTy, capture: CaptureKind) -> Self {
        Self {
            ty,
            is_borrowed: false,
            is_mut_slice: false,
            is_cap_ref: false,
            capture,
            usize_alias: None,
            is_nonneg: false,
            is_nat_typed: false,
            decl_bounds: None,
            bounds: None,
        }
    }
}

// ============================================================================
// Backward Place-Level Liveness Analysis (Zero Unnecessary Clones!)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum LivePlace {
    Whole(String),
    Field(String, String),
}

type LiveSet = BTreeSet<LivePlace>;

fn is_var_live(live: &LiveSet, name: &str) -> bool {
    live.iter().any(|p| match p {
        LivePlace::Whole(v) | LivePlace::Field(v, _) => v == name,
    })
}

fn is_field_live(live: &LiveSet, name: &str, field: &str) -> bool {
    live.iter().any(|p| match p {
        LivePlace::Whole(v) => v == name,
        LivePlace::Field(v, f) => v == name && f == field,
    })
}

fn kill_var(live: &mut LiveSet, name: &str) {
    live.retain(|p| match p {
        LivePlace::Whole(v) | LivePlace::Field(v, _) => v != name,
    });
}

fn add_expr_reads(expr: &Expr, out: &mut LiveSet) {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. }
        | Expr::DefEq { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. } => {}
        Expr::Var(name, _) => {
            if !name.contains("::") {
                out.insert(LivePlace::Whole(name.clone()));
            }
        }
        Expr::Field { base, field, .. } => {
            if let Expr::Var(v, _) = base.as_ref() {
                if !v.contains("::") {
                    out.insert(LivePlace::Field(v.clone(), field.clone()));
                }
            } else {
                add_expr_reads(base, out);
            }
        }
        Expr::Unary { operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => {
            add_expr_reads(operand, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            add_expr_reads(lhs, out);
            add_expr_reads(rhs, out);
        }
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => {
            for a in args {
                add_expr_reads(a, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            add_expr_reads(receiver, out);
            for a in args {
                add_expr_reads(a, out);
            }
        }
        Expr::Index { base, index, .. } => {
            add_expr_reads(base, out);
            add_expr_reads(index, out);
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                add_expr_reads(b, out);
            }
            for (_, v) in fields {
                add_expr_reads(v, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            add_expr_reads(scrutinee, out);
            for arm in arms {
                let mut bound = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut bound);
                let mut arm_reads = LiveSet::new();
                if let Some(g) = &arm.guard {
                    add_expr_reads(g, &mut arm_reads);
                }
                add_expr_reads(&arm.body, &mut arm_reads);
                for b in &bound {
                    kill_var(&mut arm_reads, b);
                }
                out.extend(arm_reads);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            let block_in = liveness_block(body, &LiveSet::new());
            out.extend(block_in);
        }
        Expr::Provide {
            cap_name,
            clauses,
            body,
            ..
        } => {
            for c in clauses {
                let mut c_in = liveness_block(&c.body, &LiveSet::new());
                for p in &c.params {
                    kill_var(&mut c_in, &p.name);
                }
                out.extend(c_in);
            }
            let mut block_in = liveness_block(body, &LiveSet::new());
            kill_var(&mut block_in, cap_name);
            out.extend(block_in);
        }
        Expr::Closure { params, body, .. } => {
            let mut inner = LiveSet::new();
            add_expr_reads(body, &mut inner);
            for p in params {
                kill_var(&mut inner, &p.name);
            }
            out.extend(inner);
        }
    }
}

fn liveness_block(block: &Block, live_out: &LiveSet) -> LiveSet {
    let mut live = live_out.clone();
    if let Some(tail) = &block.tail_expr {
        add_expr_reads(tail, &mut live);
    }
    for stmt in block.stmts.iter().rev() {
        live = liveness_stmt(stmt, &live);
    }
    live
}

fn liveness_stmt(stmt: &Stmt, live_after: &LiveSet) -> LiveSet {
    match stmt {
        Stmt::ObsBlock { .. }
        | Stmt::ProofBlock { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. } => live_after.clone(),
        Stmt::Return { value, .. } => {
            // `return` diverges: nothing after it in the block executes.
            let mut out = LiveSet::new();
            add_expr_reads(value, &mut out);
            out
        }
        Stmt::Let { name, value, .. } | Stmt::Assign { name, value, .. } => {
            let mut out = live_after.clone();
            kill_var(&mut out, name);
            add_expr_reads(value, &mut out);
            out
        }
        Stmt::LetTuple {
            bindings, value, ..
        } => {
            let mut out = live_after.clone();
            for b in bindings {
                if b.name != "_" {
                    kill_var(&mut out, &b.name);
                }
            }
            add_expr_reads(value, &mut out);
            out
        }
        Stmt::IndexAssign {
            target,
            index,
            value,
            ..
        } => {
            let mut out = live_after.clone();
            out.insert(LivePlace::Whole(target.clone()));
            add_expr_reads(index, &mut out);
            add_expr_reads(value, &mut out);
            out
        }
        Stmt::FieldAssign { target, value, .. } => {
            let mut out = live_after.clone();
            out.insert(LivePlace::Whole(target.clone()));
            add_expr_reads(value, &mut out);
            out
        }
        Stmt::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            let mut out = liveness_block(then_block, live_after);
            if let Some(eb) = else_block {
                out.extend(liveness_block(eb, live_after));
            } else {
                out.extend(live_after.iter().cloned());
            }
            add_expr_reads(cond, &mut out);
            out
        }
        Stmt::For {
            var,
            start,
            end,
            body,
            ..
        } => {
            let mut body_in = LiveSet::new();
            for _ in 0..4 {
                let mut exit = live_after.clone();
                exit.extend(body_in.iter().cloned());
                let mut next = liveness_block(body, &exit);
                kill_var(&mut next, var);
                if next == body_in {
                    break;
                }
                body_in = next;
            }
            let mut out = live_after.clone();
            out.extend(body_in);
            add_expr_reads(start, &mut out);
            add_expr_reads(end, &mut out);
            out
        }
        Stmt::While { cond, body, .. } => {
            let mut head = live_after.clone();
            add_expr_reads(cond, &mut head);
            for _ in 0..4 {
                let body_in = liveness_block(body, &head);
                let mut next = live_after.clone();
                add_expr_reads(cond, &mut next);
                next.extend(body_in);
                if next == head {
                    break;
                }
                head = next;
            }
            head
        }
        Stmt::Loop { body, .. } => {
            let mut body_in = LiveSet::new();
            for _ in 0..4 {
                let next = liveness_block(body, &body_in);
                if next == body_in {
                    break;
                }
                body_in = next;
            }
            body_in
        }
        Stmt::Defer { cleanup, body, .. } => {
            let mut after_body = live_after.clone();
            add_expr_reads(cleanup, &mut after_body);
            liveness_block(body, &after_body)
        }
        Stmt::Expr { expr, .. } => {
            let mut out = live_after.clone();
            add_expr_reads(expr, &mut out);
            out
        }
    }
}

fn collect_pattern_vars(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(_, _) | Pattern::Bool(_, _) => {}
        Pattern::Var(name, _) => {
            if name != "_" {
                out.insert(name.clone());
            }
        }
        Pattern::Tuple(pats, _) => {
            for p in pats {
                collect_pattern_vars(p, out);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_vars(p, out);
            }
        }
        Pattern::Enum { fields, .. } => {
            for p in fields {
                collect_pattern_vars(p, out);
            }
        }
    }
}

// ============================================================================
// Core Rust Emitter
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum AbortTarget {
    FnReturn,
    BlockLabel {
        label: String,
        effect_name: String,
        defer_depth: usize,
    },
}

#[derive(Debug, Clone)]
struct DeferFrame {
    cleanup: Expr,
    env: BTreeMap<String, VarInfo>,
}

#[derive(Debug, Clone)]
enum CodegenResume {
    LinearOneShot,
    Multishot {
        effect_name: String,
        op_name: String,
        runner_fn: String,
        extra_arg_names: Vec<String>,
    },
}

#[derive(Debug, Clone)]
struct InplaceArrayInfo {
    param_idx: usize,
    param_name: String,
    body_var: String,
    skip_first_stmt: bool,
    elem_ty: LoweredTy,
}

#[derive(Debug, Clone)]
struct ReuseSlabInfo {
    stmt_idx: usize,
    var_name: String,
    elem_ty: LoweredTy,
}

struct RustEmitter<'a> {
    program: &'a Program,
    opts: &'a RustCodegenOptions,
    no_std: bool,
    structs: BTreeMap<String, &'a StructDecl>,
    enums: BTreeMap<String, &'a EnumDecl>,
    effects: BTreeMap<String, &'a EffectDecl>,
    has_abortive_effect: bool,
    has_extern_fns: bool,
    variant_to_enum: BTreeMap<String, String>,
    boxed_enum_fields: BTreeMap<(String, String), Vec<bool>>,
    copy_structs: BTreeSet<String>,
    fn_sigs: BTreeMap<String, FnSig>,
    inplace_fns: BTreeMap<String, InplaceArrayInfo>,
    reuse_slab_fns: BTreeMap<String, ReuseSlabInfo>,
    uses_carry_split: bool,
    uses_carry_split_signed: bool,
    uses_many_lazy: bool,
    active_type_params: RefCell<BTreeSet<String>>,
    active_ret_ty: RefCell<LoweredTy>,
    active_fn_can_abort: RefCell<bool>,
    active_multishot_effect: RefCell<Option<String>>,
    active_resume: RefCell<Option<CodegenResume>>,
    abort_targets: RefCell<Vec<AbortTarget>>,
    active_defers: RefCell<Vec<DeferFrame>>,
    lazy_mutated_vars: RefCell<BTreeSet<String>>,
    active_inplace_var: RefCell<Option<String>>,
    active_len_usizes: RefCell<BTreeMap<String, String>>,
    active_reuse_slabs: RefCell<BTreeMap<String, String>>,
    closure_nest_depth: RefCell<usize>,
}

impl<'a> RustEmitter<'a> {
    fn new(program: &'a Program, opts: &'a RustCodegenOptions, no_std: bool) -> Self {
        let mut structs = BTreeMap::new();
        let mut enums = BTreeMap::new();
        let mut effects = BTreeMap::new();
        let mut variant_to_enum = BTreeMap::new();
        let mut fns = Vec::new();
        let mut extern_fns = Vec::new();
        let mut has_abortive_effect = false;

        for item in &program.items {
            match item {
                Item::Struct(st) => {
                    structs.insert(st.name.clone(), st);
                }
                Item::Enum(en) => {
                    for v in &en.variants {
                        variant_to_enum.insert(v.name.clone(), en.name.clone());
                    }
                    enums.insert(en.name.clone(), en);
                }
                Item::Effect(eff) => {
                    if eff.cfl == ControlFlowLinearity::AbortiveOneShot {
                        has_abortive_effect = true;
                    }
                    effects.insert(eff.name.clone(), eff);
                }
                Item::ExternFn(ef) => extern_fns.push(ef),
                Item::Fn(f) => fns.push(f),
                _ => {}
            }
        }

        let has_extern_fns = !extern_fns.is_empty();
        let boxed_enum_fields = compute_boxed_enum_fields(&structs, &enums);
        let copy_structs = compute_copy_structs(&structs, &enums);
        let fn_sigs = compute_fn_signatures(&fns, &extern_fns, &structs, &enums, &effects);
        let inplace_fns = compute_inplace_array_fns(&fns, &fn_sigs);
        let reuse_slab_fns = compute_reuse_slab_fns(
            &fns,
            &fn_sigs,
            &inplace_fns,
            &copy_structs,
            &structs,
            &enums,
        );
        let (uses_carry_split, uses_carry_split_signed, uses_many_lazy) =
            scan_builtin_helpers(&fns);

        Self {
            program,
            opts,
            no_std,
            structs,
            enums,
            effects,
            has_abortive_effect,
            has_extern_fns,
            variant_to_enum,
            boxed_enum_fields,
            copy_structs,
            fn_sigs,
            inplace_fns,
            reuse_slab_fns,
            uses_carry_split,
            uses_carry_split_signed,
            uses_many_lazy,
            active_type_params: RefCell::new(BTreeSet::new()),
            active_ret_ty: RefCell::new(LoweredTy::Unit),
            active_fn_can_abort: RefCell::new(false),
            active_multishot_effect: RefCell::new(None),
            active_resume: RefCell::new(None),
            abort_targets: RefCell::new(Vec::new()),
            active_defers: RefCell::new(Vec::new()),
            lazy_mutated_vars: RefCell::new(BTreeSet::new()),
            active_inplace_var: RefCell::new(None),
            active_len_usizes: RefCell::new(BTreeMap::new()),
            active_reuse_slabs: RefCell::new(BTreeMap::new()),
            closure_nest_depth: RefCell::new(0),
        }
    }

    fn int_ty(&self) -> &'static str {
        self.opts.int_width.rust_type()
    }

    fn lower_type(&self, ty: &TypeExpr) -> LoweredTy {
        let tps = self.active_type_params.borrow();
        lower_type_expr(ty, &self.structs, &self.enums, &tps)
    }

    fn coerce_int_str(&self, expr_s: String, actual: &LoweredTy, expected: &LoweredTy) -> String {
        if actual != expected && actual.is_any_int() && expected.is_any_int() {
            let target_rs = expected.to_owned_rust(self.int_ty());
            format!("(({expr_s}) as {target_rs})")
        } else {
            expr_s
        }
    }

    fn resolve_abort_target(&self, effect_name: Option<&str>) -> Option<AbortTarget> {
        let targets = self.abort_targets.borrow();
        if let Some(eff) = effect_name {
            for t in targets.iter().rev() {
                match t {
                    AbortTarget::BlockLabel {
                        effect_name: t_eff, ..
                    } if t_eff == eff => return Some(t.clone()),
                    AbortTarget::FnReturn => return Some(AbortTarget::FnReturn),
                    _ => {}
                }
            }
        }
        targets.last().cloned()
    }

    fn emit_unwind_defers_and_propagate(
        &self,
        ab_var: &str,
        target: Option<&AbortTarget>,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let min_depth = match target {
            Some(AbortTarget::BlockLabel { defer_depth, .. }) => *defer_depth,
            _ => 0,
        };
        let frames: Vec<DeferFrame> = {
            let defers = self.active_defers.borrow();
            defers[min_depth..].iter().rev().cloned().collect()
        };
        let jump_s = match target {
            Some(AbortTarget::FnReturn) => format!("return Err({ab_var})"),
            Some(AbortTarget::BlockLabel { label, .. }) => format!("break '{label} Err({ab_var})"),
            None => format!("panic!(\"unhandled QME abort: {{:?}}\", {ab_var})"),
        };
        if frames.is_empty() {
            return Ok(jump_s);
        }
        let mut stmts = Vec::with_capacity(frames.len() + 1);
        let empty_live = LiveSet::new();
        for frame in &frames {
            let c_s = self.emit_expr(&frame.cleanup, &frame.env, &empty_live, tmp_counter)?;
            stmts.push(format!("{c_s};"));
        }
        stmts.push(jump_s);
        Ok(format!("{{ {} }}", stmts.join(" ")))
    }

    fn wrap_abort_expr(
        &self,
        expr_s: &str,
        effect_name: Option<&str>,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let target = self.resolve_abort_target(effect_name);
        let has_defers = {
            let min_depth = match &target {
                Some(AbortTarget::BlockLabel { defer_depth, .. }) => *defer_depth,
                _ => 0,
            };
            self.active_defers.borrow().len() > min_depth
        };
        match target {
            Some(AbortTarget::FnReturn) if !has_defers => Ok(format!("({expr_s})?")),
            Some(ref t) => {
                let ok_v = next_tmp(tmp_counter, "ok");
                let ab_v = next_tmp(tmp_counter, "ab");
                let err_body = self.emit_unwind_defers_and_propagate(&ab_v, Some(t), tmp_counter)?;
                Ok(format!(
                    "match ({expr_s}) {{ Ok({ok_v}) => {ok_v}, Err({ab_v}) => {err_body} }}"
                ))
            }
            None => Ok(format!("({expr_s}).expect(\"unhandled abortive effect\")")),
        }
    }

    fn emit_abort_fallback(&self, ty: &LoweredTy, ab_var: &str) -> String {
        match ty {
            LoweredTy::Unit | LoweredTy::Unknown => "()".to_string(),
            LoweredTy::Bool => "false".to_string(),
            LoweredTy::Int => format!("{ab_var}.code"),
            LoweredTy::U8 => format!("({ab_var}.code as u8)"),
            LoweredTy::U32 => format!("({ab_var}.code as u32)"),
            LoweredTy::U64 => format!("({ab_var}.code as u64)"),
            LoweredTy::I64 => format!("({ab_var}.code as i64)"),
            LoweredTy::Usize => format!("({ab_var}.code as usize)"),
            LoweredTy::Float => format!("({ab_var}.code as f64)"),
            LoweredTy::Str => "String::new()".to_string(),
            LoweredTy::Array(_) => "Vec::new()".to_string(),
            LoweredTy::Tuple(elems) => {
                if elems.is_empty() {
                    "()".to_string()
                } else if elems.len() == 1 {
                    format!("({},)", self.emit_abort_fallback(&elems[0], ab_var))
                } else {
                    let parts: Vec<String> = elems
                        .iter()
                        .map(|e| self.emit_abort_fallback(e, ab_var))
                        .collect();
                    format!("({})", parts.join(", "))
                }
            }
            _ => self.emit_default_value_expr_depth(ty, 0),
        }
    }

    fn emit_default_value_expr(&self, ty: &LoweredTy) -> String {
        self.emit_default_value_expr_depth(ty, 0)
    }

    fn emit_default_value_expr_depth(&self, ty: &LoweredTy, depth: usize) -> String {
        if depth > 8 {
            return "Default::default()".to_string();
        }
        let it = self.int_ty();
        match ty {
            LoweredTy::Unit | LoweredTy::Unknown => "()".to_string(),
            LoweredTy::Bool => "false".to_string(),
            LoweredTy::Int => format!("0_{it}"),
            LoweredTy::Float => "0.0_f64".to_string(),
            LoweredTy::U8 => "0_u8".to_string(),
            LoweredTy::U32 => "0_u32".to_string(),
            LoweredTy::U64 => "0_u64".to_string(),
            LoweredTy::I64 => "0_i64".to_string(),
            LoweredTy::Usize => "0_usize".to_string(),
            LoweredTy::Str => "String::new()".to_string(),
            LoweredTy::Array(_) => "Vec::new()".to_string(),
            LoweredTy::Tuple(elems) => {
                if elems.is_empty() {
                    "()".to_string()
                } else if elems.len() == 1 {
                    format!("({},)", self.emit_default_value_expr_depth(&elems[0], depth + 1))
                } else {
                    let parts: Vec<String> = elems
                        .iter()
                        .map(|e| self.emit_default_value_expr_depth(e, depth + 1))
                        .collect();
                    format!("({})", parts.join(", "))
                }
            }
            LoweredTy::Struct(sname, targs) => {
                if let Some(st) = self.structs.get(sname) {
                    let subst: BTreeMap<String, LoweredTy> = st
                        .type_params
                        .iter()
                        .cloned()
                        .zip(targs.iter().cloned())
                        .collect();
                    let tps: BTreeSet<String> = st.type_params.iter().cloned().collect();
                    let fields: Vec<String> = st
                        .fields
                        .iter()
                        .map(|f| {
                            let raw_fty = lower_type_expr(&f.ty, &self.structs, &self.enums, &tps);
                            let fty = subst_lowered_ty(&raw_fty, &subst);
                            format!(
                                "{}: {}",
                                escape_ident(&f.name),
                                self.emit_default_value_expr_depth(&fty, depth + 1)
                            )
                        })
                        .collect();
                    format!("{} {{ {} }}", escape_ident(sname), fields.join(", "))
                } else {
                    "Default::default()".to_string()
                }
            }
            LoweredTy::Enum(ename, targs) => {
                if let Some(en) = self.enums.get(ename)
                    && let Some(first_v) = en.variants.first()
                {
                    let subst: BTreeMap<String, LoweredTy> = en
                        .type_params
                        .iter()
                        .cloned()
                        .zip(targs.iter().cloned())
                        .collect();
                    let tps: BTreeSet<String> = en.type_params.iter().cloned().collect();
                    let boxed = self
                        .boxed_enum_fields
                        .get(&(ename.clone(), first_v.name.clone()));
                    let path = format!("{}::{}", escape_ident(ename), escape_ident(&first_v.name));
                    if first_v.fields.is_empty() {
                        path
                    } else {
                        let args: Vec<String> = first_v
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(i, ft)| {
                                let raw_fty = lower_type_expr(ft, &self.structs, &self.enums, &tps);
                                let fty = subst_lowered_ty(&raw_fty, &subst);
                                let def = self.emit_default_value_expr_depth(&fty, depth + 1);
                                if boxed.and_then(|b| b.get(i).copied()).unwrap_or(false) {
                                    format!("Box::new({def})")
                                } else {
                                    def
                                }
                            })
                            .collect();
                        format!("{path}({})", args.join(", "))
                    }
                } else {
                    "Default::default()".to_string()
                }
            }
            _ => "Default::default()".to_string(),
        }
    }

    fn emit_module(&self) -> Result<String, String> {
        let mut out = String::new();
        if self.opts.emit_forbid_unsafe {
            out.push_str("#![forbid(unsafe_code)]\n");
        }
        out.push_str("#![allow(dead_code, unused_variables, unused_parens, unused_mut, unreachable_code, non_camel_case_types, clippy::all)]\n\n");
        if self.no_std {
            out.push_str("use alloc::{boxed::Box, format, string::{String, ToString}, vec, vec::Vec};\n\n");
        }

        if self.has_abortive_effect {
            let it = self.int_ty();
            let _ = writeln!(
                out,
                "#[derive(Debug, Clone, PartialEq, Eq)]\npub struct QmeAbort {{\n    pub effect: &'static str,\n    pub op: &'static str,\n    pub code: {it},\n}}\n"
            );
        }

        if self.has_extern_fns {
            if self.no_std {
                return Err(
                    "extern fn hooks require `std::thread_local!`; omit `--no-std` to compile programs with `extern fn`".to_string(),
                );
            }
            out.push_str(
                "std::thread_local! {\n    static __QME_EXTERN_LOG: core::cell::RefCell<Vec<&'static str>> = const { core::cell::RefCell::new(Vec::new()) };\n    static __QME_EXTERN_BOOL_OVERRIDE: core::cell::RefCell<std::collections::BTreeMap<&'static str, bool>> = const { core::cell::RefCell::new(std::collections::BTreeMap::new()) };\n}\n\npub fn __qme_extern_take_log() -> Vec<&'static str> {\n    __QME_EXTERN_LOG.with(|log| core::mem::take(&mut *log.borrow_mut()))\n}\n\npub fn __qme_extern_clear_log() {\n    __QME_EXTERN_LOG.with(|log| log.borrow_mut().clear());\n}\n\npub fn __qme_extern_set_bool(name: &'static str, val: bool) {\n    __QME_EXTERN_BOOL_OVERRIDE.with(|m| {\n        m.borrow_mut().insert(name, val);\n    });\n}\n\npub fn __qme_extern_reset_overrides() {\n    __QME_EXTERN_BOOL_OVERRIDE.with(|m| m.borrow_mut().clear());\n}\n\n",
            );
        }

        if self.uses_carry_split {
            let it = self.int_ty();
            let _ = writeln!(
                out,
                "#[inline(always)]\nfn __qme_carry_split(x: {it}, w: {it}) -> ({it}, {it}) {{\n    let wu = w as u32;\n    let mask = (1_{it}).wrapping_shl(wu).wrapping_sub(1_{it});\n    (x & mask, x >> wu)\n}}\n"
            );
        }

        if self.uses_carry_split_signed {
            let it = self.int_ty();
            let _ = writeln!(
                out,
                "#[inline(always)]\nfn __qme_carry_split_signed(x: {it}, w: {it}) -> ({it}, {it}) {{\n    let wu = w as u32;\n    let modulus = (1_{it}).wrapping_shl(wu);\n    let half = (1_{it}).wrapping_shl(wu - 1);\n    let mut lo = x.rem_euclid(modulus);\n    let mut hi = x.div_euclid(modulus);\n    if lo > half {{\n        lo -= modulus;\n        hi += 1_{it};\n    }}\n    (lo, hi)\n}}\n"
            );
        }

        if self.uses_many_lazy {
            out.push_str(
                "pub struct QmeManyLazy<T, F> {\n    cell: core::cell::RefCell<(Option<F>, Option<T>)>,\n}\n\nimpl<T: Clone, F: FnOnce() -> T> QmeManyLazy<T, F> {\n    #[inline(always)]\n    pub fn new(f: F) -> Self {\n        Self { cell: core::cell::RefCell::new((Some(f), None)) }\n    }\n    #[inline(always)]\n    pub fn qme_force(&self) -> T {\n        {\n            let g = self.cell.borrow();\n            if let Some(ref v) = g.1 {\n                return v.clone();\n            }\n        }\n        let f = self.cell.borrow_mut().0.take().expect(\"QmeManyLazy re-entrant force\");\n        let v = f();\n        self.cell.borrow_mut().1 = Some(v.clone());\n        v\n    }\n}\n\npub trait QmeLazyForce<T> {\n    fn qme_force(&self) -> T;\n}\n\nimpl<T: Clone, F: FnOnce() -> T> QmeLazyForce<T> for QmeManyLazy<T, F> {\n    #[inline(always)]\n    fn qme_force(&self) -> T {\n        QmeManyLazy::qme_force(self)\n    }\n}\n\n",
            );
        }

        for item in &self.program.items {
            match item {
                Item::Struct(st) => self.emit_struct(st, &mut out),
                Item::Enum(en) => self.emit_enum(en, &mut out),
                Item::Effect(eff) => self.emit_effect(eff, &mut out),
                Item::ExternFn(ef) => self.emit_extern_fn(ef, &mut out)?,
                Item::Fn(func) => self.emit_fn(func, &mut out)?,
                _ => {}
            }
        }

        Ok(out)
    }

    fn emit_effect(&self, eff: &EffectDecl, out: &mut String) {
        let it = self.int_ty();
        let ename = &eff.name;
        let is_abortive = eff.cfl == ControlFlowLinearity::AbortiveOneShot;
        let is_multishot = eff.cfl == ControlFlowLinearity::Multishot;

        if is_multishot {
            let _ = writeln!(out, "#[derive(Debug, Clone)]\npub enum QmeRes_{ename} {{");
            for op in &eff.ops {
                let rty = self.lower_type(&op.ret_ty).to_owned_rust(it);
                let _ = writeln!(out, "    {}({rty}),", escape_ident(&op.name));
            }
            out.push_str("}\n\n");

            let _ = writeln!(out, "#[derive(Debug, Clone)]\npub enum QmeSusp_{ename} {{");
            for op in &eff.ops {
                let ptys: Vec<String> = op
                    .params
                    .iter()
                    .map(|p| self.lower_type(&p.ty).to_owned_rust(it))
                    .collect();
                let _ = writeln!(
                    out,
                    "    {}({}),",
                    escape_ident(&op.name),
                    ptys.join(", ")
                );
            }
            out.push_str("}\n\n");
        }

        let _ = writeln!(out, "pub trait QmeCap_{ename} {{");
        for op in &eff.ops {
            let op_ident = &op.name;
            let mut params = vec!["&mut self".to_string()];
            for p in &op.params {
                let pty = self.lower_type(&p.ty).to_owned_rust(it);
                params.push(format!("{}: {pty}", escape_ident(&p.name)));
            }
            let rty = self.lower_type(&op.ret_ty).to_owned_rust(it);
            let ret_sig = if is_abortive {
                format!(" -> Result<{rty}, QmeAbort>")
            } else if is_multishot {
                format!(" -> Result<{rty}, QmeSusp_{ename}>")
            } else if rty == "()" {
                String::new()
            } else {
                format!(" -> {rty}")
            };
            let _ = writeln!(out, "    fn op_{op_ident}({}){ret_sig};", params.join(", "));
        }
        out.push_str("}\n\n");

        out.push_str("#[derive(Debug, Clone, Default)]\n");
        if is_abortive {
            let _ = writeln!(
                out,
                "pub struct QmeDefaultHandler_{ename} {{\n    pub aborts: {it},\n}}\n"
            );
        } else {
            let _ = writeln!(
                out,
                "pub struct QmeDefaultHandler_{ename} {{\n    pub resumes: {it},\n    pub fair_turn: {it},\n}}\n"
            );
        }

        let _ = writeln!(
            out,
            "impl QmeCap_{ename} for QmeDefaultHandler_{ename} {{"
        );
        for op in &eff.ops {
            let op_ident = &op.name;
            let mut params = vec!["&mut self".to_string()];
            let mut lowered_params = Vec::with_capacity(op.params.len());
            for p in &op.params {
                let lty = self.lower_type(&p.ty);
                let pty = lty.to_owned_rust(it);
                let pident = escape_ident(&p.name);
                params.push(format!("{pident}: {pty}"));
                lowered_params.push((pident, lty));
            }
            let ret_lty = self.lower_type(&op.ret_ty);
            let rty = ret_lty.to_owned_rust(it);
            let ret_sig = if is_abortive {
                format!(" -> Result<{rty}, QmeAbort>")
            } else if is_multishot {
                format!(" -> Result<{rty}, QmeSusp_{ename}>")
            } else if rty == "()" {
                String::new()
            } else {
                format!(" -> {rty}")
            };
            out.push_str("    #[inline(always)]\n");
            let _ = writeln!(out, "    fn op_{op_ident}({}){ret_sig} {{", params.join(", "));
            if is_abortive {
                let code_expr = lowered_params
                    .iter()
                    .find(|(_, lty)| lty.is_any_int())
                    .map(|(pident, lty)| {
                        if *lty == LoweredTy::Int {
                            pident.clone()
                        } else {
                            format!("({pident} as {it})")
                        }
                    })
                    .unwrap_or_else(|| format!("0_{it}"));
                let _ = writeln!(out, "        self.aborts = self.aborts.wrapping_add(1_{it});");
                let _ = writeln!(
                    out,
                    "        Err(QmeAbort {{ effect: {:?}, op: {:?}, code: {code_expr} }})",
                    eff.name, op.name
                );
            } else {
                let _ = writeln!(out, "        self.resumes = self.resumes.wrapping_add(1_{it});");
                let _ = writeln!(out, "        self.fair_turn ^= 1_{it};");
                let val_expr = match &ret_lty {
                    LoweredTy::Unit | LoweredTy::Unknown => "()".to_string(),
                    LoweredTy::Bool => format!("self.fair_turn != 0_{it}"),
                    LoweredTy::Int => {
                        if let Some((p0, lty)) = lowered_params.first()
                            && lty.is_any_int()
                        {
                            let p0_i = if *lty == LoweredTy::Int {
                                p0.clone()
                            } else {
                                format!("({p0} as {it})")
                            };
                            format!("({p0_i}).wrapping_add(self.fair_turn)")
                        } else {
                            "self.resumes".to_string()
                        }
                    }
                    t if t.is_fixed_int() => {
                        let trs = t.to_owned_rust(it);
                        if let Some((p0, lty)) = lowered_params.first()
                            && lty.is_any_int()
                        {
                            format!("(({p0} as {trs})).wrapping_add(self.fair_turn as {trs})")
                        } else {
                            format!("(self.resumes as {trs})")
                        }
                    }
                    LoweredTy::Float => "(self.resumes as f64)".to_string(),
                    other => self.emit_default_value_expr(other),
                };
                if is_multishot {
                    let _ = writeln!(out, "        Ok({val_expr})");
                } else if !matches!(ret_lty, LoweredTy::Unit | LoweredTy::Unknown) {
                    let _ = writeln!(out, "        {val_expr}");
                }
            }
            out.push_str("    }\n");
        }
        out.push_str("}\n\n");

        if is_multishot {
            let _ = writeln!(
                out,
                "pub struct QmeReplayHandler_{ename}<'__qme_r> {{\n    pub prefix: &'__qme_r [QmeRes_{ename}],\n    pub step: usize,\n}}\n"
            );
            let _ = writeln!(
                out,
                "impl<'__qme_r> QmeCap_{ename} for QmeReplayHandler_{ename}<'__qme_r> {{"
            );
            for op in &eff.ops {
                let op_ident = &op.name;
                let op_variant = escape_ident(&op.name);
                let mut params = vec!["&mut self".to_string()];
                let mut arg_names = Vec::with_capacity(op.params.len());
                for p in &op.params {
                    let pty = self.lower_type(&p.ty).to_owned_rust(it);
                    let pident = escape_ident(&p.name);
                    params.push(format!("{pident}: {pty}"));
                    arg_names.push(pident);
                }
                let rty = self.lower_type(&op.ret_ty).to_owned_rust(it);
                out.push_str("    #[inline(always)]\n");
                let _ = writeln!(
                    out,
                    "    fn op_{op_ident}({}) -> Result<{rty}, QmeSusp_{ename}> {{",
                    params.join(", ")
                );
                out.push_str("        if self.step < self.prefix.len() {\n");
                let _ = writeln!(
                    out,
                    "            let __qme_v = match &self.prefix[self.step] {{\n                QmeRes_{ename}::{op_variant}(__x) => __x.clone(),\n                #[allow(unreachable_patterns)]\n                _ => unreachable!(\"multishot replay op mismatch\"),\n            }};"
                );
                out.push_str("            self.step += 1;\n");
                out.push_str("            Ok(__qme_v)\n");
                out.push_str("        } else {\n");
                let _ = writeln!(
                    out,
                    "            Err(QmeSusp_{ename}::{op_variant}({}))",
                    arg_names.join(", ")
                );
                out.push_str("        }\n");
                out.push_str("    }\n");
            }
            out.push_str("}\n\n");
        }
    }

    fn emit_extern_fn(&self, ef: &ExternFnDecl, out: &mut String) -> Result<(), String> {
        let sig = self
            .fn_sigs
            .get(&ef.name)
            .ok_or_else(|| format!("missing signature for extern fn `{}`", ef.name))?;
        let it = self.int_ty();
        let mut gp_bounds = Vec::new();
        let mut params_str = Vec::with_capacity(sig.params.len());
        let mut first_int_param: Option<(String, LoweredTy)> = None;

        for (pname, pty, pass) in &sig.params {
            let ident = escape_ident(pname);
            match pass {
                ParamPassMode::Copy => {
                    if first_int_param.is_none() && pty.is_any_int() {
                        first_int_param = Some((ident.clone(), pty.clone()));
                    }
                    params_str.push(format!("{ident}: {}", pty.to_owned_rust(it)));
                }
                ParamPassMode::Borrowed => {
                    params_str.push(format!("{ident}: {}", pty.to_borrowed_rust(it)));
                }
                ParamPassMode::Owned { mutable } => {
                    let m = if *mutable { "mut " } else { "" };
                    params_str.push(format!("{m}{ident}: {}", pty.to_owned_rust(it)));
                }
                ParamPassMode::Cap(eff_name) => {
                    let h_ty = format!("__QmeH_{pname}");
                    gp_bounds.push(format!("{h_ty}: QmeCap_{eff_name}"));
                    params_str.push(format!("{ident}: &mut {h_ty}"));
                }
            }
        }

        let gp = if gp_bounds.is_empty() {
            String::new()
        } else {
            format!("<{}>", gp_bounds.join(", "))
        };

        let ret_rust = sig.ret_ty.to_owned_rust(it);
        let ret_sig = if sig.can_abort {
            format!(" -> Result<{ret_rust}, QmeAbort>")
        } else if sig.ret_ty == LoweredTy::Unit {
            String::new()
        } else {
            format!(" -> {ret_rust}")
        };

        let _ = writeln!(
            out,
            "pub fn {}{gp}({}){ret_sig} {{",
            escape_ident(&ef.name),
            params_str.join(", ")
        );
        let _ = writeln!(
            out,
            "    __QME_EXTERN_LOG.with(|log| log.borrow_mut().push({:?}));",
            ef.name
        );

        let ret_expr = match &sig.ret_ty {
            LoweredTy::Unit | LoweredTy::Unknown => "()".to_string(),
            LoweredTy::Bool => {
                let default_bool = extern_fn_default_bool(&ef.name);
                format!(
                    "__QME_EXTERN_BOOL_OVERRIDE.with(|m| m.borrow().get({:?}).copied().unwrap_or({default_bool}))",
                    ef.name
                )
            }
            t if t.is_any_int() => {
                if let Some((pident, pty)) = &first_int_param {
                    self.coerce_int_str(pident.clone(), pty, t)
                } else {
                    self.emit_default_value_expr(t)
                }
            }
            other => self.emit_default_value_expr(other),
        };

        if sig.can_abort {
            let _ = writeln!(out, "    Ok({ret_expr})");
        } else if sig.ret_ty != LoweredTy::Unit {
            let _ = writeln!(out, "    {ret_expr}");
        }
        out.push_str("}\n\n");
        Ok(())
    }

    fn emit_struct(&self, st: &StructDecl, out: &mut String) {
        let it = self.int_ty();
        *self.active_type_params.borrow_mut() = st.type_params.iter().cloned().collect();
        if self.copy_structs.contains(&st.name) {
            out.push_str("#[derive(Debug, Clone, Copy, PartialEq)]\n");
        } else {
            out.push_str("#[derive(Debug, Clone, PartialEq)]\n");
        }
        let gp = if st.type_params.is_empty() {
            String::new()
        } else {
            let params: Vec<String> = st.type_params.iter().map(|t| escape_ident(t)).collect();
            format!("<{}>", params.join(", "))
        };
        let _ = writeln!(out, "pub struct {}{gp} {{", escape_ident(&st.name));
        for f in &st.fields {
            let fty = self.lower_type(&f.ty).to_owned_rust(it);
            let _ = writeln!(out, "    pub {}: {fty},", escape_ident(&f.name));
        }
        out.push_str("}\n\n");
        self.active_type_params.borrow_mut().clear();
    }

    fn emit_enum(&self, en: &EnumDecl, out: &mut String) {
        let it = self.int_ty();
        *self.active_type_params.borrow_mut() = en.type_params.iter().cloned().collect();
        out.push_str("#[derive(Debug, Clone, PartialEq)]\n");
        let gp = if en.type_params.is_empty() {
            String::new()
        } else {
            let params: Vec<String> = en.type_params.iter().map(|t| escape_ident(t)).collect();
            format!("<{}>", params.join(", "))
        };
        let _ = writeln!(out, "pub enum {}{gp} {{", escape_ident(&en.name));
        for v in &en.variants {
            let vname = escape_ident(&v.name);
            if v.fields.is_empty() {
                let _ = writeln!(out, "    {vname},");
            } else {
                let boxed = self
                    .boxed_enum_fields
                    .get(&(en.name.clone(), v.name.clone()));
                let mut fparts = Vec::with_capacity(v.fields.len());
                for (i, fty) in v.fields.iter().enumerate() {
                    let base = self.lower_type(fty).to_owned_rust(it);
                    if boxed.and_then(|b| b.get(i).copied()).unwrap_or(false) {
                        fparts.push(format!("Box<{base}>"));
                    } else {
                        fparts.push(base);
                    }
                }
                let _ = writeln!(out, "    {vname}({}),", fparts.join(", "));
            }
        }
        out.push_str("}\n\n");
        self.active_type_params.borrow_mut().clear();
    }

    fn emit_dep_len_reslices(
        &self,
        func: &FnDecl,
        sig: &FnSig,
        body: &Block,
        env: &BTreeMap<String, VarInfo>,
        inplace_param: Option<(usize, &str)>,
        out: &mut String,
    ) {
        let it = self.int_ty();
        // Collect immutable, unshadowed integer parameters eligible as dependent array lengths.
        let mut int_params: BTreeMap<String, LoweredTy> = BTreeMap::new();
        for (pname, pty, _) in &sig.params {
            if pty.is_any_int() && !block_mutates_or_rebinds_var(body, pname) {
                int_params.insert(pname.clone(), pty.clone());
            }
        }
        // Map symbolic length params and constant dependent lengths to borrowed / mut-slice arrays.
        let mut by_len: BTreeMap<String, Vec<(String, LoweredTy, bool)>> = BTreeMap::new();
        let mut const_reslices: Vec<(String, LoweredTy, bool, usize)> = Vec::new();
        for (i, (ast_p, (pname, pty, pass))) in func.params.iter().zip(sig.params.iter()).enumerate()
        {
            let LoweredTy::Array(elem_ty) = pty else {
                continue;
            };
            let target: Option<(String, bool)> = if let Some((ip_idx, body_var)) = inplace_param
                && i == ip_idx
            {
                if env.get(body_var).is_some_and(|v| v.is_mut_slice) {
                    Some((body_var.to_string(), true))
                } else {
                    None
                }
            } else if matches!(pass, ParamPassMode::Borrowed)
                && env.get(pname).is_some_and(|v| v.is_borrowed)
            {
                Some((pname.clone(), false))
            } else {
                None
            };
            let Some((arr_name, is_mut)) = target else {
                continue;
            };
            if let Some(len_var) = extract_array_len_param(&ast_p.ty) {
                if int_params.contains_key(&len_var) {
                    by_len
                        .entry(len_var)
                        .or_default()
                        .push((arr_name, (**elem_ty).clone(), is_mut));
                }
            } else if let Some(const_len) = extract_array_len_const(&ast_p.ty) {
                const_reslices.push((arr_name, (**elem_ty).clone(), is_mut, const_len));
            }
        }
        let mut len_usizes = BTreeMap::new();
        for (len_var, arrs) in by_len {
            let lident = escape_ident(&len_var);
            let len_tmp = format!("__qme_len_{lident}");
            let lty = &int_params[&len_var];
            if lty.is_unsigned_int() {
                let _ = writeln!(out, "    let {len_tmp}: usize = ({lident}) as usize;");
            } else if lty.is_fixed_int() {
                let _ = writeln!(
                    out,
                    "    let {len_tmp}: usize = (({lident}) as {it}).max(0_{it}) as usize;"
                );
            } else {
                let _ = writeln!(
                    out,
                    "    let {len_tmp}: usize = ({lident}).max(0_{it}) as usize;"
                );
            }
            for (arr_name, elem_ty, is_mut) in arrs {
                let aident = escape_ident(&arr_name);
                let ers = elem_ty.to_owned_rust(it);
                if is_mut {
                    let _ = writeln!(
                        out,
                        "    let {aident}: &mut [{ers}] = &mut {aident}[..{len_tmp}];"
                    );
                } else {
                    let _ = writeln!(out, "    let {aident}: &[{ers}] = &{aident}[..{len_tmp}];");
                }
            }
            len_usizes.insert(len_var, len_tmp);
        }
        for (arr_name, elem_ty, is_mut, const_len) in const_reslices {
            let aident = escape_ident(&arr_name);
            let ers = elem_ty.to_owned_rust(it);
            if is_mut {
                let _ = writeln!(
                    out,
                    "    let {aident}: &mut [{ers}] = &mut {aident}[..{const_len}_usize];"
                );
            } else {
                let _ = writeln!(
                    out,
                    "    let {aident}: &[{ers}] = &{aident}[..{const_len}_usize];"
                );
            }
        }
        *self.active_len_usizes.borrow_mut() = len_usizes;
    }

    fn emit_hoisted_reuse_slabs(&self, func: &FnDecl, body: &Block, out: &mut String) {
        let it = self.int_ty();
        let mut counts: BTreeMap<String, (usize, bool)> = BTreeMap::new();
        collect_reuse_callee_uses_block(body, &self.reuse_slab_fns, false, false, &mut counts);
        let mut active = BTreeMap::new();
        for (callee, (count, in_loop)) in counts {
            if callee == func.name {
                continue;
            }
            if (in_loop || count >= 2)
                && let Some(rinfo) = self.reuse_slab_fns.get(&callee)
            {
                let slab_var = format!("__qme_slab_{}", escape_ident(&callee));
                let ers = rinfo.elem_ty.to_owned_rust(it);
                let _ = writeln!(out, "    let mut {slab_var}: Vec<{ers}> = Vec::new();");
                active.insert(callee, slab_var);
            }
        }
        *self.active_reuse_slabs.borrow_mut() = active;
    }

    fn emit_inplace_fn_and_wrapper(
        &self,
        func: &FnDecl,
        sig: &FnSig,
        info: &InplaceArrayInfo,
        out: &mut String,
    ) -> Result<(), String> {
        let it = self.int_ty();
        let mut env: BTreeMap<String, VarInfo> = BTreeMap::new();
        let mut helper_params = Vec::with_capacity(sig.params.len());
        let mut wrapper_params = Vec::with_capacity(sig.params.len());
        let mut forward_args = Vec::with_capacity(sig.params.len());
        let mut cap_bounds: Vec<String> = Vec::new();

        for (i, (ast_p, (pname, pty, pass))) in func.params.iter().zip(sig.params.iter()).enumerate()
        {
            let ident = escape_ident(pname);
            if i == info.param_idx {
                let ers = info.elem_ty.to_owned_rust(it);
                let bident = escape_ident(&info.body_var);
                helper_params.push(format!("{bident}: &mut [{ers}]"));
                wrapper_params.push(format!("mut {ident}: {}", pty.to_owned_rust(it)));
                forward_args.push(format!("&mut {ident}"));
                env.insert(info.body_var.clone(), VarInfo::mut_slice(pty.clone()));
                continue;
            }
            match pass {
                ParamPassMode::Copy => {
                    let prs = pty.to_owned_rust(it);
                    helper_params.push(format!("{ident}: {prs}"));
                    wrapper_params.push(format!("{ident}: {prs}"));
                    forward_args.push(ident);
                    let tb = type_bounds(&ast_p.ty, self.opts.int_width);
                    let nn = type_is_nonneg(&ast_p.ty);
                    env.insert(
                        pname.clone(),
                        VarInfo::owned_with_bounds(pty.clone(), nn, nn, tb, tb),
                    );
                }
                ParamPassMode::Borrowed => {
                    let brs = pty.to_borrowed_rust(it);
                    helper_params.push(format!("{ident}: {brs}"));
                    wrapper_params.push(format!("{ident}: {brs}"));
                    forward_args.push(ident);
                    env.insert(pname.clone(), VarInfo::borrowed(pty.clone()));
                }
                ParamPassMode::Owned { mutable } => {
                    let m = if *mutable { "mut " } else { "" };
                    let prs = pty.to_owned_rust(it);
                    helper_params.push(format!("{m}{ident}: {prs}"));
                    wrapper_params.push(format!("{m}{ident}: {prs}"));
                    forward_args.push(ident);
                    env.insert(pname.clone(), VarInfo::owned(pty.clone()));
                }
                ParamPassMode::Cap(eff_name) => {
                    let h_ty = format!("__QmeH_{pname}");
                    cap_bounds.push(format!("{h_ty}: QmeCap_{eff_name}"));
                    helper_params.push(format!("{ident}: &mut {h_ty}"));
                    wrapper_params.push(format!("{ident}: &mut {h_ty}"));
                    forward_args.push(ident);
                    env.insert(pname.clone(), VarInfo::cap_ref(eff_name.clone()));
                }
            }
        }

        let mut all_bounds: Vec<String> = func
            .type_params
            .iter()
            .map(|t| format!("{}: Clone + PartialEq", escape_ident(t)))
            .collect();
        all_bounds.extend(cap_bounds);
        let gp = if all_bounds.is_empty() {
            String::new()
        } else {
            format!("<{}>", all_bounds.join(", "))
        };
        let helper_name = format!("__qme_inplace_{}", escape_ident(&func.name));
        let _ = writeln!(
            out,
            "#[inline]\nfn {helper_name}{gp}({}) {{",
            helper_params.join(", ")
        );

        let body_to_emit = if info.skip_first_stmt {
            Block {
                stmts: func.body.stmts[1..].to_vec(),
                tail_expr: func.body.tail_expr.clone(),
                span: func.body.span,
            }
        } else {
            func.body.clone()
        };

        self.emit_dep_len_reslices(
            func,
            sig,
            &body_to_emit,
            &env,
            Some((info.param_idx, &info.body_var)),
            out,
        );
        self.emit_hoisted_reuse_slabs(func, &body_to_emit, out);
        *self.active_inplace_var.borrow_mut() = Some(info.body_var.clone());

        let mut lazy_muts = BTreeSet::new();
        collect_lazy_mutated_vars_block(&body_to_emit, &mut lazy_muts);
        *self.lazy_mutated_vars.borrow_mut() = lazy_muts;

        let mut tmp_counter = 0usize;
        let live_out = LiveSet::new();
        let res = self.emit_block_contents(
            &body_to_emit,
            &mut env,
            &live_out,
            true,
            false,
            1,
            &mut tmp_counter,
            out,
        );
        self.lazy_mutated_vars.borrow_mut().clear();
        *self.active_inplace_var.borrow_mut() = None;
        self.active_len_usizes.borrow_mut().clear();
        self.active_reuse_slabs.borrow_mut().clear();
        res?;
        out.push_str("}\n\n");

        // Emit ABI-preserving public wrapper delegating to the zero-move `&mut [T]` helper.
        let ret_rust = sig.ret_ty.to_owned_rust(it);
        let p_ret = escape_ident(&info.param_name);
        let _ = writeln!(
            out,
            "#[inline]\npub fn {}{gp}({}) -> {ret_rust} {{\n    {helper_name}({});\n    {p_ret}\n}}\n",
            escape_ident(&func.name),
            wrapper_params.join(", "),
            forward_args.join(", ")
        );
        Ok(())
    }

    fn emit_reuse_fn_and_wrapper(
        &self,
        func: &FnDecl,
        sig: &FnSig,
        rinfo: &ReuseSlabInfo,
        out: &mut String,
    ) -> Result<(), String> {
        let it = self.int_ty();
        let ers = rinfo.elem_ty.to_owned_rust(it);
        let mut env: BTreeMap<String, VarInfo> = BTreeMap::new();
        let mut helper_params = Vec::with_capacity(sig.params.len() + 1);
        let mut wrapper_params = Vec::with_capacity(sig.params.len());
        let mut forward_args = Vec::with_capacity(sig.params.len() + 1);
        let mut cap_bounds: Vec<String> = Vec::new();

        for (ast_p, (pname, pty, pass)) in func.params.iter().zip(sig.params.iter()) {
            let ident = escape_ident(pname);
            match pass {
                ParamPassMode::Copy => {
                    let prs = pty.to_owned_rust(it);
                    helper_params.push(format!("{ident}: {prs}"));
                    wrapper_params.push(format!("{ident}: {prs}"));
                    forward_args.push(ident);
                    let tb = type_bounds(&ast_p.ty, self.opts.int_width);
                    let nn = type_is_nonneg(&ast_p.ty);
                    env.insert(
                        pname.clone(),
                        VarInfo::owned_with_bounds(pty.clone(), nn, nn, tb, tb),
                    );
                }
                ParamPassMode::Borrowed => {
                    let brs = pty.to_borrowed_rust(it);
                    helper_params.push(format!("{ident}: {brs}"));
                    wrapper_params.push(format!("{ident}: {brs}"));
                    forward_args.push(ident);
                    env.insert(pname.clone(), VarInfo::borrowed(pty.clone()));
                }
                ParamPassMode::Owned { mutable } => {
                    let m = if *mutable { "mut " } else { "" };
                    let prs = pty.to_owned_rust(it);
                    helper_params.push(format!("{m}{ident}: {prs}"));
                    wrapper_params.push(format!("{m}{ident}: {prs}"));
                    forward_args.push(ident);
                    env.insert(pname.clone(), VarInfo::owned(pty.clone()));
                }
                ParamPassMode::Cap(eff_name) => {
                    let h_ty = format!("__QmeH_{pname}");
                    cap_bounds.push(format!("{h_ty}: QmeCap_{eff_name}"));
                    helper_params.push(format!("{ident}: &mut {h_ty}"));
                    wrapper_params.push(format!("{ident}: &mut {h_ty}"));
                    forward_args.push(ident);
                    env.insert(pname.clone(), VarInfo::cap_ref(eff_name.clone()));
                }
            }
        }
        helper_params.push(format!("__qme_slab: &mut Vec<{ers}>"));
        forward_args.push("&mut __qme_slab".to_string());

        let gp = if cap_bounds.is_empty() {
            String::new()
        } else {
            format!("<{}>", cap_bounds.join(", "))
        };
        let ret_rust = sig.ret_ty.to_owned_rust(it);
        let ret_sig = if sig.ret_ty == LoweredTy::Unit {
            String::new()
        } else {
            format!(" -> {ret_rust}")
        };
        let helper_name = format!("__qme_reuse_{}", escape_ident(&func.name));
        let _ = writeln!(
            out,
            "#[inline]\nfn {helper_name}{gp}({}){ret_sig} {{",
            helper_params.join(", ")
        );

        self.emit_dep_len_reslices(func, sig, &func.body, &env, None, out);
        self.emit_hoisted_reuse_slabs(func, &func.body, out);

        let mut lazy_muts = BTreeSet::new();
        collect_lazy_mutated_vars_block(&func.body, &mut lazy_muts);
        *self.lazy_mutated_vars.borrow_mut() = lazy_muts;

        let mut tmp_counter = 0usize;
        let pre_block = Block {
            stmts: func.body.stmts[..rinfo.stmt_idx].to_vec(),
            tail_expr: None,
            span: func.body.span,
        };
        let post_block = Block {
            stmts: func.body.stmts[rinfo.stmt_idx + 1..].to_vec(),
            tail_expr: func.body.tail_expr.clone(),
            span: func.body.span,
        };
        let mut live_after_fill = liveness_block(&post_block, &LiveSet::new());
        kill_var(&mut live_after_fill, &rinfo.var_name);
        let pre_live_out = liveness_stmt(&func.body.stmts[rinfo.stmt_idx], &live_after_fill);

        let res = (|| -> Result<(), String> {
            self.emit_block_contents(
                &pre_block,
                &mut env,
                &pre_live_out,
                false,
                false,
                1,
                &mut tmp_counter,
                out,
            )?;

            // Emit Perceus local-slab reuse at `rinfo.stmt_idx`:
            // grows once to max needed length, slices `&mut __qme_slab[..len]`, and initializes.
            let Stmt::Let {
                name,
                value: Expr::Call { args, .. },
                ..
            } = &func.body.stmts[rinfo.stmt_idx]
            else {
                return Err("internal reuse_slab stmt mismatch".to_string());
            };
            let mut live_after_len = live_after_fill.clone();
            add_expr_reads(&args[1], &mut live_after_len);
            let len_s = self.emit_expr(&args[0], &env, &live_after_len, &mut tmp_counter)?;
            let init_ty = self.infer_expr_ty(&args[1], &env);
            let init_s = self.emit_expr_owned(&args[1], &env, &live_after_fill, &mut tmp_counter)?;
            let init_s = self.coerce_int_str(init_s, &init_ty, &rinfo.elem_ty);
            let vident = escape_ident(name);
            let _ = writeln!(out, "    let __qme_rlen: usize = ({len_s}) as usize;");
            let _ = writeln!(out, "    let __qme_rinit: {ers} = {init_s};");
            let _ = writeln!(
                out,
                "    if __qme_slab.len() < __qme_rlen {{ __qme_slab.resize(__qme_rlen, __qme_rinit); }}"
            );
            let _ = writeln!(
                out,
                "    let {vident}: &mut [{ers}] = &mut __qme_slab[..__qme_rlen];"
            );
            let _ = writeln!(out, "    {vident}.fill(__qme_rinit);");
            env.insert(
                name.clone(),
                VarInfo::mut_slice(LoweredTy::Array(Box::new(rinfo.elem_ty.clone()))),
            );

            self.emit_block_contents(
                &post_block,
                &mut env,
                &LiveSet::new(),
                true,
                false,
                1,
                &mut tmp_counter,
                out,
            )
        })();

        self.lazy_mutated_vars.borrow_mut().clear();
        self.active_len_usizes.borrow_mut().clear();
        self.active_reuse_slabs.borrow_mut().clear();
        res?;
        out.push_str("}\n\n");

        // Emit ABI-preserving public wrapper for standalone/external calls.
        let _ = writeln!(
            out,
            "pub fn {}{gp}({}){ret_sig} {{\n    let mut __qme_slab: Vec<{ers}> = Vec::new();\n    {helper_name}({})\n}}\n",
            escape_ident(&func.name),
            wrapper_params.join(", "),
            forward_args.join(", ")
        );
        Ok(())
    }

    fn emit_fn(&self, func: &FnDecl, out: &mut String) -> Result<(), String> {
        let sig = self
            .fn_sigs
            .get(&func.name)
            .ok_or_else(|| format!("missing signature for function `{}`", func.name))?;
        let it = self.int_ty();
        *self.active_type_params.borrow_mut() = func.type_params.iter().cloned().collect();
        *self.active_ret_ty.borrow_mut() = sig.ret_ty.clone();
        *self.active_fn_can_abort.borrow_mut() = sig.can_abort;
        *self.active_multishot_effect.borrow_mut() = if sig.can_abort {
            None
        } else {
            sig.multishot_effect.clone()
        };
        let returns_result = sig.can_abort || sig.multishot_effect.is_some();
        self.active_defers.borrow_mut().clear();
        *self.active_inplace_var.borrow_mut() = None;
        self.active_len_usizes.borrow_mut().clear();
        self.active_reuse_slabs.borrow_mut().clear();
        *self.closure_nest_depth.borrow_mut() = 0;

        if let Some(info) = self.inplace_fns.get(&func.name).cloned() {
            let res = self.emit_inplace_fn_and_wrapper(func, sig, &info, out);
            self.active_defers.borrow_mut().clear();
            self.active_type_params.borrow_mut().clear();
            *self.active_ret_ty.borrow_mut() = LoweredTy::Unit;
            *self.active_fn_can_abort.borrow_mut() = false;
            *self.active_multishot_effect.borrow_mut() = None;
            return res;
        }

        if let Some(rinfo) = self.reuse_slab_fns.get(&func.name).cloned() {
            let res = self.emit_reuse_fn_and_wrapper(func, sig, &rinfo, out);
            self.active_defers.borrow_mut().clear();
            self.active_type_params.borrow_mut().clear();
            *self.active_ret_ty.borrow_mut() = LoweredTy::Unit;
            *self.active_fn_can_abort.borrow_mut() = false;
            *self.active_multishot_effect.borrow_mut() = None;
            return res;
        }

        if sig.can_abort {
            self.abort_targets.borrow_mut().push(AbortTarget::FnReturn);
        }

        // Copy-param elimination: if the first statement is `let mut local = param;` where `param`
        // is an Owned parameter never referenced again in the rest of the function body, emit the
        // parameter directly as `mut local: T` to avoid a redundant 24-byte `Vec` stack-slot move.
        let mut renamed_owned_param: Option<(usize, String)> = None;
        if let Some(Stmt::Let {
            name: local,
            mutable: true,
            value: Expr::Var(param_ref, _),
            ..
        }) = func.body.stmts.first()
            && let Some(pidx) = sig
                .params
                .iter()
                .position(|(pn, _, pm)| pn == param_ref && matches!(pm, ParamPassMode::Owned { .. }))
        {
            let collides_other_param = sig
                .params
                .iter()
                .enumerate()
                .any(|(i, (pn, _, _))| i != pidx && pn == local);
            if !collides_other_param {
                let tail_block = Block {
                    stmts: func.body.stmts[1..].to_vec(),
                    tail_expr: func.body.tail_expr.clone(),
                    span: func.body.span,
                };
                let rest_live = liveness_block(&tail_block, &LiveSet::new());
                if !is_var_live(&rest_live, param_ref) {
                    renamed_owned_param = Some((pidx, local.clone()));
                }
            }
        }

        let mut env: BTreeMap<String, VarInfo> = BTreeMap::new();
        let mut params_str = Vec::with_capacity(sig.params.len());
        let mut cap_bounds: Vec<String> = Vec::new();
        for (i, (ast_p, (pname, pty, pass))) in func.params.iter().zip(sig.params.iter()).enumerate()
        {
            if let Some((ridx, ref local_name)) = renamed_owned_param
                && i == ridx
            {
                let ident = escape_ident(local_name);
                params_str.push(format!("mut {ident}: {}", pty.to_owned_rust(it)));
                env.insert(local_name.clone(), VarInfo::owned(pty.clone()));
                continue;
            }
            let ident = escape_ident(pname);
            match pass {
                ParamPassMode::Copy => {
                    params_str.push(format!("{ident}: {}", pty.to_owned_rust(it)));
                    let tb = type_bounds(&ast_p.ty, self.opts.int_width);
                    let nn = type_is_nonneg(&ast_p.ty);
                    env.insert(
                        pname.clone(),
                        VarInfo::owned_with_bounds(pty.clone(), nn, nn, tb, tb),
                    );
                }
                ParamPassMode::Borrowed => {
                    params_str.push(format!("{ident}: {}", pty.to_borrowed_rust(it)));
                    env.insert(pname.clone(), VarInfo::borrowed(pty.clone()));
                }
                ParamPassMode::Owned { mutable } => {
                    let m = if *mutable { "mut " } else { "" };
                    params_str.push(format!("{m}{ident}: {}", pty.to_owned_rust(it)));
                    env.insert(pname.clone(), VarInfo::owned(pty.clone()));
                }
                ParamPassMode::Cap(eff_name) => {
                    let h_ty = format!("__QmeH_{pname}");
                    cap_bounds.push(format!("{h_ty}: QmeCap_{eff_name}"));
                    params_str.push(format!("{ident}: &mut {h_ty}"));
                    env.insert(pname.clone(), VarInfo::cap_ref(eff_name.clone()));
                }
            }
        }

        let mut all_bounds: Vec<String> = func
            .type_params
            .iter()
            .map(|t| format!("{}: Clone + PartialEq", escape_ident(t)))
            .collect();
        all_bounds.extend(cap_bounds);
        let gp = if all_bounds.is_empty() {
            String::new()
        } else {
            format!("<{}>", all_bounds.join(", "))
        };

        let ret_rust = sig.ret_ty.to_owned_rust(it);
        let ret_sig = if sig.can_abort {
            format!(" -> Result<{ret_rust}, QmeAbort>")
        } else if let Some(ref ms_eff) = sig.multishot_effect {
            format!(" -> Result<{ret_rust}, QmeSusp_{ms_eff}>")
        } else if sig.ret_ty == LoweredTy::Unit {
            String::new()
        } else {
            format!(" -> {ret_rust}")
        };

        let _ = writeln!(
            out,
            "pub fn {}{gp}({}){ret_sig} {{",
            escape_ident(&func.name),
            params_str.join(", ")
        );

        let body_to_emit = if renamed_owned_param.is_some() {
            Block {
                stmts: func.body.stmts[1..].to_vec(),
                tail_expr: func.body.tail_expr.clone(),
                span: func.body.span,
            }
        } else {
            func.body.clone()
        };

        self.emit_dep_len_reslices(func, sig, &body_to_emit, &env, None, out);
        self.emit_hoisted_reuse_slabs(func, &body_to_emit, out);

        let mut lazy_muts = BTreeSet::new();
        collect_lazy_mutated_vars_block(&body_to_emit, &mut lazy_muts);
        *self.lazy_mutated_vars.borrow_mut() = lazy_muts;

        let mut tmp_counter = 0usize;
        let live_out = LiveSet::new();
        let res = self.emit_block_contents(
            &body_to_emit,
            &mut env,
            &live_out,
            true,
            returns_result,
            1,
            &mut tmp_counter,
            out,
        );
        self.lazy_mutated_vars.borrow_mut().clear();
        self.active_len_usizes.borrow_mut().clear();
        self.active_reuse_slabs.borrow_mut().clear();
        if res.is_ok()
            && returns_result
            && body_to_emit.tail_expr.is_none()
            && sig.ret_ty == LoweredTy::Unit
            && !matches!(body_to_emit.stmts.last(), Some(Stmt::Return { .. }))
        {
            out.push_str("    Ok(())\n");
        }
        if sig.can_abort {
            self.abort_targets.borrow_mut().pop();
        }
        self.active_defers.borrow_mut().clear();
        self.active_type_params.borrow_mut().clear();
        *self.active_ret_ty.borrow_mut() = LoweredTy::Unit;
        *self.active_fn_can_abort.borrow_mut() = false;
        *self.active_multishot_effect.borrow_mut() = None;
        res?;
        out.push_str("}\n\n");
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_block_contents(
        &self,
        block: &Block,
        env: &mut BTreeMap<String, VarInfo>,
        live_out: &LiveSet,
        tail_wants_owned: bool,
        wrap_tail_ok: bool,
        indent: usize,
        tmp_counter: &mut usize,
        out: &mut String,
    ) -> Result<(), String> {
        let mut live_after_stmts: Vec<LiveSet> = vec![LiveSet::new(); block.stmts.len()];
        let mut cur_live = live_out.clone();
        if let Some(tail) = &block.tail_expr {
            add_expr_reads(tail, &mut cur_live);
        }
        for i in (0..block.stmts.len()).rev() {
            live_after_stmts[i] = cur_live.clone();
            cur_live = liveness_stmt(&block.stmts[i], &cur_live);
        }

        let mut local_env = env.clone();
        let mut idx = 0usize;
        while idx < block.stmts.len() {
            // Tail-call forwarding peephole:
            //   `x = expr; return x;`  ==>  `return expr;`
            //   `let x = expr; return x;` ==> `return expr;`
            // Eliminates redundant `Drop`-flag moves on `Vec<T>` and unlocks LLVM sibling
            // tail-call optimization (e.g. `quicksort_range`, `make_tree_into`).
            if idx + 1 < block.stmts.len()
                && let Stmt::Return {
                    value: Expr::Var(ret_var, _),
                    ..
                } = &block.stmts[idx + 1]
            {
                let forward_rhs = match &block.stmts[idx] {
                    Stmt::Assign { name, value, .. }
                        if name == ret_var
                            && local_env
                                .get(name)
                                .is_none_or(|info| info.capture == CaptureKind::Local) =>
                    {
                        let is_self_set = matches!(
                            value,
                            Expr::MethodCall { receiver, method, args, .. }
                            if method == "set_inplace"
                                && args.len() == 2
                                && matches!(receiver.as_ref(), Expr::Var(rv, _) if rv == name)
                        ) || matches!(
                            value,
                            Expr::Call { callee, args, .. }
                            if (callee == "vec_push" && args.len() == 2
                                || callee == "vec_set" && args.len() == 3)
                                && matches!(args.first(), Some(Expr::Var(rv, _)) if rv == name)
                        );
                        if is_self_set { None } else { Some(value) }
                    }
                    Stmt::Let { name, value, .. }
                        if name == ret_var && !is_borrow_expr(value, &local_env) =>
                    {
                        Some(value)
                    }
                    _ => None,
                };
                if let Some(rhs) = forward_rhs {
                    let pad = "    ".repeat(indent);
                    let empty = LiveSet::new();
                    if let Some(ref ip_var) = *self.active_inplace_var.borrow()
                        && ip_var == ret_var
                    {
                        if let Some(call_s) = self.try_emit_inplace_call(
                            rhs,
                            ip_var,
                            &local_env,
                            &empty,
                            tmp_counter,
                        )? {
                            let _ = writeln!(out, "{pad}return {call_s};");
                            idx += 2;
                            continue;
                        }
                    } else {
                        let val_ty = self.infer_expr_ty(rhs, &local_env);
                        let val_s = self.emit_expr_owned(rhs, &local_env, &empty, tmp_counter)?;
                        let ret_ty = self.active_ret_ty.borrow().clone();
                        let val_s = self.coerce_int_str(val_s, &val_ty, &ret_ty);
                        if *self.active_fn_can_abort.borrow()
                            || self.active_multishot_effect.borrow().is_some()
                        {
                            let _ = writeln!(out, "{pad}return Ok({val_s});");
                        } else {
                            let _ = writeln!(out, "{pad}return {val_s};");
                        }
                        idx += 2;
                        continue;
                    }
                }
            }

            // Structured exit-flag loop peephole:
            //   `let mut done = false; while !done { ...; if cond { done = true; } else { ... } }`
            //   `let mut running = true; while running { ...; if cond { running = false; } else { ... } }`
            // Lowers directly to `loop { ...; if cond { break; } else { ... } }` with zero flag register.
            if idx + 1 < block.stmts.len()
                && let Stmt::Let {
                    name: flag,
                    mutable: true,
                    value: Expr::Bool(init_val, _),
                    ..
                } = &block.stmts[idx]
                && let Stmt::While { cond, body, .. } = &block.stmts[idx + 1]
                && !is_var_live(&live_after_stmts[idx + 1], flag)
                && is_matching_exit_flag_cond(cond, flag, *init_val)
                && can_lower_exit_flag_body(body, flag, !*init_val)
            {
                let pad = "    ".repeat(indent);
                let mut loop_head = live_after_stmts[idx + 1].clone();
                for _ in 0..4 {
                    let body_in = liveness_block(body, &loop_head);
                    let mut next = live_after_stmts[idx + 1].clone();
                    next.extend(body_in);
                    if next == loop_head {
                        break;
                    }
                    loop_head = next;
                }
                let _ = writeln!(out, "{pad}loop {{");
                self.emit_exit_flag_loop_body(
                    body,
                    flag,
                    !*init_val,
                    &mut local_env,
                    &loop_head,
                    indent + 1,
                    tmp_counter,
                    out,
                )?;
                let _ = writeln!(out, "{pad}}}");
                idx += 2;
                continue;
            }

            // 3-statement in-place swap idiom peephole:
            //   `let tmp = a[i]; a[i] = a[j]; a[j] = tmp;`  ==>  `a.swap((i) as usize, (j) as usize);`
            // Eliminates redundant bounds checks on repeated index accesses in tight reversal/sort loops.
            if idx + 2 < block.stmts.len()
                && let Some((arr, i_expr, j_expr, tmp_name)) = match_swap_idiom(
                    &block.stmts[idx],
                    &block.stmts[idx + 1],
                    &block.stmts[idx + 2],
                )
                && !is_var_live(&live_after_stmts[idx + 2], tmp_name)
            {
                let pad = "    ".repeat(indent);
                let mut live_i = live_after_stmts[idx + 2].clone();
                add_expr_reads(j_expr, &mut live_i);
                let i_s = self.emit_expr(i_expr, &local_env, &live_i, tmp_counter)?;
                let j_s =
                    self.emit_expr(j_expr, &local_env, &live_after_stmts[idx + 2], tmp_counter)?;
                let _ = writeln!(
                    out,
                    "{pad}{}.swap(({i_s}) as usize, ({j_s}) as usize);",
                    escape_ident(arr)
                );
                idx += 3;
                continue;
            }

            // 2-statement in-place `vec_pop` peephole:
            //   `let (s2, top) = vec_pop(stack); stack = s2;` ==> `let top = stack.pop().unwrap_or(default);`
            // Eliminates moving `Vec<T>` out and back in across a tuple temporary.
            if idx + 1 < block.stmts.len()
                && let Stmt::LetTuple {
                    bindings,
                    value: Expr::Call { callee, args, .. },
                    ..
                } = &block.stmts[idx]
                && callee == "vec_pop"
                && args.len() == 1
                && bindings.len() == 2
                && let Expr::Var(vec_var, _) = &args[0]
                && let Stmt::Assign {
                    name: assign_var,
                    value: Expr::Var(rhs_var, _),
                    ..
                } = &block.stmts[idx + 1]
                && assign_var == vec_var
                && rhs_var == &bindings[0].name
                && !is_var_live(&live_after_stmts[idx + 1], &bindings[0].name)
            {
                let pad = "    ".repeat(indent);
                let elem_ty = match local_env.get(vec_var) {
                    Some(VarInfo {
                        ty: LoweredTy::Array(et),
                        ..
                    }) => (**et).clone(),
                    _ => LoweredTy::Int,
                };
                let def_s = self.emit_default_value_expr(&elem_ty);
                let lhs = self.emit_var_lhs(vec_var, &local_env);
                let top_b = &bindings[1];
                if top_b.name == "_" {
                    let _ = writeln!(out, "{pad}let _ = {lhs}.pop();");
                } else {
                    let mut_kw = if top_b.mutable { "mut " } else { "" };
                    let top_ident = escape_ident(&top_b.name);
                    let _ = writeln!(
                        out,
                        "{pad}let {mut_kw}{top_ident} = {lhs}.pop().unwrap_or({def_s});"
                    );
                    local_env.insert(top_b.name.clone(), VarInfo::owned(elem_ty));
                }
                idx += 2;
                continue;
            }

            // Tail `defer` expression when this is the final statement of a value-producing block.
            if idx + 1 == block.stmts.len()
                && block.tail_expr.is_none()
                && tail_wants_owned
                && let Stmt::Defer { cleanup, body, .. } = &block.stmts[idx]
                && block_produces_value(body)
            {
                let pad = "    ".repeat(indent);
                let mut live_after_body = live_out.clone();
                add_expr_reads(cleanup, &mut live_after_body);
                self.active_defers.borrow_mut().push(DeferFrame {
                    cleanup: cleanup.clone(),
                    env: local_env.clone(),
                });
                let _ = writeln!(out, "{pad}{{");
                let emit_res = self.emit_block_contents(
                    body,
                    &mut local_env,
                    &live_after_body,
                    true,
                    wrap_tail_ok,
                    indent + 1,
                    tmp_counter,
                    out,
                );
                self.active_defers.borrow_mut().pop();
                emit_res?;
                let _ = writeln!(out, "{pad}}}");
                idx += 1;
                continue;
            }

            // Tail `if ... { e1 } else { e2 }` expression when this is the final statement of a value-producing block.
            if idx + 1 == block.stmts.len()
                && block.tail_expr.is_none()
                && tail_wants_owned
                && let Stmt::If {
                    cond,
                    then_block,
                    else_block: Some(eb),
                    ..
                } = &block.stmts[idx]
                && block_produces_value(then_block)
                && block_produces_value(eb)
            {
                let pad = "    ".repeat(indent);
                let mut live_after_cond = liveness_block(then_block, live_out);
                live_after_cond.extend(liveness_block(eb, live_out));
                let cond_s = self.emit_expr(cond, &local_env, &live_after_cond, tmp_counter)?;
                let _ = writeln!(out, "{pad}if {cond_s} {{");
                self.emit_block_contents(
                    then_block,
                    &mut local_env,
                    live_out,
                    true,
                    wrap_tail_ok,
                    indent + 1,
                    tmp_counter,
                    out,
                )?;
                let _ = writeln!(out, "{pad}}} else {{");
                self.emit_block_contents(
                    eb,
                    &mut local_env,
                    live_out,
                    true,
                    wrap_tail_ok,
                    indent + 1,
                    tmp_counter,
                    out,
                )?;
                let _ = writeln!(out, "{pad}}}");
                idx += 1;
                continue;
            }

            self.emit_stmt(
                &block.stmts[idx],
                &mut local_env,
                &live_after_stmts[idx],
                indent,
                tmp_counter,
                out,
            )?;
            idx += 1;
        }

        if let Some(tail) = &block.tail_expr {
            let pad = "    ".repeat(indent);
            if tail_wants_owned
                && let Some(ref ip_var) = *self.active_inplace_var.borrow()
            {
                if matches!(tail.as_ref(), Expr::Var(v, _) if v == ip_var) {
                    return Ok(());
                }
                if let Some(call_s) =
                    self.try_emit_inplace_call(tail, ip_var, &local_env, live_out, tmp_counter)?
                {
                    let _ = writeln!(out, "{pad}{call_s};");
                    return Ok(());
                }
            }
            let expr_s = if tail_wants_owned {
                self.emit_expr_owned(tail, &local_env, live_out, tmp_counter)?
            } else {
                self.emit_expr(tail, &local_env, live_out, tmp_counter)?
            };
            if wrap_tail_ok {
                let _ = writeln!(out, "{pad}Ok({expr_s})");
            } else {
                let _ = writeln!(out, "{pad}{expr_s}");
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_exit_flag_loop_body(
        &self,
        block: &Block,
        flag: &str,
        exit_val: bool,
        env: &mut BTreeMap<String, VarInfo>,
        live_out: &LiveSet,
        indent: usize,
        tmp_counter: &mut usize,
        out: &mut String,
    ) -> Result<(), String> {
        let mut live_after_stmts: Vec<LiveSet> = vec![LiveSet::new(); block.stmts.len()];
        let mut cur_live = live_out.clone();
        for i in (0..block.stmts.len()).rev() {
            live_after_stmts[i] = cur_live.clone();
            cur_live = liveness_stmt(&block.stmts[i], &cur_live);
        }

        let mut local_env = env.clone();
        let last_idx = block.stmts.len().saturating_sub(1);
        for (i, stmt) in block.stmts.iter().enumerate() {
            if i == last_idx {
                self.emit_exit_flag_tail_stmt(
                    stmt,
                    flag,
                    exit_val,
                    &mut local_env,
                    &live_after_stmts[i],
                    indent,
                    tmp_counter,
                    out,
                )?;
            } else {
                self.emit_stmt(
                    stmt,
                    &mut local_env,
                    &live_after_stmts[i],
                    indent,
                    tmp_counter,
                    out,
                )?;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_exit_flag_tail_stmt(
        &self,
        stmt: &Stmt,
        flag: &str,
        exit_val: bool,
        env: &mut BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        indent: usize,
        tmp_counter: &mut usize,
        out: &mut String,
    ) -> Result<(), String> {
        let pad = "    ".repeat(indent);
        match stmt {
            Stmt::Assign {
                name,
                value: Expr::Bool(v, _),
                ..
            } if name == flag && *v == exit_val => {
                let _ = writeln!(out, "{pad}break;");
                Ok(())
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let mut live_after_cond = liveness_block(then_block, live_after);
                if let Some(eb) = else_block {
                    live_after_cond.extend(liveness_block(eb, live_after));
                } else {
                    live_after_cond.extend(live_after.iter().cloned());
                }
                let cond_s = self.emit_expr(cond, env, &live_after_cond, tmp_counter)?;
                let _ = writeln!(out, "{pad}if {cond_s} {{");
                self.emit_exit_flag_loop_body(
                    then_block,
                    flag,
                    exit_val,
                    env,
                    live_after,
                    indent + 1,
                    tmp_counter,
                    out,
                )?;
                if let Some(eb) = else_block {
                    let _ = writeln!(out, "{pad}}} else {{");
                    self.emit_exit_flag_loop_body(
                        eb,
                        flag,
                        exit_val,
                        env,
                        live_after,
                        indent + 1,
                        tmp_counter,
                        out,
                    )?;
                }
                let _ = writeln!(out, "{pad}}}");
                Ok(())
            }
            other => self.emit_stmt(other, env, live_after, indent, tmp_counter, out),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_stmt(
        &self,
        stmt: &Stmt,
        env: &mut BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        indent: usize,
        tmp_counter: &mut usize,
        out: &mut String,
    ) -> Result<(), String> {
        let pad = "    ".repeat(indent);
        let it = self.int_ty();
        match stmt {
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => Ok(()),
            Stmt::Let {
                name,
                mutable,
                mode,
                ty,
                value,
                ..
            } => {
                let mut live_after_rhs = live_after.clone();
                kill_var(&mut live_after_rhs, name);

                let ident = escape_ident(name);

                // Specialize `let t: [1/Aff] once Lazy<T> = lazy { ... };` (zero-box FnOnce)
                // and `let t: [many] Lazy<T> = lazy { ... };` (zero-box stack QmeManyLazy).
                if let Expr::Lazy { body, .. } = value {
                    let is_once = mode.linearity == Linearity::Once
                        || ty
                            .as_ref()
                            .is_some_and(|t| t.mode.linearity == Linearity::Once);
                    let inner_ty = match ty.as_ref().map(|t| self.lower_type(t)) {
                        Some(LoweredTy::LazyOnce(i) | LoweredTy::LazyMany(i)) => *i,
                        _ => self.infer_expr_ty(body, env),
                    };
                    *self.closure_nest_depth.borrow_mut() += 1;
                    let body_res = self.emit_expr_owned(body, env, &LiveSet::new(), tmp_counter);
                    *self.closure_nest_depth.borrow_mut() -= 1;
                    let body_s = body_res?;
                    let use_move = !expr_captures_local_cell(body, env);
                    let mv = if use_move { "move " } else { "" };
                    if is_once {
                        let _ = writeln!(out, "{pad}let {ident} = {mv}|| {body_s};");
                        env.insert(
                            name.clone(),
                            VarInfo::owned(LoweredTy::LazyOnce(Box::new(inner_ty))),
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "{pad}let {ident} = QmeManyLazy::new({mv}|| {body_s});"
                        );
                        env.insert(
                            name.clone(),
                            VarInfo::owned(LoweredTy::LazyMany(Box::new(inner_ty))),
                        );
                    }
                    return Ok(());
                }

                let is_borrow_init = is_borrow_expr(value, env);
                let inferred_ty = ty
                    .as_ref()
                    .map(|t| self.lower_type(t))
                    .unwrap_or_else(|| self.infer_expr_ty(value, env));

                // Promote mutable locals mutated inside `lazy { ... }` / closures to `RefCell`
                // so multiple thunks and the enclosing scope share safe interior mutability (`#![forbid(unsafe_code)]`).
                if *mutable && self.lazy_mutated_vars.borrow().contains(name) {
                    let val_ty = self.infer_expr_ty(value, env);
                    let rhs_s = self.emit_expr_owned(value, env, &live_after_rhs, tmp_counter)?;
                    let rhs_s = self.coerce_int_str(rhs_s, &val_ty, &inferred_ty);
                    let ty_ann = if !inferred_ty.has_unknown() {
                        format!(": core::cell::RefCell<{}>", inferred_ty.to_owned_rust(it))
                    } else {
                        String::new()
                    };
                    let _ = writeln!(
                        out,
                        "{pad}let {ident}{ty_ann} = core::cell::RefCell::new({rhs_s});"
                    );
                    env.insert(
                        name.clone(),
                        VarInfo::captured(inferred_ty, CaptureKind::LocalCell(ident)),
                    );
                    return Ok(());
                }

                let needs_mut = *mutable || mode.uniqueness == Uniqueness::Unique;
                let mut_kw = if needs_mut { "mut " } else { "" };

                if is_borrow_init && !needs_mut {
                    let rhs_s = self.emit_borrow_expr(value, env, &live_after_rhs, tmp_counter)?;
                    let _ = writeln!(out, "{pad}let {ident} = {rhs_s};");
                    env.insert(name.clone(), VarInfo::borrowed(inferred_ty));
                } else {
                    let val_ty = self.infer_expr_ty(value, env);
                    let rhs_s = self.emit_expr_owned(value, env, &live_after_rhs, tmp_counter)?;
                    let rhs_s = self.coerce_int_str(rhs_s, &val_ty, &inferred_ty);
                    let omit_inferred_generic = ty.is_none()
                        && match &inferred_ty {
                            LoweredTy::Struct(n, a) => {
                                a.is_empty()
                                    && self
                                        .structs
                                        .get(n)
                                        .is_some_and(|s| !s.type_params.is_empty())
                            }
                            LoweredTy::Enum(n, a) => {
                                a.is_empty()
                                    && self.enums.get(n).is_some_and(|e| !e.type_params.is_empty())
                            }
                            _ => false,
                        };
                    let ty_ann = if !inferred_ty.has_unknown() && !omit_inferred_generic {
                        format!(": {}", inferred_ty.to_owned_rust(it))
                    } else {
                        String::new()
                    };
                    let _ = writeln!(out, "{pad}let {mut_kw}{ident}{ty_ann} = {rhs_s};");
                    let is_nat_typed = ty.as_ref().is_some_and(type_is_nonneg);
                    let decl_bounds = ty
                        .as_ref()
                        .and_then(|t| type_bounds(t, self.opts.int_width))
                        .or_else(|| {
                            lowered_int_range(&inferred_ty, self.opts.int_width)
                                .map(|(lo, hi, _)| (lo, hi))
                        });
                    let live_bounds = if !needs_mut {
                        let init_b = expr_bounds(value, env, self.opts.int_width);
                        intersect_opt_bounds(decl_bounds, init_b)
                    } else {
                        decl_bounds
                    };
                    let nonneg = is_nat_typed
                        || (!needs_mut && expr_is_nonneg(value, env))
                        || live_bounds.is_some_and(|(lo, _)| lo >= 0);
                    env.insert(
                        name.clone(),
                        VarInfo::owned_with_bounds(
                            inferred_ty,
                            nonneg,
                            is_nat_typed,
                            decl_bounds,
                            live_bounds,
                        ),
                    );
                }
                Ok(())
            }
            Stmt::LetTuple {
                bindings,
                ty,
                value,
                ..
            } => {
                let mut live_after_rhs = live_after.clone();
                for b in bindings {
                    if b.name != "_" {
                        kill_var(&mut live_after_rhs, &b.name);
                    }
                }
                let rhs_s = self.emit_expr_owned(value, env, &live_after_rhs, tmp_counter)?;
                let tuple_ty = ty
                    .as_ref()
                    .map(|t| self.lower_type(t))
                    .unwrap_or_else(|| self.infer_expr_ty(value, env));
                let elem_tys = match &tuple_ty {
                    LoweredTy::Tuple(ts) => ts.clone(),
                    _ => vec![LoweredTy::Unknown; bindings.len()],
                };
                let parts: Vec<String> = bindings
                    .iter()
                    .map(|b| {
                        if b.name == "_" {
                            "_".to_string()
                        } else if b.mutable {
                            format!("mut {}", escape_ident(&b.name))
                        } else {
                            escape_ident(&b.name)
                        }
                    })
                    .collect();
                let _ = writeln!(out, "{pad}let ({}) = {rhs_s};", parts.join(", "));
                for (b, ety) in bindings.iter().zip(elem_tys) {
                    if b.name != "_" {
                        env.insert(b.name.clone(), VarInfo::owned(ety));
                    }
                }
                Ok(())
            }
            Stmt::Assign { name, value, .. } => {
                // Fast-path Perceus `unique` in-place mutation:
                //   `h = h.set_inplace(idx, val);` -> `h[(idx) as usize] = val;`
                if let Expr::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                } = value
                    && method == "set_inplace"
                    && args.len() == 2
                    && matches!(receiver.as_ref(), Expr::Var(rv, _) if rv == name)
                {
                    return self.emit_index_assign_stmt(
                        name,
                        &args[0],
                        &args[1],
                        env,
                        live_after,
                        indent,
                        tmp_counter,
                        out,
                    );
                }
                // Fast-path pass-through `unique Array` in-place call:
                //   `a = f(..., a, ...);` -> `__qme_inplace_f(..., &mut a, ...);`
                if let Some(call_s) =
                    self.try_emit_inplace_call(value, name, env, live_after, tmp_counter)?
                {
                    let _ = writeln!(out, "{pad}{call_s};");
                    return Ok(());
                }
                // Fast-path in-place Vec ops:
                //   `v = vec_push(v, x);` -> `v.push(x);`
                //   `v = vec_set(v, i, x);` -> `v[i as usize] = x;`
                if let Expr::Call { callee, args, .. } = value {
                    if callee == "vec_push"
                        && args.len() == 2
                        && matches!(&args[0], Expr::Var(rv, _) if rv == name)
                    {
                        let mut live_after_val = live_after.clone();
                        live_after_val.insert(LivePlace::Whole(name.clone()));
                        let val_ty = self.infer_expr_ty(&args[1], env);
                        let val_s =
                            self.emit_expr_owned(&args[1], env, &live_after_val, tmp_counter)?;
                        let val_s = if let Some(VarInfo {
                            ty: LoweredTy::Array(elem_ty),
                            ..
                        }) = env.get(name)
                        {
                            self.coerce_int_str(val_s, &val_ty, elem_ty)
                        } else {
                            val_s
                        };
                        let lhs = self.emit_var_lhs(name, env);
                        let mut rhs_reads = LiveSet::new();
                        add_expr_reads(&args[1], &mut rhs_reads);
                        if is_var_live(&rhs_reads, name) {
                            let vtmp = next_tmp(tmp_counter, "pval");
                            let _ = writeln!(out, "{pad}{{ let {vtmp} = {val_s}; {lhs}.push({vtmp}); }}");
                        } else {
                            let _ = writeln!(out, "{pad}{lhs}.push({val_s});");
                        }
                        return Ok(());
                    }
                    if callee == "vec_set"
                        && args.len() == 3
                        && matches!(&args[0], Expr::Var(rv, _) if rv == name)
                    {
                        return self.emit_index_assign_stmt(
                            name,
                            &args[1],
                            &args[2],
                            env,
                            live_after,
                            indent,
                            tmp_counter,
                            out,
                        );
                    }
                }

                let mut live_after_rhs = live_after.clone();
                kill_var(&mut live_after_rhs, name);
                let val_ty = self.infer_expr_ty(value, env);
                let rhs_s = self.emit_expr_owned(value, env, &live_after_rhs, tmp_counter)?;
                let rhs_s = if let Some(info) = env.get(name) {
                    self.coerce_int_str(rhs_s, &val_ty, &info.ty)
                } else {
                    rhs_s
                };
                if let Some(info) = env.get_mut(name) {
                    info.usize_alias = None;
                    info.is_nonneg = info.is_nat_typed || info.ty.is_unsigned_int();
                    info.bounds = info.decl_bounds;
                }
                let lhs = self.emit_var_lhs(name, env);
                let is_cell = env.get(name).is_some_and(|i| {
                    matches!(i.capture, CaptureKind::SelfCell | CaptureKind::LocalCell(_))
                });
                if is_cell {
                    let vtmp = next_tmp(tmp_counter, "cval");
                    let _ = writeln!(out, "{pad}{{ let {vtmp} = {rhs_s}; {lhs} = {vtmp}; }}");
                } else {
                    let _ = writeln!(out, "{pad}{lhs} = {rhs_s};");
                }
                Ok(())
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => self.emit_index_assign_stmt(
                target,
                index,
                value,
                env,
                live_after,
                indent,
                tmp_counter,
                out,
            ),
            Stmt::FieldAssign {
                target,
                field,
                value,
                ..
            } => {
                let mut live_after_val = live_after.clone();
                live_after_val.insert(LivePlace::Whole(target.clone()));
                let val_ty = self.infer_expr_ty(value, env);
                let val_s = self.emit_expr_owned(value, env, &live_after_val, tmp_counter)?;
                let field_ty = env
                    .get(target)
                    .map(|info| match &info.ty {
                        LoweredTy::Struct(sname, targs) => {
                            self.lookup_struct_field_ty(sname, targs, field)
                        }
                        _ => LoweredTy::Unknown,
                    })
                    .unwrap_or(LoweredTy::Unknown);
                let val_s = self.coerce_int_str(val_s, &val_ty, &field_ty);
                let lhs = self.emit_var_lhs(target, env);
                let fident = escape_field(field);
                let mut rhs_reads = LiveSet::new();
                add_expr_reads(value, &mut rhs_reads);
                if is_var_live(&rhs_reads, target)
                    || env.get(target).is_some_and(|i| {
                        matches!(i.capture, CaptureKind::SelfCell | CaptureKind::LocalCell(_))
                    })
                {
                    let vtmp = next_tmp(tmp_counter, "fval");
                    let _ = writeln!(
                        out,
                        "{pad}{{ let {vtmp} = {val_s}; {lhs}.{fident} = {vtmp}; }}"
                    );
                } else {
                    let _ = writeln!(out, "{pad}{lhs}.{fident} = {val_s};");
                }
                Ok(())
            }
            Stmt::Break { .. } => {
                let _ = writeln!(out, "{pad}break;");
                Ok(())
            }
            Stmt::Continue { .. } => {
                let _ = writeln!(out, "{pad}continue;");
                Ok(())
            }
            Stmt::Return { value, .. } => {
                let empty = LiveSet::new();
                if let Some(ref ip_var) = *self.active_inplace_var.borrow() {
                    if matches!(value, Expr::Var(v, _) if v == ip_var) {
                        let _ = writeln!(out, "{pad}return;");
                        return Ok(());
                    }
                    if let Some(call_s) =
                        self.try_emit_inplace_call(value, ip_var, env, &empty, tmp_counter)?
                    {
                        let _ = writeln!(out, "{pad}return {call_s};");
                        return Ok(());
                    }
                }
                let val_ty = self.infer_expr_ty(value, env);
                let val_s = self.emit_expr_owned(value, env, &empty, tmp_counter)?;
                let ret_ty = self.active_ret_ty.borrow().clone();
                let val_s = self.coerce_int_str(val_s, &val_ty, &ret_ty);
                if *self.active_fn_can_abort.borrow()
                    || self.active_multishot_effect.borrow().is_some()
                {
                    let _ = writeln!(out, "{pad}return Ok({val_s});");
                } else {
                    let _ = writeln!(out, "{pad}return {val_s};");
                }
                Ok(())
            }
            Stmt::Defer { cleanup, body, .. } => {
                // Core-QME `defer` (ADR-019 Live Crack A) is strictly ABORT-ONLY:
                // - Normal scope completion (or normal `return`) skips `cleanup` (0 executions -> no double-free,
                //   0 instructions on the hot normal path!).
                // - Abnormal abortive exit unwinds `active_defers` in reverse (LIFO) order before
                //   immediately diverging (`return Err` or `break 'prov Err`), allowing rustc to prove
                //   non-Copy linear handles are moved on at most one branch with zero clones!
                let mut live_after_body = live_after.clone();
                add_expr_reads(cleanup, &mut live_after_body);

                self.active_defers.borrow_mut().push(DeferFrame {
                    cleanup: cleanup.clone(),
                    env: env.clone(),
                });
                let _ = writeln!(out, "{pad}{{");
                let mut body_env = env.clone();
                let body_res = self.emit_block_contents(
                    body,
                    &mut body_env,
                    &live_after_body,
                    false,
                    false,
                    indent + 1,
                    tmp_counter,
                    out,
                );
                self.active_defers.borrow_mut().pop();
                body_res?;
                let _ = writeln!(out, "{pad}}}");
                Ok(())
            }
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                // Compute loop-carried liveness for the body.
                let mut body_in = LiveSet::new();
                for _ in 0..4 {
                    let mut exit = live_after.clone();
                    exit.extend(body_in.iter().cloned());
                    let mut next = liveness_block(body, &exit);
                    kill_var(&mut next, var);
                    if next == body_in {
                        break;
                    }
                    body_in = next;
                }
                let mut body_live_out = live_after.clone();
                body_live_out.extend(body_in);

                let mut live_after_start = body_live_out.clone();
                add_expr_reads(end, &mut live_after_start);
                let end_ty = self.infer_expr_ty(end, env);
                let end_s = self.emit_expr(end, env, &body_live_out, tmp_counter)?;
                let dep_len_usize = match end {
                    Expr::Var(ev, _) => self.active_len_usizes.borrow().get(ev).cloned(),
                    _ => None,
                };
                let end_usize_s = if let Some(ref dep_u) = dep_len_usize {
                    dep_u.clone()
                } else if end_ty.is_unsigned_int() {
                    format!("({end_s}) as usize")
                } else if end_ty.is_fixed_int() {
                    format!("(({end_s}) as {it}).max(0_{it}) as usize")
                } else {
                    format!("({end_s}).max(0_{it}) as usize")
                };
                let mut body_env = env.clone();
                widen_mutated_in_block(body, &mut body_env);
                let start_b = expr_bounds(start, env, self.opts.int_width);
                let end_b = expr_bounds(end, env, self.opts.int_width);
                let loop_var_bounds = match (start_b, end_b) {
                    (Some((s_lo, _)), Some((_, e_hi))) => {
                        let hi = if *inclusive { e_hi } else { e_hi.saturating_sub(1) };
                        if s_lo <= hi { Some((s_lo, hi)) } else { None }
                    }
                    _ => None,
                };
                if var != "_" {
                    body_env.insert(
                        var.clone(),
                        VarInfo::owned_with_bounds(
                            LoweredTy::Int,
                            loop_var_bounds.is_some_and(|(lo, _)| lo >= 0),
                            false,
                            loop_var_bounds,
                            loop_var_bounds,
                        ),
                    );
                }

                // Slice-copy idiom recognition:
                //   `for i in 0..n { dst[i] = src[i]; }` ==> `dst[..n].copy_from_slice(&src[..n]);`
                // Emits a single bounds check + vectorized memcpy (`vmovdqu`) in safe Rust.
                if !*inclusive
                    && matches!(start, Expr::Int(0, _))
                    && body.tail_expr.is_none()
                    && body.stmts.len() == 1
                    && let Stmt::IndexAssign {
                        target: dst,
                        index: Expr::Var(i1, _),
                        value: Expr::Index { base, index, .. },
                        ..
                    } = &body.stmts[0]
                    && let (Expr::Var(src, _), Expr::Var(i2, _)) = (base.as_ref(), index.as_ref())
                    && i1 == var
                    && i2 == var
                    && dst != src
                    && env.get(src).is_some_and(|v| v.ty.is_array())
                {
                    let len_tmp = next_tmp(tmp_counter, "len");
                    let _ = writeln!(
                        out,
                        "{pad}{{ let {len_tmp} = {end_usize_s}; {}[..{len_tmp}].copy_from_slice(&{}[..{len_tmp}]); }}",
                        escape_ident(dst),
                        escape_ident(src)
                    );
                    return Ok(());
                }

                // Native `usize` induction variable for non-negative exclusive ranges `s..end`:
                // eliminates `i128` 2-register loop arithmetic and lets LLVM elide slice bounds checks
                // and auto-vectorize loops like `for i in 0..n { a[i] = b[i]; }`.
                if !*inclusive
                    && let Expr::Int(s_val, _) = start
                    && *s_val >= 0
                {
                    let idx_var = next_tmp(tmp_counter, "u");
                    let _ = writeln!(
                        out,
                        "{pad}for {idx_var} in ({s_val}_usize)..({end_usize_s}) {{"
                    );
                    if var != "_" {
                        let inner_pad = "    ".repeat(indent + 1);
                        let vident = escape_ident(var);
                        let _ = writeln!(out, "{inner_pad}let {vident}: {it} = {idx_var} as {it};");
                        let u_bounds = loop_var_bounds.or_else(|| {
                            lowered_int_range(&LoweredTy::Int, self.opts.int_width)
                                .map(|(_, hi, _)| (*s_val, hi))
                        });
                        body_env.insert(
                            var.clone(),
                            VarInfo::loop_index(LoweredTy::Int, idx_var, u_bounds),
                        );
                    }
                    self.emit_block_contents(
                        body,
                        &mut body_env,
                        &body_live_out,
                        false,
                        false,
                        indent + 1,
                        tmp_counter,
                        out,
                    )?;
                    let _ = writeln!(out, "{pad}}}");
                } else {
                    let start_s = self.emit_expr(start, env, &live_after_start, tmp_counter)?;
                    let dots = if *inclusive { "..=" } else { ".." };
                    let vident = if var == "_" {
                        "_".to_string()
                    } else {
                        escape_ident(var)
                    };
                    let _ = writeln!(out, "{pad}for {vident} in ({start_s}){dots}({end_s}) {{");
                    self.emit_block_contents(
                        body,
                        &mut body_env,
                        &body_live_out,
                        false,
                        false,
                        indent + 1,
                        tmp_counter,
                        out,
                    )?;
                    let _ = writeln!(out, "{pad}}}");
                }
                widen_mutated_in_block(body, env);
                Ok(())
            }
            Stmt::While { cond, body, .. } => {
                widen_mutated_in_block(body, env);
                let mut head = live_after.clone();
                add_expr_reads(cond, &mut head);
                for _ in 0..4 {
                    let body_in = liveness_block(body, &head);
                    let mut next = live_after.clone();
                    add_expr_reads(cond, &mut next);
                    next.extend(body_in);
                    if next == head {
                        break;
                    }
                    head = next;
                }
                if matches!(cond, Expr::Bool(true, _)) {
                    let _ = writeln!(out, "{pad}loop {{");
                } else {
                    let cond_s = self.emit_expr(cond, env, &head, tmp_counter)?;
                    let _ = writeln!(out, "{pad}while {cond_s} {{");
                }
                let mut body_env = env.clone();
                narrow_env_from_cond(cond, true, &mut body_env);
                self.emit_block_contents(
                    body,
                    &mut body_env,
                    &head,
                    false,
                    false,
                    indent + 1,
                    tmp_counter,
                    out,
                )?;
                let _ = writeln!(out, "{pad}}}");
                widen_mutated_in_block(body, env);
                Ok(())
            }
            Stmt::Loop { body, .. } => {
                widen_mutated_in_block(body, env);
                let mut body_in = LiveSet::new();
                for _ in 0..4 {
                    let next = liveness_block(body, &body_in);
                    if next == body_in {
                        break;
                    }
                    body_in = next;
                }
                let _ = writeln!(out, "{pad}loop {{");
                let mut body_env = env.clone();
                self.emit_block_contents(
                    body,
                    &mut body_env,
                    &body_in,
                    false,
                    false,
                    indent + 1,
                    tmp_counter,
                    out,
                )?;
                let _ = writeln!(out, "{pad}}}");
                widen_mutated_in_block(body, env);
                Ok(())
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let mut live_after_cond = liveness_block(then_block, live_after);
                if let Some(eb) = else_block {
                    live_after_cond.extend(liveness_block(eb, live_after));
                } else {
                    live_after_cond.extend(live_after.iter().cloned());
                }
                let cond_s = self.emit_expr(cond, env, &live_after_cond, tmp_counter)?;
                let _ = writeln!(out, "{pad}if {cond_s} {{");
                let mut then_env = env.clone();
                narrow_env_from_cond(cond, true, &mut then_env);
                self.emit_block_contents(
                    then_block,
                    &mut then_env,
                    live_after,
                    false,
                    false,
                    indent + 1,
                    tmp_counter,
                    out,
                )?;
                if let Some(eb) = else_block {
                    let _ = writeln!(out, "{pad}}} else {{");
                    let mut else_env = env.clone();
                    narrow_env_from_cond(cond, false, &mut else_env);
                    self.emit_block_contents(
                        eb,
                        &mut else_env,
                        live_after,
                        false,
                        false,
                        indent + 1,
                        tmp_counter,
                        out,
                    )?;
                    widen_mutated_in_block(then_block, env);
                    widen_mutated_in_block(eb, env);
                } else {
                    if block_always_exits(then_block) {
                        narrow_env_from_cond(cond, false, env);
                    } else {
                        widen_mutated_in_block(then_block, env);
                    }
                }
                let _ = writeln!(out, "{pad}}}");
                Ok(())
            }
            Stmt::Expr { expr, .. } => {
                let s = self.emit_expr(expr, env, live_after, tmp_counter)?;
                let _ = writeln!(out, "{pad}{s};");
                Ok(())
            }
        }
    }

    fn emit_index_usize(
        &self,
        index: &Expr,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        if let Expr::Var(v, _) = index
            && let Some(u_alias) = env.get(v).and_then(|i| i.usize_alias.as_ref())
        {
            return Ok(u_alias.clone());
        }
        let idx_s = self.emit_expr(index, env, live_after, tmp_counter)?;
        Ok(format!("({idx_s}) as usize"))
    }

    fn try_emit_inplace_call(
        &self,
        expr: &Expr,
        target_var: &str,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<Option<String>, String> {
        let Expr::Call { callee, args, .. } = expr else {
            return Ok(None);
        };
        let Some(info) = self.inplace_fns.get(callee) else {
            return Ok(None);
        };
        let Some(sig) = self.fn_sigs.get(callee) else {
            return Ok(None);
        };
        let Some(Expr::Var(arg_var, _)) = args.get(info.param_idx) else {
            return Ok(None);
        };
        if arg_var != target_var {
            return Ok(None);
        }
        let Some(tinfo) = env.get(target_var) else {
            return Ok(None);
        };
        if tinfo.capture != CaptureKind::Local || tinfo.is_borrowed || !tinfo.ty.is_array() {
            return Ok(None);
        }
        // Ensure no other argument reads `target_var` (avoids `&mut x` / `&x` borrow conflicts).
        for (j, arg) in args.iter().enumerate() {
            if j == info.param_idx {
                continue;
            }
            let mut reads = LiveSet::new();
            add_expr_reads(arg, &mut reads);
            if is_var_live(&reads, target_var) {
                return Ok(None);
            }
        }
        let mut emitted_args = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let mut live_i = live_after.clone();
            for rem in &args[i + 1..] {
                add_expr_reads(rem, &mut live_i);
            }
            if i == info.param_idx {
                let ident = escape_ident(target_var);
                if tinfo.is_mut_slice {
                    emitted_args.push(format!("&mut *{ident}"));
                } else {
                    emitted_args.push(format!("&mut {ident}"));
                }
                continue;
            }
            let (pty, pass) = sig
                .params
                .get(i)
                .map_or((&LoweredTy::Unknown, &ParamPassMode::Copy), |(_, t, m)| {
                    (t, m)
                });
            let arg_ty = self.infer_expr_ty(arg, env);
            let arg_s = match pass {
                ParamPassMode::Copy => {
                    let s = self.emit_expr(arg, env, &live_i, tmp_counter)?;
                    self.coerce_int_str(s, &arg_ty, pty)
                }
                ParamPassMode::Borrowed => {
                    self.emit_borrow_expr(arg, env, &live_i, tmp_counter)?
                }
                ParamPassMode::Owned { .. } => {
                    let s = self.emit_expr_owned(arg, env, &live_i, tmp_counter)?;
                    self.coerce_int_str(s, &arg_ty, pty)
                }
                ParamPassMode::Cap(_) => {
                    if let Expr::Var(vname, _) = arg {
                        let ident = escape_ident(vname);
                        if env.get(vname).is_some_and(|i| i.is_cap_ref) {
                            format!("&mut *{ident}")
                        } else {
                            format!("&mut {ident}")
                        }
                    } else {
                        let s = self.emit_expr(arg, env, &live_i, tmp_counter)?;
                        format!("&mut ({s})")
                    }
                }
            };
            emitted_args.push(arg_s);
        }
        Ok(Some(format!(
            "__qme_inplace_{}({})",
            escape_ident(callee),
            emitted_args.join(", ")
        )))
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_index_assign_stmt(
        &self,
        target: &str,
        index: &Expr,
        value: &Expr,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        indent: usize,
        tmp_counter: &mut usize,
        out: &mut String,
    ) -> Result<(), String> {
        let pad = "    ".repeat(indent);

        let mut live_after_idx = live_after.clone();
        live_after_idx.insert(LivePlace::Whole(target.to_string()));
        add_expr_reads(value, &mut live_after_idx);

        let mut live_after_val = live_after.clone();
        live_after_val.insert(LivePlace::Whole(target.to_string()));

        let idx_u = self.emit_index_usize(index, env, &live_after_idx, tmp_counter)?;
        let val_ty = self.infer_expr_ty(value, env);
        let val_s = self.emit_expr_owned(value, env, &live_after_val, tmp_counter)?;
        let val_s = if let Some(VarInfo {
            ty: LoweredTy::Array(elem_ty),
            ..
        }) = env.get(target)
        {
            self.coerce_int_str(val_s, &val_ty, elem_ty)
        } else {
            val_s
        };

        let tident = self.emit_var_lhs(target, env);
        let is_cell = env.get(target).is_some_and(|i| {
            matches!(i.capture, CaptureKind::SelfCell | CaptureKind::LocalCell(_))
        });

        // Avoid Rust borrow-checker conflicts when `index` or `value` reads `target`
        // (e.g., `out[i] = f(&out)`): binding SSA locals compiles to identical assembly.
        let mut rhs_reads = LiveSet::new();
        add_expr_reads(index, &mut rhs_reads);
        add_expr_reads(value, &mut rhs_reads);
        if is_var_live(&rhs_reads, target) || is_cell {
            let idx_tmp = next_tmp(tmp_counter, "idx");
            let val_tmp = next_tmp(tmp_counter, "val");
            let _ = writeln!(
                out,
                "{pad}{{ let {idx_tmp} = {idx_u}; let {val_tmp} = {val_s}; {tident}[{idx_tmp}] = {val_tmp}; }}"
            );
        } else {
            let _ = writeln!(out, "{pad}{tident}[{idx_u}] = {val_s};");
        }
        Ok(())
    }

    fn emit_var_lhs(&self, name: &str, env: &BTreeMap<String, VarInfo>) -> String {
        let ident = escape_ident(name);
        match env.get(name).map(|i| &i.capture) {
            Some(CaptureKind::SelfMutRef) => format!("(*self.{ident})"),
            Some(CaptureKind::SelfVal) => format!("self.{ident}"),
            Some(CaptureKind::SelfRef) => format!("(*self.{ident})"),
            Some(CaptureKind::SelfCell) => format!("(*self.{ident}.borrow_mut())"),
            Some(CaptureKind::LocalCell(cell)) => format!("(*{cell}.borrow_mut())"),
            Some(CaptureKind::StateMutRef) => format!("(*__qme_st.{ident})"),
            _ => ident,
        }
    }

    fn emit_var_read(&self, name: &str, env: &BTreeMap<String, VarInfo>) -> String {
        let ident = escape_ident(name);
        match env.get(name).map(|i| &i.capture) {
            Some(CaptureKind::SelfMutRef) => format!("(*self.{ident})"),
            Some(CaptureKind::SelfVal) => format!("self.{ident}"),
            Some(CaptureKind::SelfRef) => format!("(*self.{ident})"),
            Some(CaptureKind::SelfCell) => format!("(*self.{ident}.borrow())"),
            Some(CaptureKind::LocalCell(cell)) => format!("(*{cell}.borrow())"),
            Some(CaptureKind::StateMutRef) => format!("(*__qme_st.{ident})"),
            _ => ident,
        }
    }

    fn emit_var_owned(
        &self,
        name: &str,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
    ) -> String {
        let ident = escape_ident(name);
        let Some(info) = env.get(name) else {
            return ident;
        };
        match &info.capture {
            CaptureKind::Local => {
                if info.ty.is_copy() {
                    return ident;
                }
                if info.is_borrowed || info.is_mut_slice {
                    if info.ty.is_array() {
                        return format!("({ident}).to_vec()");
                    }
                    if info.ty == LoweredTy::Str {
                        return format!("({ident}).to_string()");
                    }
                    return format!("({ident}).clone()");
                }
                if is_var_live(live_after, name) {
                    return format!("({ident}).clone()");
                }
                ident
            }
            CaptureKind::SelfVal => format!("self.{ident}"),
            CaptureKind::SelfMutRef | CaptureKind::SelfRef => {
                if info.ty.is_copy() {
                    format!("(*self.{ident})")
                } else {
                    format!("(*self.{ident}).clone()")
                }
            }
            CaptureKind::SelfCell => {
                if info.ty.is_copy() {
                    format!("(*self.{ident}.borrow())")
                } else {
                    format!("self.{ident}.borrow().clone()")
                }
            }
            CaptureKind::LocalCell(cell) => {
                if info.ty.is_copy() {
                    format!("(*{cell}.borrow())")
                } else {
                    format!("{cell}.borrow().clone()")
                }
            }
            CaptureKind::StateMutRef => {
                if info.ty.is_copy() {
                    format!("(*__qme_st.{ident})")
                } else {
                    format!("(*__qme_st.{ident}).clone()")
                }
            }
        }
    }

    fn emit_var_borrow(&self, name: &str, env: &BTreeMap<String, VarInfo>) -> String {
        let ident = escape_ident(name);
        match env.get(name) {
            Some(info) => match &info.capture {
                CaptureKind::Local => {
                    if info.is_borrowed {
                        ident
                    } else if info.is_mut_slice {
                        format!("&*{ident}")
                    } else {
                        format!("&{ident}")
                    }
                }
                CaptureKind::SelfMutRef => format!("(&*self.{ident})"),
                CaptureKind::SelfVal => format!("(&self.{ident})"),
                CaptureKind::SelfRef => format!("(self.{ident})"),
                CaptureKind::SelfCell => format!("(&*self.{ident}.borrow())"),
                CaptureKind::LocalCell(cell) => format!("(&*{cell}.borrow())"),
                CaptureKind::StateMutRef => format!("(&*__qme_st.{ident})"),
            },
            None => format!("&{ident}"),
        }
    }

    fn emit_expr_owned(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        match expr {
            Expr::Var(name, _) => {
                if name.contains("::") {
                    return Ok(escape_path(name));
                }
                Ok(self.emit_var_owned(name, env, live_after))
            }
            Expr::Field { base, field, .. } => {
                let fty = self.infer_expr_ty(expr, env);
                let base_s = self.emit_expr(base, env, live_after, tmp_counter)?;
                let access = format!("{base_s}.{}", escape_field(field));
                if fty.is_copy() {
                    return Ok(access);
                }
                if let Expr::Var(v, _) = base.as_ref() {
                    let base_borrowed = env.get(v).is_some_and(|i| i.is_borrowed);
                    if base_borrowed || is_field_live(live_after, v, field) {
                        return Ok(format!("({access}).clone()"));
                    }
                    return Ok(access);
                }
                Ok(access)
            }
            Expr::Index { base, index, .. } => {
                let elem_ty = self.infer_expr_ty(expr, env);
                let mut live_after_base = live_after.clone();
                add_expr_reads(index, &mut live_after_base);
                let base_s = self.emit_expr(base, env, &live_after_base, tmp_counter)?;
                let idx_u = self.emit_index_usize(index, env, live_after, tmp_counter)?;
                if is_copy_lowered_ty(&elem_ty, &self.copy_structs) {
                    Ok(format!("{base_s}[{idx_u}]"))
                } else {
                    Ok(format!("({base_s}[{idx_u}]).clone()"))
                }
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } if method == "get" && args.len() == 1 => {
                let elem_ty = self.infer_expr_ty(expr, env);
                let mut live_after_recv = live_after.clone();
                add_expr_reads(&args[0], &mut live_after_recv);
                let recv_s = self.emit_expr(receiver, env, &live_after_recv, tmp_counter)?;
                let idx_u = self.emit_index_usize(&args[0], env, live_after, tmp_counter)?;
                if is_copy_lowered_ty(&elem_ty, &self.copy_structs) {
                    Ok(format!("{recv_s}[{idx_u}]"))
                } else {
                    Ok(format!("({recv_s}[{idx_u}]).clone()"))
                }
            }
            _ => self.emit_expr(expr, env, live_after, tmp_counter),
        }
    }

    fn emit_borrow_expr(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        // Zero-copy shortcut: `Array::clone(x)` passed to a borrowed `&[T]` parameter needs no clone!
        if let Expr::Call { callee, args, .. } = expr
            && callee == "Array::clone"
            && args.len() == 1
        {
            return self.emit_borrow_expr(&args[0], env, live_after, tmp_counter);
        }
        // `x.borrow(r)` -> borrow of `x` directly.
        if let Expr::MethodCall {
            receiver, method, ..
        } = expr
            && method == "borrow"
        {
            return self.emit_borrow_expr(receiver, env, live_after, tmp_counter);
        }
        if let Expr::Var(name, _) = expr {
            return Ok(self.emit_var_borrow(name, env));
        }
        let s = self.emit_expr(expr, env, live_after, tmp_counter)?;
        Ok(format!("&({s})"))
    }

    fn emit_expr(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let it = self.int_ty();
        match expr {
            Expr::Unit(_)
            | Expr::ObsProbe { .. }
            | Expr::ObsDiagram { .. }
            | Expr::DefEq { .. }
            | Expr::Forall { .. }
            | Expr::Exists { .. } => Ok("()".to_string()),
            Expr::Int(n, _) => {
                if *n < 0 {
                    Ok(format!("({n}_{it})"))
                } else if self.opts.int_width == IntWidth::I64 && *n > i64::MAX as i128 {
                    Ok(format!("{n}_u64"))
                } else {
                    Ok(format!("{n}_{it}"))
                }
            }
            Expr::Float(s, _) => Ok(format!("{s}_f64")),
            Expr::Bool(b, _) => Ok(if *b { "true" } else { "false" }.to_string()),
            Expr::Str(s, _) => Ok(format!("String::from({s:?})")),
            Expr::Var(name, _) => {
                if name.contains("::") {
                    Ok(escape_path(name))
                } else {
                    Ok(self.emit_var_read(name, env))
                }
            }
            Expr::Unary { op, operand, .. } => {
                let inner = self.emit_expr(operand, env, live_after, tmp_counter)?;
                let sym = match op {
                    UnOp::Not => "!",
                    UnOp::Neg => "-",
                };
                Ok(format!("({sym}({inner}))"))
            }
            Expr::Binary { op, lhs, rhs, .. } => {
                let mut live_after_lhs = live_after.clone();
                add_expr_reads(rhs, &mut live_after_lhs);
                let l_ty = self.infer_expr_ty(lhs, env);
                let r_ty = self.infer_expr_ty(rhs, env);
                let mut l = self.emit_expr(lhs, env, &live_after_lhs, tmp_counter)?;
                let mut r = self.emit_expr(rhs, env, live_after, tmp_counter)?;
                if !matches!(
                    op,
                    BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Shl | BinOp::Shr
                ) {
                    if l_ty.is_fixed_int() && r_ty == LoweredTy::Int {
                        r = self.coerce_int_str(r, &r_ty, &l_ty);
                    } else if r_ty.is_fixed_int() && l_ty == LoweredTy::Int {
                        l = self.coerce_int_str(l, &l_ty, &r_ty);
                    }
                }
                // Refinement-guided strength reduction: for proven non-negative `Nat` / loop-index
                // integers, exact division/modulo by a power of two lowers to a single shift/mask.
                if matches!(op, BinOp::Div | BinOp::Rem)
                    && l_ty.is_any_int()
                    && let Expr::Int(k, _) = rhs.as_ref()
                    && *k > 0
                    && (*k as u128).is_power_of_two()
                    && expr_is_nonneg(lhs, env)
                {
                    let shift = (*k as u128).trailing_zeros();
                    if matches!(op, BinOp::Div) {
                        return Ok(format!("(({l}) >> {shift}_u32)"));
                    }
                    let mask = *k - 1;
                    let mask_ty = if l_ty.is_fixed_int() {
                        l_ty.to_owned_rust(it)
                    } else {
                        it.to_string()
                    };
                    return Ok(format!("(({l}) & {mask}_{mask_ty})"));
                }
                // Refinement & interval-proven overflow elision: when static QME refinements,
                // `Nat`/unsigned bounds, loop ranges, and branch guards prove the exact mathematical
                // result fits strictly inside `[T::MIN, T::MAX]`, emit `.wrapping_*` so overflow-trapping
                // builds (`-C overflow-checks=yes` / `OverflowMode::Trap`) pay zero trap/unroll overhead.
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl)
                    && l_ty.is_any_int()
                    && r_ty.is_any_int()
                {
                    let res_ty = if matches!(op, BinOp::Shl)
                        || l_ty.is_fixed_int()
                        || !r_ty.is_fixed_int()
                    {
                        &l_ty
                    } else {
                        &r_ty
                    };
                    if let Some((tmin, tmax, bits)) = lowered_int_range(res_ty, self.opts.int_width)
                        && let Some((lo, hi)) = expr_bounds(expr, env, self.opts.int_width)
                        && lo >= tmin
                        && hi <= tmax
                    {
                        match op {
                            BinOp::Add => return Ok(format!("(({l}).wrapping_add({r}))")),
                            BinOp::Sub => return Ok(format!("(({l}).wrapping_sub({r}))")),
                            BinOp::Mul => return Ok(format!("(({l}).wrapping_mul({r}))")),
                            BinOp::Shl => {
                                if let Some((s_lo, s_hi)) =
                                    expr_bounds(rhs, env, self.opts.int_width)
                                    && s_lo >= 0
                                    && s_hi < i128::from(bits)
                                {
                                    return Ok(format!("(({l}).wrapping_shl(({r}) as u32))"));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                match op {
                    BinOp::Implies => Ok(format!("(!({l}) || ({r}))")),
                    BinOp::Eq | BinOp::Ne => {
                        let sym = if matches!(op, BinOp::Eq) { "==" } else { "!=" };
                        let l_bor = matches!(lhs.as_ref(), Expr::Var(v, _) if env.get(v).is_some_and(|i| i.is_borrowed));
                        let r_bor = matches!(rhs.as_ref(), Expr::Var(v, _) if env.get(v).is_some_and(|i| i.is_borrowed));
                        if l_bor && !r_bor {
                            r = format!("&({r})");
                        } else if r_bor && !l_bor {
                            l = format!("&({l})");
                        }
                        Ok(format!("(({l}) {sym} ({r}))"))
                    }
                    _ => Ok(format!("(({l}) {op} ({r}))")),
                }
            }
            Expr::Call { callee, args, .. } => {
                self.emit_call(callee, args, env, live_after, tmp_counter)
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                ..
            } => self.emit_method_call(receiver, method, args, env, live_after, tmp_counter),
            Expr::Field { base, field, .. } => {
                let base_s = self.emit_expr(base, env, live_after, tmp_counter)?;
                Ok(format!("{base_s}.{}", escape_field(field)))
            }
            Expr::Index { base, index, .. } => {
                let mut live_after_base = live_after.clone();
                add_expr_reads(index, &mut live_after_base);
                let base_s = self.emit_expr(base, env, &live_after_base, tmp_counter)?;
                let idx_u = self.emit_index_usize(index, env, live_after, tmp_counter)?;
                Ok(format!("{base_s}[{idx_u}]"))
            }
            Expr::Tuple(elems, _) => {
                if elems.is_empty() {
                    return Ok("()".to_string());
                }
                let mut parts = Vec::with_capacity(elems.len());
                for (i, e) in elems.iter().enumerate() {
                    let mut live_i = live_after.clone();
                    for rem in &elems[i + 1..] {
                        add_expr_reads(rem, &mut live_i);
                    }
                    parts.push(self.emit_expr_owned(e, env, &live_i, tmp_counter)?);
                }
                if parts.len() == 1 {
                    Ok(format!("({},)", parts[0]))
                } else {
                    Ok(format!("({})", parts.join(", ")))
                }
            }
            Expr::ArrayLit(elems, _) => {
                let mut parts = Vec::with_capacity(elems.len());
                for (i, e) in elems.iter().enumerate() {
                    let mut live_i = live_after.clone();
                    for rem in &elems[i + 1..] {
                        add_expr_reads(rem, &mut live_i);
                    }
                    parts.push(self.emit_expr_owned(e, env, &live_i, tmp_counter)?);
                }
                Ok(format!("vec![{}]", parts.join(", ")))
            }
            Expr::StructLit {
                name, fields, base, ..
            } => {
                let mut parts = Vec::with_capacity(fields.len() + usize::from(base.is_some()));
                for (i, (fname, fexpr)) in fields.iter().enumerate() {
                    let mut live_i = live_after.clone();
                    for (_, rem) in &fields[i + 1..] {
                        add_expr_reads(rem, &mut live_i);
                    }
                    if let Some(b) = base {
                        add_expr_reads(b, &mut live_i);
                    }
                    let val_ty = self.infer_expr_ty(fexpr, env);
                    let mut val_s = self.emit_expr_owned(fexpr, env, &live_i, tmp_counter)?;
                    let expected_fty = self.lookup_struct_field_ty(name, &[], fname);
                    val_s = self.coerce_int_str(val_s, &val_ty, &expected_fty);
                    parts.push(format!("{}: {val_s}", escape_ident(fname)));
                }
                if let Some(b) = base {
                    let all_overridden = self
                        .structs
                        .get(name)
                        .is_some_and(|st| fields.len() >= st.fields.len());
                    let base_s = self.emit_expr_owned(b, env, live_after, tmp_counter)?;
                    if all_overridden {
                        return Ok(format!(
                            "{{ let _ = {base_s}; {} {{ {} }} }}",
                            escape_ident(name),
                            parts.join(", ")
                        ));
                    }
                    parts.push(format!("..{base_s}"));
                }
                Ok(format!("{} {{ {} }}", escape_ident(name), parts.join(", ")))
            }
            Expr::Match {
                scrutinee, arms, ..
            } => self.emit_match(scrutinee, arms, env, live_after, tmp_counter),
            Expr::Region { body, .. } | Expr::Block(body) => {
                let mut buf = String::from("{\n");
                let mut inner_env = env.clone();
                self.emit_block_contents(
                    body,
                    &mut inner_env,
                    live_after,
                    true,
                    false,
                    2,
                    tmp_counter,
                    &mut buf,
                )?;
                buf.push_str("    }");
                Ok(buf)
            }
            Expr::Provide {
                cap_name,
                effect_name,
                clauses,
                body,
                ..
            } => {
                let eff_decl = self.effects.get(effect_name).copied().ok_or_else(|| {
                    format!("`provide` references unknown effect `{effect_name}` during codegen")
                })?;
                match eff_decl.cfl {
                    ControlFlowLinearity::LinearOneShot => {
                        if clauses.is_empty() {
                            let cap_ident = escape_ident(cap_name);
                            let handler_ty = format!("QmeDefaultHandler_{effect_name}");
                            let mut inner_env = env.clone();
                            inner_env
                                .insert(cap_name.clone(), VarInfo::cap_local(effect_name.clone()));
                            let mut buf = String::from("{\n");
                            let _ =
                                writeln!(buf, "        let mut {cap_ident} = {handler_ty}::default();");
                            self.emit_block_contents(
                                body,
                                &mut inner_env,
                                live_after,
                                true,
                                false,
                                2,
                                tmp_counter,
                                &mut buf,
                            )?;
                            buf.push_str("    }");
                            Ok(buf)
                        } else {
                            self.emit_linear_provide_with_clauses(
                                cap_name,
                                effect_name,
                                eff_decl,
                                clauses,
                                body,
                                env,
                                live_after,
                                tmp_counter,
                            )
                        }
                    }
                    ControlFlowLinearity::AbortiveOneShot => self.emit_abortive_provide(
                        cap_name,
                        effect_name,
                        eff_decl,
                        clauses,
                        body,
                        env,
                        live_after,
                        tmp_counter,
                    ),
                    ControlFlowLinearity::Multishot => self.emit_multishot_provide(
                        cap_name,
                        effect_name,
                        eff_decl,
                        clauses,
                        body,
                        env,
                        live_after,
                        tmp_counter,
                    ),
                }
            }
            Expr::Perform { cap, op, args, .. } => {
                let eff_name = match env.get(cap) {
                    Some(VarInfo {
                        ty: LoweredTy::Cap(eff),
                        ..
                    }) => eff.clone(),
                    _ => {
                        return Err(format!(
                            "effect operation `perform {cap}.{op}` references unknown capability `{cap}`"
                        ));
                    }
                };
                let eff_decl = self.effects.get(&eff_name).copied().ok_or_else(|| {
                    format!("effect `{eff_name}` for `perform {cap}.{op}` is not declared")
                })?;
                let op_decl = eff_decl.ops.iter().find(|o| o.name == *op).ok_or_else(|| {
                    format!("effect `{eff_name}` has no operation `{op}`")
                })?;
                let mut emitted_args = Vec::with_capacity(args.len());
                for (i, arg) in args.iter().enumerate() {
                    let mut live_i = live_after.clone();
                    for rem in &args[i + 1..] {
                        add_expr_reads(rem, &mut live_i);
                    }
                    let expected_ty = op_decl
                        .params
                        .get(i)
                        .map(|p| self.lower_type(&p.ty))
                        .unwrap_or(LoweredTy::Unknown);
                    let arg_ty = self.infer_expr_ty(arg, env);
                    let raw_s = if expected_ty.is_copy() {
                        self.emit_expr(arg, env, &live_i, tmp_counter)?
                    } else {
                        self.emit_expr_owned(arg, env, &live_i, tmp_counter)?
                    };
                    emitted_args.push(self.coerce_int_str(raw_s, &arg_ty, &expected_ty));
                }
                let call_s = format!(
                    "{}.op_{op}({})",
                    escape_ident(cap),
                    emitted_args.join(", ")
                );
                if eff_decl.cfl == ControlFlowLinearity::AbortiveOneShot {
                    self.wrap_abort_expr(&call_s, Some(&eff_name), tmp_counter)
                } else if eff_decl.cfl == ControlFlowLinearity::Multishot {
                    if self.active_multishot_effect.borrow().as_deref() == Some(eff_name.as_str()) {
                        Ok(format!("({call_s})?"))
                    } else {
                        Ok(format!("({call_s}).expect(\"unhandled multishot effect\")"))
                    }
                } else {
                    Ok(call_s)
                }
            }
            Expr::Closure { params, body, .. } => {
                let mut pparts = Vec::with_capacity(params.len());
                let mut inner_env = env.clone();
                for p in params {
                    let pty = self.lower_type(&p.ty);
                    if pty.has_unknown() {
                        pparts.push(escape_ident(&p.name));
                    } else {
                        pparts.push(format!(
                            "{}: {}",
                            escape_ident(&p.name),
                            pty.to_owned_rust(it)
                        ));
                    }
                    inner_env.insert(p.name.clone(), VarInfo::owned(pty));
                }
                *self.closure_nest_depth.borrow_mut() += 1;
                let body_res = self.emit_expr_owned(body, &inner_env, &LiveSet::new(), tmp_counter);
                *self.closure_nest_depth.borrow_mut() -= 1;
                let body_s = body_res?;
                Ok(format!("|{}| {body_s}", pparts.join(", ")))
            }
            Expr::Thunk { body, .. } => {
                *self.closure_nest_depth.borrow_mut() += 1;
                let body_res = self.emit_expr_owned(body, env, &LiveSet::new(), tmp_counter);
                *self.closure_nest_depth.borrow_mut() -= 1;
                let body_s = body_res?;
                Ok(format!("|| {body_s}"))
            }
            Expr::Lazy { body, .. } => {
                *self.closure_nest_depth.borrow_mut() += 1;
                let body_res = self.emit_expr_owned(body, env, &LiveSet::new(), tmp_counter);
                *self.closure_nest_depth.borrow_mut() -= 1;
                let body_s = body_res?;
                let mv = if expr_captures_local_cell(body, env) {
                    ""
                } else {
                    "move "
                };
                let ret_is_once = matches!(*self.active_ret_ty.borrow(), LoweredTy::LazyOnce(_));
                if ret_is_once {
                    Ok(format!("{mv}|| {body_s}"))
                } else {
                    Ok(format!("QmeManyLazy::new({mv}|| {body_s})"))
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_linear_provide_with_clauses(
        &self,
        cap_name: &str,
        effect_name: &str,
        eff_decl: &EffectDecl,
        clauses: &[HandlerOpClause],
        body: &Block,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let it = self.int_ty();
        let cap_ident = escape_ident(cap_name);
        let h_struct = next_tmp(tmp_counter, "Handler");

        // Collect outer free variables used in handler clauses (reads or writes).
        let mut clause_vars = BTreeSet::new();
        let mut clause_mut_vars = BTreeSet::new();
        for c in clauses {
            let mut reads = liveness_block(&c.body, &LiveSet::new());
            for p in &c.params {
                kill_var(&mut reads, &p.name);
            }
            for lp in &reads {
                match lp {
                    LivePlace::Whole(v) | LivePlace::Field(v, _) => {
                        if env.contains_key(v) && v != cap_name {
                            clause_vars.insert(v.clone());
                        }
                    }
                }
            }
            for v in env.keys() {
                if v != cap_name
                    && !c.params.iter().any(|p| p.name == *v)
                    && block_mutates_var(&c.body, v)
                {
                    clause_vars.insert(v.clone());
                    clause_mut_vars.insert(v.clone());
                }
            }
        }

        // Determine capture strategy for each captured variable:
        // - If accessed in `body` AND mutated in either handler or body -> `RefCell` (shared)
        // - Else if mutated in handler -> `&'__qme_h mut T` (zero-overhead!)
        // - Else if Copy -> `T` (by value)
        // - Else -> `&'__qme_h T` (shared ref)
        let mut shared_cells: Vec<(String, String, LoweredTy)> = Vec::new();
        let mut struct_fields: Vec<(String, String, String, CaptureKind, LoweredTy)> = Vec::new();
        let mut needs_lifetime = false;

        for v in &clause_vars {
            let info = &env[v];
            if matches!(info.ty, LoweredTy::Cap(_)) {
                continue;
            }
            let ident = escape_ident(v);
            let rust_ty = info.ty.to_owned_rust(it);
            let used_in_body = block_mentions_var_anywhere(body, v);
            let mut_in_clause = clause_mut_vars.contains(v);
            let mut_in_body = block_mutates_var(body, v);
            if used_in_body && (mut_in_clause || mut_in_body) {
                let cell_name = next_tmp(tmp_counter, "cell");
                needs_lifetime = true;
                shared_cells.push((v.clone(), cell_name.clone(), info.ty.clone()));
                struct_fields.push((
                    v.clone(),
                    format!("{ident}: &'__qme_h core::cell::RefCell<{rust_ty}>"),
                    format!("{ident}: &{cell_name}"),
                    CaptureKind::SelfCell,
                    info.ty.clone(),
                ));
            } else if mut_in_clause {
                needs_lifetime = true;
                let init_ref = match &info.capture {
                    CaptureKind::Local => format!("&mut {ident}"),
                    CaptureKind::SelfMutRef => format!("&mut *self.{ident}"),
                    CaptureKind::StateMutRef => format!("&mut *__qme_st.{ident}"),
                    _ => format!("&mut {ident}"),
                };
                struct_fields.push((
                    v.clone(),
                    format!("{ident}: &'__qme_h mut {rust_ty}"),
                    format!("{ident}: {init_ref}"),
                    CaptureKind::SelfMutRef,
                    info.ty.clone(),
                ));
            } else if info.ty.is_copy() {
                let init_v = self.emit_var_read(v, env);
                struct_fields.push((
                    v.clone(),
                    format!("{ident}: {rust_ty}"),
                    format!("{ident}: {init_v}"),
                    CaptureKind::SelfVal,
                    info.ty.clone(),
                ));
            } else {
                needs_lifetime = true;
                let init_ref = self.emit_var_borrow(v, env);
                struct_fields.push((
                    v.clone(),
                    format!("{ident}: &'__qme_h {rust_ty}"),
                    format!("{ident}: {init_ref}"),
                    CaptureKind::SelfRef,
                    info.ty.clone(),
                ));
            }
        }

        let lt_decl = if needs_lifetime { "<'__qme_h>" } else { "" };
        let mut buf = String::from("{\n");
        for (v, cell_name, _) in &shared_cells {
            let init_v = self.emit_var_owned(v, env, &LiveSet::new());
            let _ = writeln!(
                buf,
                "        let {cell_name} = core::cell::RefCell::new({init_v});"
            );
        }
        let _ = writeln!(buf, "        struct {h_struct}{lt_decl} {{");
        for (_, fdecl, _, _, _) in &struct_fields {
            let _ = writeln!(buf, "            {fdecl},");
        }
        buf.push_str("        }\n");
        let _ = writeln!(
            buf,
            "        impl{lt_decl} QmeCap_{effect_name} for {h_struct}{lt_decl} {{"
        );

        let saved_abort = *self.active_fn_can_abort.borrow();
        let saved_ms = self.active_multishot_effect.borrow().clone();
        let saved_ret = self.active_ret_ty.borrow().clone();
        let saved_resume = self.active_resume.borrow().clone();

        for op in &eff_decl.ops {
            let op_ident = &op.name;
            let ret_lty = self.lower_type(&op.ret_ty);
            let rty = ret_lty.to_owned_rust(it);
            let ret_sig = if rty == "()" {
                String::new()
            } else {
                format!(" -> {rty}")
            };
            let matching_clause = clauses.iter().find(|c| c.name == op.name);
            let mut params_str = vec!["&mut self".to_string()];
            let mut clause_env: BTreeMap<String, VarInfo> = BTreeMap::new();
            for (v, _, _, ckind, vty) in &struct_fields {
                clause_env.insert(v.clone(), VarInfo::captured(vty.clone(), ckind.clone()));
            }
            if let Some(clause) = matching_clause {
                for (cp, ep) in clause.params.iter().zip(op.params.iter()) {
                    let pty = self.lower_type(&ep.ty);
                    let pident = escape_ident(&cp.name);
                    params_str.push(format!("{pident}: {}", pty.to_owned_rust(it)));
                    clause_env.insert(cp.name.clone(), VarInfo::owned(pty));
                }
            } else {
                for ep in &op.params {
                    let pty = self.lower_type(&ep.ty);
                    let pident = escape_ident(&ep.name);
                    params_str.push(format!("{pident}: {}", pty.to_owned_rust(it)));
                }
            }
            buf.push_str("            #[inline(always)]\n");
            let _ = writeln!(
                buf,
                "            fn op_{op_ident}({}){ret_sig} {{",
                params_str.join(", ")
            );
            if let Some(clause) = matching_clause {
                *self.active_fn_can_abort.borrow_mut() = false;
                *self.active_multishot_effect.borrow_mut() = None;
                *self.active_ret_ty.borrow_mut() = ret_lty.clone();
                *self.active_resume.borrow_mut() = Some(CodegenResume::LinearOneShot);
                let emit_res = self.emit_block_contents(
                    &clause.body,
                    &mut clause_env,
                    &LiveSet::new(),
                    true,
                    false,
                    4,
                    tmp_counter,
                    &mut buf,
                );
                *self.active_fn_can_abort.borrow_mut() = saved_abort;
                *self.active_multishot_effect.borrow_mut() = saved_ms.clone();
                *self.active_ret_ty.borrow_mut() = saved_ret.clone();
                *self.active_resume.borrow_mut() = saved_resume.clone();
                emit_res?;
            } else if !matches!(ret_lty, LoweredTy::Unit | LoweredTy::Unknown) {
                let def = self.emit_default_value_expr(&ret_lty);
                let _ = writeln!(buf, "                {def}");
            }
            buf.push_str("            }\n");
        }
        buf.push_str("        }\n");

        let inits: Vec<&str> = struct_fields.iter().map(|(_, _, i, _, _)| i.as_str()).collect();
        let _ = writeln!(
            buf,
            "        let mut {cap_ident} = {h_struct} {{ {} }};",
            inits.join(", ")
        );

        let mut inner_env = env.clone();
        inner_env.insert(cap_name.to_string(), VarInfo::cap_local(effect_name.to_string()));
        for (v, cell_name, vty) in &shared_cells {
            inner_env.insert(
                v.clone(),
                VarInfo::captured(vty.clone(), CaptureKind::LocalCell(cell_name.clone())),
            );
        }

        if shared_cells.is_empty() {
            self.emit_block_contents(
                body,
                &mut inner_env,
                live_after,
                true,
                false,
                2,
                tmp_counter,
                &mut buf,
            )?;
        } else {
            let res_tmp = next_tmp(tmp_counter, "pres");
            let _ = writeln!(buf, "        let {res_tmp} = {{");
            self.emit_block_contents(
                body,
                &mut inner_env,
                live_after,
                true,
                false,
                3,
                tmp_counter,
                &mut buf,
            )?;
            buf.push_str("        };\n");
            let _ = writeln!(buf, "        drop({cap_ident});");
            for (v, cell_name, _) in &shared_cells {
                let lhs = self.emit_var_lhs(v, env);
                let _ = writeln!(buf, "        {lhs} = {cell_name}.into_inner();");
            }
            let _ = writeln!(buf, "        {res_tmp}");
        }
        buf.push_str("    }");
        Ok(buf)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_abortive_provide(
        &self,
        cap_name: &str,
        effect_name: &str,
        eff_decl: &EffectDecl,
        clauses: &[HandlerOpClause],
        body: &Block,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let it = self.int_ty();
        let cap_ident = escape_ident(cap_name);
        let mut inner_env = env.clone();
        inner_env.insert(cap_name.to_string(), VarInfo::cap_local(effect_name.to_string()));

        let prov_ty = self.infer_block_ty(body, &inner_env);
        let prov_rust_ty = prov_ty.to_owned_rust(it);
        let lbl = next_tmp(tmp_counter, "prov");
        let res_var = next_tmp(tmp_counter, "pres");
        let ab_var = next_tmp(tmp_counter, "ab");
        let outer_target = self.abort_targets.borrow().last().cloned();
        let defer_depth = self.active_defers.borrow().len();
        let fallback_s = self.emit_abort_fallback(&prov_ty, &ab_var);

        let mut buf = String::from("{\n");
        let args_enum_name = if !clauses.is_empty() {
            let a_enum = next_tmp(tmp_counter, "AbortArgs");
            let h_struct = next_tmp(tmp_counter, "AbortH");
            let _ = writeln!(buf, "        enum {a_enum} {{");
            for op in &eff_decl.ops {
                let ptys: Vec<String> = op
                    .params
                    .iter()
                    .map(|p| self.lower_type(&p.ty).to_owned_rust(it))
                    .collect();
                let _ = writeln!(
                    buf,
                    "            {}({}),",
                    escape_ident(&op.name),
                    ptys.join(", ")
                );
            }
            buf.push_str("        }\n");
            let _ = writeln!(
                buf,
                "        struct {h_struct} {{ payload: Option<{a_enum}> }}"
            );
            let _ = writeln!(buf, "        impl QmeCap_{effect_name} for {h_struct} {{");
            for op in &eff_decl.ops {
                let op_ident = &op.name;
                let op_var = escape_ident(&op.name);
                let mut params = vec!["&mut self".to_string()];
                let mut arg_names = Vec::new();
                let mut code_expr = format!("0_{it}");
                let mut found_code = false;
                for p in &op.params {
                    let lty = self.lower_type(&p.ty);
                    let pident = escape_ident(&p.name);
                    if !found_code && lty.is_any_int() {
                        code_expr = if lty == LoweredTy::Int {
                            pident.clone()
                        } else {
                            format!("({pident} as {it})")
                        };
                        found_code = true;
                    }
                    params.push(format!("{pident}: {}", lty.to_owned_rust(it)));
                    arg_names.push(pident);
                }
                let rty = self.lower_type(&op.ret_ty).to_owned_rust(it);
                buf.push_str("            #[inline(always)]\n");
                let _ = writeln!(
                    buf,
                    "            fn op_{op_ident}({}) -> Result<{rty}, QmeAbort> {{",
                    params.join(", ")
                );
                let _ = writeln!(
                    buf,
                    "                self.payload = Some({a_enum}::{op_var}({}));",
                    arg_names.join(", ")
                );
                let _ = writeln!(
                    buf,
                    "                Err(QmeAbort {{ effect: {:?}, op: {:?}, code: {code_expr} }})",
                    eff_decl.name, op.name
                );
                buf.push_str("            }\n");
            }
            buf.push_str("        }\n");
            let _ = writeln!(
                buf,
                "        let mut {cap_ident} = {h_struct} {{ payload: None }};"
            );
            Some(a_enum)
        } else {
            let handler_ty = format!("QmeDefaultHandler_{effect_name}");
            let _ = writeln!(buf, "        let mut {cap_ident} = {handler_ty}::default();");
            None
        };

        let _ = writeln!(
            buf,
            "        let {res_var}: Result<{prov_rust_ty}, QmeAbort> = '{lbl}: {{"
        );
        self.abort_targets
            .borrow_mut()
            .push(AbortTarget::BlockLabel {
                label: lbl.clone(),
                effect_name: effect_name.to_string(),
                defer_depth,
            });
        let emit_res = self.emit_block_contents(
            body,
            &mut inner_env,
            live_after,
            true,
            true,
            3,
            tmp_counter,
            &mut buf,
        );
        self.abort_targets.borrow_mut().pop();
        emit_res?;
        if !block_produces_value(body) {
            if matches!(prov_ty, LoweredTy::Unit | LoweredTy::Unknown) {
                buf.push_str("            Ok(())\n");
            } else {
                buf.push_str("            unreachable!()\n");
            }
        }
        buf.push_str("        };\n");

        // Build custom abort handler expression if user clauses were provided.
        let handle_arm_expr = if let Some(a_enum) = args_enum_name {
            let saved_abort = *self.active_fn_can_abort.borrow();
            let saved_ms = self.active_multishot_effect.borrow().clone();
            let saved_ret = self.active_ret_ty.borrow().clone();
            let mut m = format!("match {cap_ident}.payload.take() {{\n");
            for clause in clauses {
                if let Some(op_decl) = eff_decl.ops.iter().find(|o| o.name == clause.name) {
                    let op_var = escape_ident(&clause.name);
                    let mut pat_names = Vec::new();
                    let mut clause_env = env.clone();
                    for (cp, ep) in clause.params.iter().zip(op_decl.params.iter()) {
                        let pident = escape_ident(&cp.name);
                        let pty = self.lower_type(&ep.ty);
                        pat_names.push(pident);
                        clause_env.insert(cp.name.clone(), VarInfo::owned(pty));
                    }
                    let mut c_body = String::new();
                    *self.active_fn_can_abort.borrow_mut() = false;
                    *self.active_multishot_effect.borrow_mut() = None;
                    *self.active_ret_ty.borrow_mut() = prov_ty.clone();
                    let cres = self.emit_block_contents(
                        &clause.body,
                        &mut clause_env,
                        live_after,
                        true,
                        false,
                        5,
                        tmp_counter,
                        &mut c_body,
                    );
                    *self.active_fn_can_abort.borrow_mut() = saved_abort;
                    *self.active_multishot_effect.borrow_mut() = saved_ms.clone();
                    *self.active_ret_ty.borrow_mut() = saved_ret.clone();
                    cres?;
                    let _ = writeln!(
                        m,
                        "                Some({a_enum}::{op_var}({})) => (|| -> {prov_rust_ty} {{\n{c_body}                }})(),",
                        pat_names.join(", ")
                    );
                }
            }
            let _ = writeln!(m, "                _ => {fallback_s},");
            m.push_str("            }");
            m
        } else {
            fallback_s
        };

        let _ = writeln!(buf, "        match {res_var} {{");
        buf.push_str("            Ok(__qme_v) => __qme_v,\n");
        if let Some(outer) = outer_target {
            let prop_s =
                self.emit_unwind_defers_and_propagate(&ab_var, Some(&outer), tmp_counter)?;
            let _ = writeln!(
                buf,
                "            Err({ab_var}) if {ab_var}.effect == {effect_name:?} => {handle_arm_expr},"
            );
            let _ = writeln!(buf, "            Err({ab_var}) => {prop_s},");
        } else {
            let _ = writeln!(buf, "            Err({ab_var}) => {handle_arm_expr},");
        }
        buf.push_str("        }\n    }");
        Ok(buf)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_multishot_provide(
        &self,
        cap_name: &str,
        effect_name: &str,
        eff_decl: &EffectDecl,
        clauses: &[HandlerOpClause],
        body: &Block,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let it = self.int_ty();
        let cap_ident = escape_ident(cap_name);
        let mut inner_env = env.clone();
        inner_env.insert(cap_name.to_string(), VarInfo::cap_local(effect_name.to_string()));
        let prov_ty = self.infer_block_ty(body, &inner_env);
        let prov_rust_ty = prov_ty.to_owned_rust(it);

        if clauses.is_empty() {
            // Backwards-compatible default handler for `provide ch : Cap<Choice> { ... }`.
            let handler_ty = format!("QmeDefaultHandler_{effect_name}");
            let saved_ms = self
                .active_multishot_effect
                .borrow_mut()
                .replace(effect_name.to_string());
            let saved_abort = *self.active_fn_can_abort.borrow();
            *self.active_fn_can_abort.borrow_mut() = false;
            let mut body_buf = String::new();
            let emit_res = self.emit_block_contents(
                body,
                &mut inner_env,
                live_after,
                true,
                true,
                3,
                tmp_counter,
                &mut body_buf,
            );
            *self.active_multishot_effect.borrow_mut() = saved_ms;
            *self.active_fn_can_abort.borrow_mut() = saved_abort;
            emit_res?;
            let has_tail_if = body.tail_expr.is_none()
                && matches!(
                    body.stmts.last(),
                    Some(Stmt::If {
                        then_block,
                        else_block: Some(eb),
                        ..
                    }) if then_block.tail_expr.is_some() && eb.tail_expr.is_some()
                );
            if body.tail_expr.is_none() && !has_tail_if {
                body_buf.push_str("            Ok(())\n");
            }
            return Ok(format!(
                "{{\n        let mut {cap_ident} = {handler_ty}::default();\n        (|| -> Result<{prov_rust_ty}, QmeSusp_{effect_name}> {{\n{body_buf}        }})().expect(\"default multishot handler never suspends\")\n    }}"
            ));
        }

        // Real user-defined Multishot handler via zero-unsafe prefix-replay delimited continuation!
        let st_struct = next_tmp(tmp_counter, "MsState");
        let run_fn = next_tmp(tmp_counter, "ms_run");

        // Collect outer free variables mutated by clauses (go into `__QmeState`)
        // and outer free variables read by `body` or `clauses` (passed to `run_fn`).
        let mut mut_vars = BTreeSet::new();
        let mut all_vars = BTreeSet::new();
        let mut body_reads = liveness_block(body, &LiveSet::new());
        kill_var(&mut body_reads, cap_name);
        for lp in &body_reads {
            match lp {
                LivePlace::Whole(v) | LivePlace::Field(v, _) => {
                    if env.contains_key(v) && v != cap_name {
                        all_vars.insert(v.clone());
                    }
                }
            }
        }
        for c in clauses {
            let mut reads = liveness_block(&c.body, &LiveSet::new());
            for p in &c.params {
                kill_var(&mut reads, &p.name);
            }
            for lp in &reads {
                match lp {
                    LivePlace::Whole(v) | LivePlace::Field(v, _) => {
                        if env.contains_key(v) && v != cap_name {
                            all_vars.insert(v.clone());
                        }
                    }
                }
            }
            for v in env.keys() {
                if v != cap_name
                    && !c.params.iter().any(|p| p.name == *v)
                    && block_mutates_var(&c.body, v)
                {
                    all_vars.insert(v.clone());
                    mut_vars.insert(v.clone());
                }
            }
        }

        let mut state_fields: Vec<(String, String, String, LoweredTy)> = Vec::new();
        let mut extra_params: Vec<(String, String, String, VarInfo)> = Vec::new();
        for v in &all_vars {
            let info = &env[v];
            if matches!(info.ty, LoweredTy::Cap(_)) {
                continue;
            }
            let ident = escape_ident(v);
            if mut_vars.contains(v) {
                let rust_ty = info.ty.to_owned_rust(it);
                let init_ref = match &info.capture {
                    CaptureKind::Local => format!("&mut {ident}"),
                    CaptureKind::SelfMutRef => format!("&mut *self.{ident}"),
                    CaptureKind::StateMutRef => format!("&mut *__qme_st.{ident}"),
                    _ => format!("&mut {ident}"),
                };
                state_fields.push((
                    v.clone(),
                    format!("{ident}: &'__qme_h mut {rust_ty}"),
                    format!("{ident}: {init_ref}"),
                    info.ty.clone(),
                ));
            } else if info.ty.is_copy() {
                let rust_ty = info.ty.to_owned_rust(it);
                let arg_expr = self.emit_var_read(v, env);
                extra_params.push((
                    v.clone(),
                    format!("{ident}: {rust_ty}"),
                    arg_expr,
                    VarInfo::owned(info.ty.clone()),
                ));
            } else {
                let rust_ty = info.ty.to_borrowed_rust(it);
                let arg_expr = self.emit_var_borrow(v, env);
                extra_params.push((
                    v.clone(),
                    format!("{ident}: {rust_ty}"),
                    arg_expr,
                    VarInfo::borrowed(info.ty.clone()),
                ));
            }
        }

        let has_state_lt = !state_fields.is_empty();
        let st_lt = if has_state_lt { "<'__qme_h>" } else { "" };
        let st_ty_use = if has_state_lt {
            format!("{st_struct}<'_>")
        } else {
            st_struct.clone()
        };

        let mut run_env: BTreeMap<String, VarInfo> = BTreeMap::new();
        for (v, _, _, vty) in &state_fields {
            run_env.insert(
                v.clone(),
                VarInfo::captured(vty.clone(), CaptureKind::StateMutRef),
            );
        }
        for (v, _, _, vinfo) in &extra_params {
            run_env.insert(v.clone(), vinfo.clone());
        }

        let extra_arg_names: Vec<String> = extra_params
            .iter()
            .map(|(v, _, _, _)| escape_ident(v))
            .collect();

        let mut fn_params = vec![
            format!("__qme_prefix: &mut Vec<QmeRes_{effect_name}>"),
            format!("__qme_st: &mut {st_ty_use}"),
        ];
        for (_, pdecl, _, _) in &extra_params {
            fn_params.push(pdecl.clone());
        }

        let saved_abort = *self.active_fn_can_abort.borrow();
        let saved_ms = self.active_multishot_effect.borrow().clone();
        let saved_ret = self.active_ret_ty.borrow().clone();
        let saved_resume = self.active_resume.borrow().clone();

        // Emit body inside the replay closure.
        let mut body_env = run_env.clone();
        body_env.insert(cap_name.to_string(), VarInfo::cap_local(effect_name.to_string()));
        *self.active_fn_can_abort.borrow_mut() = false;
        *self.active_multishot_effect.borrow_mut() = Some(effect_name.to_string());
        *self.active_ret_ty.borrow_mut() = prov_ty.clone();
        let mut body_buf = String::new();
        let body_res = self.emit_block_contents(
            body,
            &mut body_env,
            &LiveSet::new(),
            true,
            true,
            4,
            tmp_counter,
            &mut body_buf,
        );
        if !block_produces_value(body) {
            body_buf.push_str("                Ok(())\n");
        }

        // Emit match arms for each op clause.
        *self.active_multishot_effect.borrow_mut() = None;
        *self.active_ret_ty.borrow_mut() = prov_ty.clone();
        let mut arms_buf = String::new();
        let mut clause_err: Result<(), String> = Ok(());
        if body_res.is_ok() {
            for op in &eff_decl.ops {
                let op_var = escape_ident(&op.name);
                if let Some(clause) = clauses.iter().find(|c| c.name == op.name) {
                    let mut pat_names = Vec::new();
                    let mut clause_env = run_env.clone();
                    for (cp, ep) in clause.params.iter().zip(op.params.iter()) {
                        let pident = escape_ident(&cp.name);
                        let pty = self.lower_type(&ep.ty);
                        pat_names.push(pident);
                        clause_env.insert(cp.name.clone(), VarInfo::owned(pty));
                    }
                    *self.active_resume.borrow_mut() = Some(CodegenResume::Multishot {
                        effect_name: effect_name.to_string(),
                        op_name: op.name.clone(),
                        runner_fn: run_fn.clone(),
                        extra_arg_names: extra_arg_names.clone(),
                    });
                    let mut c_buf = String::new();
                    if let Err(e) = self.emit_block_contents(
                        &clause.body,
                        &mut clause_env,
                        &LiveSet::new(),
                        true,
                        false,
                        5,
                        tmp_counter,
                        &mut c_buf,
                    ) {
                        clause_err = Err(e);
                        break;
                    }
                    let _ = writeln!(
                        arms_buf,
                        "                QmeSusp_{effect_name}::{op_var}({}) => {{\n{c_buf}                }}",
                        pat_names.join(", ")
                    );
                } else {
                    let wilds = vec!["_"; op.params.len()].join(", ");
                    let def = self.emit_default_value_expr(&prov_ty);
                    let _ = writeln!(
                        arms_buf,
                        "                QmeSusp_{effect_name}::{op_var}({wilds}) => {def},"
                    );
                }
            }
        }

        *self.active_fn_can_abort.borrow_mut() = saved_abort;
        *self.active_multishot_effect.borrow_mut() = saved_ms;
        *self.active_ret_ty.borrow_mut() = saved_ret;
        *self.active_resume.borrow_mut() = saved_resume;
        body_res?;
        clause_err?;

        let mut buf = String::from("{\n");
        let _ = writeln!(buf, "        struct {st_struct}{st_lt} {{");
        for (_, fdecl, _, _) in &state_fields {
            let _ = writeln!(buf, "            {fdecl},");
        }
        buf.push_str("        }\n");
        let _ = writeln!(
            buf,
            "        fn {run_fn}({}) -> {prov_rust_ty} {{",
            fn_params.join(", ")
        );
        let _ = writeln!(
            buf,
            "            let __qme_body_res: Result<{prov_rust_ty}, QmeSusp_{effect_name}> = (|| -> Result<{prov_rust_ty}, QmeSusp_{effect_name}> {{"
        );
        let _ = writeln!(
            buf,
            "                let mut {cap_ident} = QmeReplayHandler_{effect_name} {{ prefix: __qme_prefix.as_slice(), step: 0 }};"
        );
        buf.push_str(&body_buf);
        buf.push_str("            })();\n");
        buf.push_str("            match __qme_body_res {\n");
        buf.push_str("                Ok(__qme_v) => __qme_v,\n");
        buf.push_str("                Err(__qme_susp) => match __qme_susp {\n");
        buf.push_str(&arms_buf);
        buf.push_str("                },\n");
        buf.push_str("            }\n");
        buf.push_str("        }\n");
        let _ = writeln!(
            buf,
            "        let mut __qme_prefix: Vec<QmeRes_{effect_name}> = Vec::new();"
        );
        let st_inits: Vec<&str> = state_fields.iter().map(|(_, _, i, _)| i.as_str()).collect();
        let _ = writeln!(
            buf,
            "        let mut __qme_state = {st_struct} {{ {} }};",
            st_inits.join(", ")
        );
        let mut call_args = vec![
            "&mut __qme_prefix".to_string(),
            "&mut __qme_state".to_string(),
        ];
        for (_, _, aexpr, _) in &extra_params {
            call_args.push(aexpr.clone());
        }
        let _ = writeln!(buf, "        {run_fn}({})", call_args.join(", "));
        buf.push_str("    }");
        Ok(buf)
    }

    fn emit_call(
        &self,
        callee: &str,
        args: &[Expr],
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let it = self.int_ty();
        // Handler `resume(val)` lowering
        if callee == "resume" {
            let active = self.active_resume.borrow().clone().ok_or_else(|| {
                "`resume(...)` used outside a `provide ... with { op ... }` clause".to_string()
            })?;
            let arg_s = if args.is_empty() {
                "()".to_string()
            } else {
                self.emit_expr_owned(&args[0], env, live_after, tmp_counter)?
            };
            return match active {
                CodegenResume::LinearOneShot => Ok(arg_s),
                CodegenResume::Multishot {
                    effect_name,
                    op_name,
                    runner_fn,
                    extra_arg_names,
                } => {
                    let op_var = escape_ident(&op_name);
                    let mut r_args = vec!["__qme_prefix".to_string(), "__qme_st".to_string()];
                    r_args.extend(extra_arg_names);
                    let r_tmp = next_tmp(tmp_counter, "msres");
                    Ok(format!(
                        "{{ __qme_prefix.push(QmeRes_{effect_name}::{op_var}({arg_s})); let {r_tmp} = {runner_fn}({}); __qme_prefix.pop(); {r_tmp} }}",
                        r_args.join(", ")
                    ))
                }
            };
        }
        // Zero-cost builtins
        if callee == "sqrt_f64" && args.len() == 1 {
            let arg_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            if self.no_std {
                return Ok(format!(
                    "{{ let __qx: f64 = ({arg_s}); if __qx == 0.0_f64 || (__qx.is_infinite() && __qx > 0.0_f64) {{ __qx }} else if __qx < 0.0_f64 || __qx.is_nan() {{ f64::NAN }} else {{ let __qb = __qx.to_bits(); let mut __qe = ((__qb >> 52) & 0x7ff_u64) as i32; let mut __qm = __qb & 0x000f_ffff_ffff_ffff_u64; if __qe == 0 {{ let __qlz = __qm.leading_zeros() as i32 - 11; __qm <<= __qlz as u32; __qe = 1 - __qlz; }} else {{ __qm |= 1_u64 << 52; }} __qe -= 1023; if (__qe & 1) != 0 {{ __qm <<= 1; __qe -= 1; }} let mut __qout_e = ((__qe >> 1) + 1023) as u64; let __qrad: u128 = (__qm as u128) << 54; let mut __qq: u128 = 0; let mut __qr: u128 = 0; let mut __qbit: u32 = 108; while __qbit > 0 {{ __qbit -= 2; __qr = (__qr << 2) | ((__qrad >> __qbit) & 3); let __qc = (__qq << 2) | 1; __qq <<= 1; if __qr >= __qc {{ __qr -= __qc; __qq |= 1; }} }} if (__qq & 1) != 0 && (__qr != 0 || (__qq & 2) != 0) {{ __qq += 1; }} let mut __qmant = (__qq >> 1) as u64; if __qmant >= (1_u64 << 53) {{ __qmant >>= 1; __qout_e += 1; }} f64::from_bits((__qout_e << 52) | (__qmant & 0x000f_ffff_ffff_ffff_u64)) }} }}"
                ));
            }
            return Ok(format!("({arg_s}).sqrt()"));
        }
        if callee == "abs_f64" && args.len() == 1 {
            let arg_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            if self.no_std {
                return Ok(format!(
                    "f64::from_bits(({arg_s}).to_bits() & 0x7fff_ffff_ffff_ffff_u64)"
                ));
            }
            return Ok(format!("({arg_s}).abs()"));
        }
        if callee == "int_to_float" && args.len() == 1 {
            let arg_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            return Ok(format!("(({arg_s}) as f64)"));
        }
        if callee == "float_to_int" && args.len() == 1 {
            let arg_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            return Ok(format!("(({arg_s}) as {it})"));
        }
        if callee == "Array::fill" && args.len() == 2 {
            let mut live_after_len = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_len);
            let len_s = self.emit_expr(&args[0], env, &live_after_len, tmp_counter)?;
            let init_s = self.emit_expr_owned(&args[1], env, live_after, tmp_counter)?;
            return Ok(format!("vec![{init_s}; ({len_s}) as usize]"));
        }
        if callee == "Array::clone" && args.len() == 1 {
            let inner = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            return Ok(format!("({inner}).to_vec()"));
        }
        if callee == "carry_split" && args.len() == 2 {
            let mut live_after_x = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_x);
            let x_s = self.emit_expr(&args[0], env, &live_after_x, tmp_counter)?;
            let w_s = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
            return Ok(format!("__qme_carry_split({x_s}, {w_s})"));
        }
        if callee == "carry_split_signed" && args.len() == 2 {
            let mut live_after_x = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_x);
            let x_s = self.emit_expr(&args[0], env, &live_after_x, tmp_counter)?;
            let w_s = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
            return Ok(format!("__qme_carry_split_signed({x_s}, {w_s})"));
        }
        if callee == "declassify_ct" && args.len() == 1 {
            return self.emit_expr_owned(&args[0], env, live_after, tmp_counter);
        }
        if matches!(callee, "print_str" | "print_int" | "print_float") && args.len() == 1 {
            if self.no_std {
                return Err(format!(
                    "host `! IO` builtin `{callee}` requires `std`; omit `--no-std` to compile with std"
                ));
            }
            let arg_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            return Ok(format!("println!(\"{{}}\", {arg_s})"));
        }
        if callee == "read_file" && args.len() == 1 {
            if self.no_std {
                return Err(
                    "host `! IO` builtin `read_file` requires `std::fs`; omit `--no-std` to compile with std".to_string(),
                );
            }
            let path_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            return Ok(format!(
                "std::fs::read_to_string(&*({path_s})).unwrap_or_default()"
            ));
        }
        if callee == "write_file" && args.len() == 2 {
            if self.no_std {
                return Err(
                    "host `! IO` builtin `write_file` requires `std::fs`; omit `--no-std` to compile with std".to_string(),
                );
            }
            let mut live_after_p = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_p);
            let path_s = self.emit_expr(&args[0], env, &live_after_p, tmp_counter)?;
            let content_s = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
            return Ok(format!(
                "std::fs::write(&*({path_s}), &*({content_s})).is_ok()"
            ));
        }
        if callee == "str_len" && args.len() == 1 {
            let s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            return Ok(format!("(({s}).len() as {it})"));
        }
        if callee == "str_byte_at" && args.len() == 2 {
            let mut live_after_s = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_s);
            let s = self.emit_expr(&args[0], env, &live_after_s, tmp_counter)?;
            let idx = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
            return Ok(format!(
                "{{ let __qme_sb = ({s}).as_bytes(); let __qme_si = ({idx}) as usize; if __qme_si < __qme_sb.len() {{ __qme_sb[__qme_si] as {it} }} else {{ -1_{it} }} }}"
            ));
        }
        if callee == "str_slice" && args.len() == 3 {
            let mut live_after_s = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_s);
            add_expr_reads(&args[2], &mut live_after_s);
            let mut live_after_lo = live_after.clone();
            add_expr_reads(&args[2], &mut live_after_lo);
            let s = self.emit_expr(&args[0], env, &live_after_s, tmp_counter)?;
            let lo = self.emit_expr(&args[1], env, &live_after_lo, tmp_counter)?;
            let hi = self.emit_expr(&args[2], env, live_after, tmp_counter)?;
            let ts = next_tmp(tmp_counter, "sl");
            let tlo = next_tmp(tmp_counter, "slo");
            let thi = next_tmp(tmp_counter, "shi");
            return Ok(format!(
                "{{ let {ts}: &str = &*({s}); let __qme_slen = {ts}.len(); let {tlo} = (({lo}).max(0_{it}) as usize).min(__qme_slen); let {thi} = (({hi}).max(0_{it}) as usize).min(__qme_slen).max({tlo}); String::from_utf8_lossy(&{ts}.as_bytes()[{tlo}..{thi}]).into_owned() }}"
            ));
        }
        if callee == "str_concat" && args.len() == 2 {
            let mut live_after_a = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_a);
            let a = self.emit_expr(&args[0], env, &live_after_a, tmp_counter)?;
            let b = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
            return Ok(format!("format!(\"{{}}{{}}\", {a}, {b})"));
        }
        if callee == "str_eq" && args.len() == 2 {
            // Zero-allocation fast path: `str_eq(str_slice(s, lo, hi), "lit")`
            if let (
                Expr::Call {
                    callee: sc,
                    args: sargs,
                    ..
                },
                Expr::Str(lit, _),
            ) = (&args[0], &args[1])
                && sc == "str_slice"
                && sargs.len() == 3
            {
                let mut live_s = live_after.clone();
                add_expr_reads(&sargs[1], &mut live_s);
                add_expr_reads(&sargs[2], &mut live_s);
                let mut live_lo = live_after.clone();
                add_expr_reads(&sargs[2], &mut live_lo);
                let s = self.emit_expr(&sargs[0], env, &live_s, tmp_counter)?;
                let lo = self.emit_expr(&sargs[1], env, &live_lo, tmp_counter)?;
                let hi = self.emit_expr(&sargs[2], env, live_after, tmp_counter)?;
                return Ok(format!(
                    "{{ let __sb = ({s}).as_bytes(); let __lo = ({lo}).max(0_{it}) as usize; let __hi = ({hi}).max(0_{it}) as usize; __lo <= __hi && __hi <= __sb.len() && &__sb[__lo..__hi] == {lit:?}.as_bytes() }}"
                ));
            }
            if let Expr::Str(lit, _) = &args[1] {
                let a = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
                return Ok(format!("(&*({a}) == {lit:?})"));
            }
            if let Expr::Str(lit, _) = &args[0] {
                let b = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
                return Ok(format!("({lit:?} == &*({b}))"));
            }
            let mut live_after_a = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_a);
            let a = self.emit_expr(&args[0], env, &live_after_a, tmp_counter)?;
            let b = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
            return Ok(format!("(&*({a}) == &*({b}))"));
        }
        if callee == "vec_new" && args.is_empty() {
            return Ok(format!("Vec::<{it}>::new()"));
        }
        if callee == "vec_push" && args.len() == 2 {
            let mut live_after_v = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_v);
            let v_s = self.emit_expr_owned(&args[0], env, &live_after_v, tmp_counter)?;
            let x_s = self.emit_expr_owned(&args[1], env, live_after, tmp_counter)?;
            let tv = next_tmp(tmp_counter, "vec");
            let tx = next_tmp(tmp_counter, "vval");
            return Ok(format!(
                "{{ let {tx} = {x_s}; let mut {tv} = {v_s}; {tv}.push({tx}); {tv} }}"
            ));
        }
        if callee == "vec_pop" && args.len() == 1 {
            let v_ty = self.infer_expr_ty(&args[0], env);
            let elem_ty = match v_ty {
                LoweredTy::Array(et) => *et,
                _ => LoweredTy::Int,
            };
            let def_s = self.emit_default_value_expr(&elem_ty);
            let v_s = self.emit_expr_owned(&args[0], env, live_after, tmp_counter)?;
            let tv = next_tmp(tmp_counter, "vec");
            let tp = next_tmp(tmp_counter, "vpop");
            return Ok(format!(
                "{{ let mut {tv} = {v_s}; let {tp} = {tv}.pop().unwrap_or_else(|| {def_s}); ({tv}, {tp}) }}"
            ));
        }
        if callee == "vec_len" && args.len() == 1 {
            let v_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
            return Ok(format!("(({v_s}).len() as {it})"));
        }
        if callee == "vec_get" && args.len() == 2 {
            let elem_ty = match self.infer_expr_ty(&args[0], env) {
                LoweredTy::Array(et) => *et,
                _ => LoweredTy::Int,
            };
            let mut live_after_v = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_v);
            let v_s = self.emit_expr(&args[0], env, &live_after_v, tmp_counter)?;
            let i_s = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
            if elem_ty.is_copy() {
                return Ok(format!("{v_s}[({i_s}) as usize]"));
            }
            return Ok(format!("({v_s}[({i_s}) as usize]).clone()"));
        }
        if callee == "vec_set" && args.len() == 3 {
            let mut live_after_i = live_after.clone();
            add_expr_reads(&args[2], &mut live_after_i);
            add_expr_reads(&args[0], &mut live_after_i);
            let mut live_after_x = live_after.clone();
            add_expr_reads(&args[0], &mut live_after_x);
            let i_s = self.emit_expr(&args[1], env, &live_after_i, tmp_counter)?;
            let x_s = self.emit_expr_owned(&args[2], env, &live_after_x, tmp_counter)?;
            let v_s = self.emit_expr_owned(&args[0], env, live_after, tmp_counter)?;
            let ti = next_tmp(tmp_counter, "vidx");
            let tx = next_tmp(tmp_counter, "vval");
            let tv = next_tmp(tmp_counter, "vec");
            return Ok(format!(
                "{{ let {ti} = ({i_s}) as usize; let {tx} = {x_s}; let mut {tv} = {v_s}; {tv}[{ti}] = {tx}; {tv} }}"
            ));
        }
        if callee == "force" && args.len() == 1 {
            let arg_ty = self.infer_expr_ty(&args[0], env);
            match arg_ty {
                LoweredTy::LazyOnce(_) => {
                    let arg_s = self.emit_expr_owned(&args[0], env, live_after, tmp_counter)?;
                    return Ok(format!("({arg_s})()"));
                }
                _ => {
                    let arg_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
                    return Ok(format!("({arg_s}).qme_force()"));
                }
            }
        }
        if callee == "range" && args.len() == 2 {
            let mut live_after_lo = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_lo);
            let lo_ty = self.infer_expr_ty(&args[0], env);
            let hi_ty = self.infer_expr_ty(&args[1], env);
            let lo_s = self.coerce_int_str(
                self.emit_expr(&args[0], env, &live_after_lo, tmp_counter)?,
                &lo_ty,
                &LoweredTy::Int,
            );
            let hi_s = self.coerce_int_str(
                self.emit_expr(&args[1], env, live_after, tmp_counter)?,
                &hi_ty,
                &LoweredTy::Int,
            );
            return Ok(format!("(({lo_s})..({hi_s}))"));
        }
        if callee == "filter" && args.len() == 2 {
            let mut live_after_s = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_s);
            let elem_ty = match self.infer_expr_ty(&args[0], env) {
                LoweredTy::Stream(et) => *et,
                _ => LoweredTy::Int,
            };
            let stream_s = self.emit_expr_owned(&args[0], env, &live_after_s, tmp_counter)?;
            let pred_s = match &args[1] {
                Expr::Closure { params, body, .. } if params.len() == 1 => {
                    let p = &params[0];
                    let pident = escape_ident(&p.name);
                    let mut inner_env = env.clone();
                    if elem_ty.is_copy() {
                        inner_env.insert(p.name.clone(), VarInfo::owned(elem_ty.clone()));
                        let body_s =
                            self.emit_expr_owned(body, &inner_env, &LiveSet::new(), tmp_counter)?;
                        format!("|&{pident}| {body_s}")
                    } else {
                        inner_env.insert(p.name.clone(), VarInfo::borrowed(elem_ty.clone()));
                        let body_s =
                            self.emit_expr_owned(body, &inner_env, &LiveSet::new(), tmp_counter)?;
                        format!("|{pident}| {body_s}")
                    }
                }
                Expr::Var(fn_name, _) if self.fn_sigs.contains_key(fn_name) => {
                    let fident = escape_ident(fn_name);
                    if elem_ty.is_copy() {
                        format!("|&__qme_x| {fident}(__qme_x)")
                    } else {
                        format!("|__qme_x| {fident}(__qme_x)")
                    }
                }
                other => {
                    let cs = self.emit_expr(other, env, live_after, tmp_counter)?;
                    if elem_ty.is_copy() {
                        format!("|&__qme_x| ({cs})(__qme_x)")
                    } else {
                        format!("|__qme_x| ({cs})(__qme_x)")
                    }
                }
            };
            return Ok(format!("({stream_s}).filter({pred_s})"));
        }
        if callee == "map" && args.len() == 2 {
            let mut live_after_s = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_s);
            let elem_ty = match self.infer_expr_ty(&args[0], env) {
                LoweredTy::Stream(et) => *et,
                _ => LoweredTy::Int,
            };
            let stream_s = self.emit_expr_owned(&args[0], env, &live_after_s, tmp_counter)?;
            let fn_s = match &args[1] {
                Expr::Closure { params, body, .. } if params.len() == 1 => {
                    let p = &params[0];
                    let pident = escape_ident(&p.name);
                    let mut inner_env = env.clone();
                    inner_env.insert(p.name.clone(), VarInfo::owned(elem_ty.clone()));
                    let body_s =
                        self.emit_expr_owned(body, &inner_env, &LiveSet::new(), tmp_counter)?;
                    format!("|{pident}| {body_s}")
                }
                Expr::Var(fn_name, _) if self.fn_sigs.contains_key(fn_name) => {
                    escape_ident(fn_name)
                }
                other => {
                    let cs = self.emit_expr(other, env, live_after, tmp_counter)?;
                    format!("|__qme_x| ({cs})(__qme_x)")
                }
            };
            return Ok(format!("({stream_s}).map({fn_s})"));
        }
        if callee == "take" && args.len() == 2 {
            let mut live_after_s = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_s);
            let stream_s = self.emit_expr_owned(&args[0], env, &live_after_s, tmp_counter)?;
            let count_s = if let Expr::Int(k, _) = &args[1]
                && *k >= 0
            {
                format!("{k}_usize")
            } else {
                let cnt_ty = self.infer_expr_ty(&args[1], env);
                let cs = self.emit_expr(&args[1], env, live_after, tmp_counter)?;
                if cnt_ty.is_unsigned_int() {
                    format!("(({cs}) as usize)")
                } else {
                    format!("(({cs}).max(0) as usize)")
                }
            };
            return Ok(format!("({stream_s}).take({count_s})"));
        }
        if callee == "fold" && args.len() == 3 {
            if let Some(fused) = self.try_emit_fused_range_pipeline(
                &args[0],
                Some((&args[1], &args[2])),
                env,
                live_after,
                tmp_counter,
            )? {
                return Ok(fused);
            }
            let mut live_after_s = live_after.clone();
            add_expr_reads(&args[1], &mut live_after_s);
            add_expr_reads(&args[2], &mut live_after_s);
            let mut live_after_init = live_after.clone();
            add_expr_reads(&args[2], &mut live_after_init);
            let elem_ty = match self.infer_expr_ty(&args[0], env) {
                LoweredTy::Stream(et) => *et,
                _ => LoweredTy::Int,
            };
            let acc_ty = self.infer_expr_ty(&args[1], env);
            let stream_s = self.emit_expr_owned(&args[0], env, &live_after_s, tmp_counter)?;
            let init_s = self.emit_expr_owned(&args[1], env, &live_after_init, tmp_counter)?;
            let step_s = match &args[2] {
                Expr::Closure { params, body, .. } if params.len() == 2 => {
                    let pa = &params[0];
                    let px = &params[1];
                    let mut inner_env = env.clone();
                    inner_env.insert(pa.name.clone(), VarInfo::owned(acc_ty.clone()));
                    inner_env.insert(px.name.clone(), VarInfo::owned(elem_ty.clone()));
                    let body_s =
                        self.emit_expr_owned(body, &inner_env, &LiveSet::new(), tmp_counter)?;
                    format!(
                        "|{}, {}| {body_s}",
                        escape_ident(&pa.name),
                        escape_ident(&px.name)
                    )
                }
                Expr::Var(fn_name, _) if self.fn_sigs.contains_key(fn_name) => {
                    escape_ident(fn_name)
                }
                other => {
                    let cs = self.emit_expr(other, env, live_after, tmp_counter)?;
                    format!("|__qme_a, __qme_x| ({cs})(__qme_a, __qme_x)")
                }
            };
            return Ok(format!("({stream_s}).fold({init_s}, {step_s})"));
        }
        if callee == "sum" && args.len() == 1 {
            if let Some(fused) = self.try_emit_fused_range_pipeline(
                &args[0],
                None,
                env,
                live_after,
                tmp_counter,
            )? {
                return Ok(fused);
            }
            let elem_ty = match self.infer_expr_ty(&args[0], env) {
                LoweredTy::Stream(et) => *et,
                _ => LoweredTy::Int,
            };
            let stream_s = self.emit_expr_owned(&args[0], env, live_after, tmp_counter)?;
            let sum_ty = match elem_ty {
                LoweredTy::Float => "f64",
                _ => it,
            };
            return Ok(format!("({stream_s}).sum::<{sum_ty}>()"));
        }

        // Local closure variable call `f(args...)`
        if let Some(VarInfo {
            ty: LoweredTy::Closure(param_tys, _),
            ..
        }) = env.get(callee)
        {
            let mut emitted_args = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                let mut live_i = live_after.clone();
                for rem in &args[i + 1..] {
                    add_expr_reads(rem, &mut live_i);
                }
                let pty = param_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                let arg_ty = self.infer_expr_ty(arg, env);
                let s = self.emit_expr_owned(arg, env, &live_i, tmp_counter)?;
                emitted_args.push(self.coerce_int_str(s, &arg_ty, &pty));
            }
            return Ok(format!(
                "({})({})",
                escape_ident(callee),
                emitted_args.join(", ")
            ));
        }

        // User-defined or extern function call with borrow/move/clone/capability dispatch.
        if let Some(sig) = self.fn_sigs.get(callee) {
            let mut emitted_args = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                let mut live_i = live_after.clone();
                for rem in &args[i + 1..] {
                    add_expr_reads(rem, &mut live_i);
                }
                let (pty, pass) = sig
                    .params
                    .get(i)
                    .map_or((&LoweredTy::Unknown, &ParamPassMode::Copy), |(_, t, m)| {
                        (t, m)
                    });
                let arg_ty = self.infer_expr_ty(arg, env);
                let arg_s = match pass {
                    ParamPassMode::Copy => {
                        let s = self.emit_expr(arg, env, &live_i, tmp_counter)?;
                        self.coerce_int_str(s, &arg_ty, pty)
                    }
                    ParamPassMode::Borrowed => {
                        self.emit_borrow_expr(arg, env, &live_i, tmp_counter)?
                    }
                    ParamPassMode::Owned { .. } => {
                        let s = self.emit_expr_owned(arg, env, &live_i, tmp_counter)?;
                        self.coerce_int_str(s, &arg_ty, pty)
                    }
                    ParamPassMode::Cap(_) => {
                        if let Expr::Var(vname, _) = arg {
                            let ident = escape_ident(vname);
                            if env.get(vname).is_some_and(|info| info.is_cap_ref) {
                                format!("&mut *{ident}")
                            } else {
                                format!("&mut {ident}")
                            }
                        } else {
                            let s = self.emit_expr(arg, env, &live_i, tmp_counter)?;
                            format!("&mut ({s})")
                        }
                    }
                };
                emitted_args.push(arg_s);
            }
            let reuse_slab = if *self.closure_nest_depth.borrow() == 0
                && !args.iter().any(|a| expr_calls_fn(a, callee))
            {
                self.active_reuse_slabs.borrow().get(callee).cloned()
            } else {
                None
            };
            let call_s = if let Some(slab_var) = reuse_slab {
                emitted_args.push(format!("&mut {slab_var}"));
                format!(
                    "__qme_reuse_{}({})",
                    escape_ident(callee),
                    emitted_args.join(", ")
                )
            } else {
                format!("{}({})", escape_ident(callee), emitted_args.join(", "))
            };
            if sig.can_abort {
                return self.wrap_abort_expr(&call_s, None, tmp_counter);
            }
            if let Some(ref ms_eff) = sig.multishot_effect {
                if self.active_multishot_effect.borrow().as_deref() == Some(ms_eff.as_str()) {
                    return Ok(format!("({call_s})?"));
                }
                return Ok(format!("({call_s}).expect(\"unhandled multishot effect\")"));
            }
            return Ok(call_s);
        }

        // Enum variant constructor `EnumName::Variant(args...)` with automatic `Box::new` on recursive fields.
        if let Some((enum_name, variant)) = callee.rsplit_once("::") {
            let boxed = self
                .boxed_enum_fields
                .get(&(enum_name.to_string(), variant.to_string()));
            let mut emitted_args = Vec::with_capacity(args.len());
            for (i, arg) in args.iter().enumerate() {
                let mut live_i = live_after.clone();
                for rem in &args[i + 1..] {
                    add_expr_reads(rem, &mut live_i);
                }
                let arg_s = self.emit_expr_owned(arg, env, &live_i, tmp_counter)?;
                if boxed.and_then(|b| b.get(i).copied()).unwrap_or(false) {
                    emitted_args.push(format!("Box::new({arg_s})"));
                } else {
                    emitted_args.push(arg_s);
                }
            }
            return Ok(format!(
                "{}({})",
                escape_path(callee),
                emitted_args.join(", ")
            ));
        }

        Err(format!(
            "unknown callee `{callee}` during native Rust codegen"
        ))
    }

    /// Deforests a complete `range(lo, hi) |> (filter | map | take)* |> (fold | sum)` pipeline
    /// directly into a single zero-allocation Rust `for` loop so LLVM auto-vectorizes it
    /// identically to hand-written Rust (`~1.00x`).
    fn try_emit_fused_range_pipeline(
        &self,
        stream_expr: &Expr,
        fold_args: Option<(&Expr, &Expr)>,
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<Option<String>, String> {
        enum Stage<'a> {
            Filter(&'a Expr),
            Map(&'a Expr),
            Take(&'a Expr),
        }

        let mut stages = Vec::new();
        let mut cur = stream_expr;
        let (lo_expr, hi_expr) = loop {
            match cur {
                Expr::Call { callee, args, .. } if callee == "range" && args.len() == 2 => {
                    stages.reverse();
                    break (&args[0], &args[1]);
                }
                Expr::Call { callee, args, .. } if callee == "filter" && args.len() == 2 => {
                    stages.push(Stage::Filter(&args[1]));
                    cur = &args[0];
                }
                Expr::Call { callee, args, .. } if callee == "map" && args.len() == 2 => {
                    stages.push(Stage::Map(&args[1]));
                    cur = &args[0];
                }
                Expr::Call { callee, args, .. } if callee == "take" && args.len() == 2 => {
                    stages.push(Stage::Take(&args[1]));
                    cur = &args[0];
                }
                _ => return Ok(None),
            }
        };

        let it = self.int_ty();
        let mut init_live = live_after.clone();
        add_expr_reads(stream_expr, &mut init_live);
        if let Some((init_e, step_e)) = fold_args {
            add_expr_reads(init_e, &mut init_live);
            add_expr_reads(step_e, &mut init_live);
        }

        let lo_ty = self.infer_expr_ty(lo_expr, env);
        let hi_ty = self.infer_expr_ty(hi_expr, env);
        let lo_s = self.coerce_int_str(
            self.emit_expr(lo_expr, env, &init_live, tmp_counter)?,
            &lo_ty,
            &LoweredTy::Int,
        );
        let hi_s = self.coerce_int_str(
            self.emit_expr(hi_expr, env, &init_live, tmp_counter)?,
            &hi_ty,
            &LoweredTy::Int,
        );

        let acc_var = next_tmp(tmp_counter, "acc");
        let mut elem_ty = LoweredTy::Int;
        let mut pre_stmts = Vec::new();
        let mut pre_guards = Vec::new();
        let mut body_stmts = Vec::new();
        let mut post_step_stmts = Vec::new();
        let mut open_if_braces = 0usize;

        let mut cur_var = next_tmp(tmp_counter, "x");
        let loop_var = cur_var.clone();

        for (stage_idx, stage) in stages.iter().enumerate() {
            match stage {
                Stage::Filter(pred_expr) => {
                    let cond_s = match pred_expr {
                        Expr::Closure { params, body, .. } if params.len() == 1 => {
                            let mut inner_env = env.clone();
                            inner_env.insert(
                                params[0].name.clone(),
                                VarInfo::owned(elem_ty.clone()),
                            );
                            let p_ident = escape_ident(&params[0].name);
                            let pred_body = self.emit_expr(
                                body,
                                &inner_env,
                                &LiveSet::new(),
                                tmp_counter,
                            )?;
                            if p_ident == cur_var {
                                pred_body
                            } else {
                                format!("{{ let {p_ident} = {cur_var}; {pred_body} }}")
                            }
                        }
                        Expr::Var(fn_name, _) if self.fn_sigs.contains_key(fn_name) => {
                            let fident = escape_ident(fn_name);
                            if elem_ty.is_copy() {
                                format!("{fident}({cur_var})")
                            } else {
                                format!("{fident}(&{cur_var})")
                            }
                        }
                        other => {
                            let cs = self.emit_expr(other, env, &init_live, tmp_counter)?;
                            format!("({cs})({cur_var})")
                        }
                    };
                    body_stmts.push(format!("if {cond_s} {{"));
                    open_if_braces += 1;
                }
                Stage::Map(fn_expr) => {
                    let next_var = next_tmp(tmp_counter, "m");
                    let (mapped_s, next_ty) = match fn_expr {
                        Expr::Closure { params, body, .. } if params.len() == 1 => {
                            let mut inner_env = env.clone();
                            inner_env.insert(
                                params[0].name.clone(),
                                VarInfo::owned(elem_ty.clone()),
                            );
                            let nty = self.infer_expr_ty(body, &inner_env);
                            let p_ident = escape_ident(&params[0].name);
                            let map_body = self.emit_expr_owned(
                                body,
                                &inner_env,
                                &LiveSet::new(),
                                tmp_counter,
                            )?;
                            let expr_s = if p_ident == cur_var {
                                map_body
                            } else {
                                format!("{{ let {p_ident} = {cur_var}; {map_body} }}")
                            };
                            (expr_s, nty)
                        }
                        Expr::Var(fn_name, _) if self.fn_sigs.contains_key(fn_name) => {
                            let fident = escape_ident(fn_name);
                            let nty = self.fn_sigs[fn_name].ret_ty.clone();
                            (format!("{fident}({cur_var})"), nty)
                        }
                        other => {
                            let cs = self.emit_expr(other, env, &init_live, tmp_counter)?;
                            let nty = match self.infer_expr_ty(other, env) {
                                LoweredTy::Closure(_, ret) => *ret,
                                _ => LoweredTy::Int,
                            };
                            (format!("({cs})({cur_var})"), nty)
                        }
                    };
                    body_stmts.push(format!("let {next_var} = {mapped_s};"));
                    cur_var = next_var;
                    elem_ty = next_ty;
                }
                Stage::Take(cnt_expr) => {
                    let rem_var = next_tmp(tmp_counter, "rem");
                    let cnt_s = if let Expr::Int(k, _) = cnt_expr
                        && *k >= 0
                    {
                        format!("{k}_usize")
                    } else {
                        let cnt_ty = self.infer_expr_ty(cnt_expr, env);
                        let cs = self.emit_expr(cnt_expr, env, &init_live, tmp_counter)?;
                        if cnt_ty.is_unsigned_int() {
                            format!("(({cs}) as usize)")
                        } else {
                            format!("(({cs}).max(0) as usize)")
                        }
                    };
                    pre_stmts.push(format!("let mut {rem_var}: usize = {cnt_s};"));
                    pre_guards.push(format!("{rem_var} > 0"));
                    if stage_idx + 1 == stages.len() {
                        post_step_stmts.push(format!("{rem_var} -= 1; if {rem_var} == 0 {{ break; }}"));
                    } else {
                        body_stmts.push(format!("if {rem_var} == 0 {{ break; }} {rem_var} -= 1;"));
                    }
                }
            }
        }

        let (init_decl, step_stmt) = if let Some((init_expr, step_expr)) = fold_args {
            let acc_ty = self.infer_expr_ty(init_expr, env);
            let init_s = self.emit_expr_owned(init_expr, env, &init_live, tmp_counter)?;
            let step_s = match step_expr {
                Expr::Closure { params, body, .. } if params.len() == 2 => {
                    let mut inner_env = env.clone();
                    inner_env.insert(params[0].name.clone(), VarInfo::owned(acc_ty.clone()));
                    inner_env.insert(params[1].name.clone(), VarInfo::owned(elem_ty.clone()));
                    let pa = escape_ident(&params[0].name);
                    let px = escape_ident(&params[1].name);
                    let step_body = self.emit_expr_owned(
                        body,
                        &inner_env,
                        &LiveSet::new(),
                        tmp_counter,
                    )?;
                    format!(
                        "{acc_var} = {{ let {pa} = {acc_var}; let {px} = {cur_var}; {step_body} }};"
                    )
                }
                Expr::Var(fn_name, _) if self.fn_sigs.contains_key(fn_name) => {
                    format!("{acc_var} = {}({acc_var}, {cur_var});", escape_ident(fn_name))
                }
                other => {
                    let cs = self.emit_expr(other, env, &init_live, tmp_counter)?;
                    format!("{acc_var} = ({cs})({acc_var}, {cur_var});")
                }
            };
            (format!("let mut {acc_var} = {init_s};"), step_s)
        } else {
            let zero = match elem_ty {
                LoweredTy::Float => "0.0_f64".to_string(),
                _ => format!("0_{it}"),
            };
            (
                format!("let mut {acc_var} = {zero};"),
                format!("{acc_var} += {cur_var};"),
            )
        };

        let mut out = String::from("{ ");
        out.push_str(&init_decl);
        for ps in &pre_stmts {
            out.push(' ');
            out.push_str(ps);
        }
        if !pre_guards.is_empty() {
            let _ = write!(out, " if {} {{", pre_guards.join(" && "));
        }
        let _ = write!(out, " for {loop_var} in ({lo_s})..({hi_s}) {{ ");
        for bs in &body_stmts {
            out.push_str(bs);
            out.push(' ');
        }
        out.push_str(&step_stmt);
        for ps in &post_step_stmts {
            out.push(' ');
            out.push_str(ps);
        }
        for _ in 0..open_if_braces {
            out.push_str(" }");
        }
        out.push_str(" }");
        if !pre_guards.is_empty() {
            out.push_str(" }");
        }
        out.push(' ');
        out.push_str(&acc_var);
        out.push_str(" }");
        Ok(Some(out))
    }

    fn emit_method_call(
        &self,
        receiver: &Expr,
        method: &str,
        args: &[Expr],
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let it = self.int_ty();
        match method {
            "len" if args.is_empty() => {
                let recv_s = self.emit_expr(receiver, env, live_after, tmp_counter)?;
                Ok(format!("(({recv_s}).len() as {it})"))
            }
            "get" if args.len() == 1 => {
                let mut live_after_recv = live_after.clone();
                add_expr_reads(&args[0], &mut live_after_recv);
                let recv_s = self.emit_expr(receiver, env, &live_after_recv, tmp_counter)?;
                let idx_s = self.emit_expr(&args[0], env, live_after, tmp_counter)?;
                Ok(format!("{recv_s}[({idx_s}) as usize]"))
            }
            "borrow" => self.emit_borrow_expr(receiver, env, live_after, tmp_counter),
            "set_inplace" if args.len() == 2 => {
                // Evaluate index & value before moving receiver so `a.set_inplace(a[0], a[1])` is safe.
                let mut live_after_idx = live_after.clone();
                add_expr_reads(&args[1], &mut live_after_idx);
                add_expr_reads(receiver, &mut live_after_idx);

                let mut live_after_val = live_after.clone();
                add_expr_reads(receiver, &mut live_after_val);

                let idx_s = self.emit_expr(&args[0], env, &live_after_idx, tmp_counter)?;
                let val_s = self.emit_expr_owned(&args[1], env, &live_after_val, tmp_counter)?;
                let recv_s = self.emit_expr_owned(receiver, env, live_after, tmp_counter)?;

                let t = next_tmp(tmp_counter, "arr");
                let ti = next_tmp(tmp_counter, "idx");
                let tv = next_tmp(tmp_counter, "val");
                Ok(format!(
                    "{{ let {ti} = ({idx_s}) as usize; let {tv} = {val_s}; let mut {t} = {recv_s}; {t}[{ti}] = {tv}; {t} }}"
                ))
            }
            other => Err(format!(
                "unsupported method `.{other}` during native Rust codegen"
            )),
        }
    }

    fn emit_match(
        &self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        env: &BTreeMap<String, VarInfo>,
        live_after: &LiveSet,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let scrut_ty = self.infer_expr_ty(scrutinee, env);
        let needs_two_phase = arms
            .iter()
            .any(|arm| self.pattern_needs_two_phase(&arm.pattern, arm.guard.is_some()));

        let scrut_is_borrowed_var = match scrutinee {
            Expr::Var(v, _) => env.get(v).is_some_and(|i| i.is_borrowed),
            _ => false,
        };

        let mut live_after_scrut = live_after.clone();
        for arm in arms {
            let mut bound = BTreeSet::new();
            collect_pattern_vars(&arm.pattern, &mut bound);
            let mut arm_reads = LiveSet::new();
            if let Some(g) = &arm.guard {
                add_expr_reads(g, &mut arm_reads);
            }
            add_expr_reads(&arm.body, &mut arm_reads);
            for b in &bound {
                kill_var(&mut arm_reads, b);
            }
            live_after_scrut.extend(arm_reads);
        }

        if !needs_two_phase {
            // Fast direct Rust `match` (used by `rb_insert_inner`, `rb_insert`, `rb_contains`, `rb_size`, etc.).
            let scrut_s = if scrut_is_borrowed_var {
                self.emit_expr(scrutinee, env, &live_after_scrut, tmp_counter)?
            } else {
                self.emit_expr_owned(scrutinee, env, &live_after_scrut, tmp_counter)?
            };
            let mut out = format!("match {scrut_s} {{\n");
            for arm in arms {
                let mut post_bindings = Vec::new();
                let mut arm_env = env.clone();
                let pat_s = self.emit_direct_pattern(
                    &arm.pattern,
                    &scrut_ty,
                    scrut_is_borrowed_var,
                    &mut post_bindings,
                    &mut arm_env,
                    tmp_counter,
                );
                let guard_s = if let Some(g) = &arm.guard {
                    let gs = self.emit_expr(g, &arm_env, live_after, tmp_counter)?;
                    format!(" if {gs}")
                } else {
                    String::new()
                };
                let body_s = self.emit_expr_owned(&arm.body, &arm_env, live_after, tmp_counter)?;
                if post_bindings.is_empty() {
                    let _ = writeln!(out, "        {pat_s}{guard_s} => {body_s},");
                } else {
                    let _ = writeln!(
                        out,
                        "        {pat_s}{guard_s} => {{ {} {body_s} }},",
                        post_bindings.join(" ")
                    );
                }
            }
            out.push_str("    }");
            return Ok(out);
        }

        // General zero-clone two-phase lowering for nested patterns inside `Box<Enum>` (e.g., Okasaki `balance`):
        // Phase 1 checks arm patterns by immutable reference (`&__qme_scrut`) without moving or cloning.
        // Phase 2 destructures the winning arm by move (or borrow if scrutinee is borrowed).
        let scrut_tmp = next_tmp(tmp_counter, "scrut");
        let arm_tmp = next_tmp(tmp_counter, "arm");
        let scrut_s = if scrut_is_borrowed_var {
            self.emit_expr(scrutinee, env, &live_after_scrut, tmp_counter)?
        } else {
            self.emit_expr_owned(scrutinee, env, &live_after_scrut, tmp_counter)?
        };
        let scrut_ref = if scrut_is_borrowed_var {
            scrut_tmp.clone()
        } else {
            format!("&{scrut_tmp}")
        };

        let mut out = String::from("{\n");
        let _ = writeln!(out, "        let {scrut_tmp} = {scrut_s};");
        let _ = write!(out, "        let {arm_tmp}: usize = ");
        for (idx, arm) in arms.iter().enumerate() {
            let mut guard_env = env.clone();
            let check_s = self.emit_ref_pattern_check(
                &scrut_ref,
                &arm.pattern,
                &scrut_ty,
                arm.guard.as_ref(),
                &mut guard_env,
                tmp_counter,
            )?;
            if idx > 0 {
                out.push_str(" else ");
            }
            let _ = write!(out, "if {check_s} {{ {idx} }}");
        }
        out.push_str(" else { unreachable!(\"non-exhaustive match\") };\n");

        let _ = writeln!(out, "        match {arm_tmp} {{");
        for (idx, arm) in arms.iter().enumerate() {
            let mut destruct_stmts = Vec::new();
            let mut arm_env = env.clone();
            self.emit_phase2_destructure(
                &scrut_tmp,
                &arm.pattern,
                &scrut_ty,
                scrut_is_borrowed_var,
                &mut destruct_stmts,
                &mut arm_env,
                tmp_counter,
            );
            let body_s = self.emit_expr_owned(&arm.body, &arm_env, live_after, tmp_counter)?;
            let _ = writeln!(
                out,
                "            {idx} => {{ {} {body_s} }}",
                destruct_stmts.join(" ")
            );
        }
        out.push_str("            _ => unreachable!(\"non-exhaustive match\"),\n");
        out.push_str("        }\n    }");
        Ok(out)
    }

    fn pattern_needs_two_phase(&self, pat: &Pattern, has_guard: bool) -> bool {
        match pat {
            Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(_, _) | Pattern::Bool(_, _) | Pattern::Var(_, _) => {
                false
            }
            Pattern::Tuple(pats, _) => pats
                .iter()
                .any(|p| self.pattern_needs_two_phase(p, has_guard)),
            Pattern::Struct { fields, .. } => fields
                .iter()
                .any(|(_, p)| self.pattern_needs_two_phase(p, has_guard)),
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let resolved = self.resolve_enum_name(enum_name.as_deref(), variant);
                let boxed = resolved
                    .and_then(|en| self.boxed_enum_fields.get(&(en, variant.clone())));
                for (i, sub) in fields.iter().enumerate() {
                    let is_boxed = boxed.and_then(|b| b.get(i).copied()).unwrap_or(false);
                    if is_boxed {
                        // A non-trivial subpattern inside `Box<T>` (or a boxed var referenced in a guard)
                        // requires two-phase lowering on stable Rust.
                        match sub {
                            Pattern::Wildcard(_) => {}
                            Pattern::Var(_, _) if !has_guard => {}
                            _ => return true,
                        }
                    } else if self.pattern_needs_two_phase(sub, has_guard) {
                        return true;
                    }
                }
                false
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_direct_pattern(
        &self,
        pat: &Pattern,
        pat_ty: &LoweredTy,
        is_borrowed: bool,
        post_bindings: &mut Vec<String>,
        arm_env: &mut BTreeMap<String, VarInfo>,
        tmp_counter: &mut usize,
    ) -> String {
        let it = self.int_ty();
        match pat {
            Pattern::Wildcard(_) => "_".to_string(),
            Pattern::Unit(_) => "()".to_string(),
            Pattern::Int(n, _) => format!("{n}_{it}"),
            Pattern::Bool(b, _) => if *b { "true" } else { "false" }.to_string(),
            Pattern::Var(name, _) => {
                if name == "_" {
                    return "_".to_string();
                }
                let ident = escape_ident(name);
                if is_borrowed && pat_ty.is_copy() {
                    let tmp = next_tmp(tmp_counter, "refv");
                    post_bindings.push(format!("let {ident} = *{tmp};"));
                    arm_env.insert(name.clone(), VarInfo::owned(pat_ty.clone()));
                    tmp
                } else {
                    arm_env.insert(
                        name.clone(),
                        if is_borrowed && !pat_ty.is_copy() {
                            VarInfo::borrowed(pat_ty.clone())
                        } else {
                            VarInfo::owned(pat_ty.clone())
                        },
                    );
                    ident
                }
            }
            Pattern::Tuple(pats, _) => {
                let elem_tys = match pat_ty {
                    LoweredTy::Tuple(ts) => ts.clone(),
                    _ => vec![LoweredTy::Unknown; pats.len()],
                };
                let parts: Vec<String> = pats
                    .iter()
                    .enumerate()
                    .map(|(i, p)| {
                        let ety = elem_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                        self.emit_direct_pattern(
                            p,
                            &ety,
                            is_borrowed,
                            post_bindings,
                            arm_env,
                            tmp_counter,
                        )
                    })
                    .collect();
                if parts.len() == 1 {
                    format!("({},)", parts[0])
                } else {
                    format!("({})", parts.join(", "))
                }
            }
            Pattern::Struct {
                name, fields, rest, ..
            } => {
                let mut parts = Vec::new();
                for (fname, fpat) in fields {
                    let fty = self.lookup_struct_field_ty(name, lowered_type_args(pat_ty), fname);
                    let ps = self.emit_direct_pattern(
                        fpat,
                        &fty,
                        is_borrowed,
                        post_bindings,
                        arm_env,
                        tmp_counter,
                    );
                    parts.push(format!("{}: {ps}", escape_ident(fname)));
                }
                if *rest {
                    parts.push("..".to_string());
                }
                format!("{} {{ {} }}", escape_ident(name), parts.join(", "))
            }
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let resolved = self
                    .resolve_enum_name(enum_name.as_deref(), variant)
                    .unwrap_or_default();
                let path = if resolved.is_empty() {
                    escape_ident(variant)
                } else {
                    format!("{}::{}", escape_ident(&resolved), escape_ident(variant))
                };
                if fields.is_empty() {
                    return path;
                }
                let boxed = self
                    .boxed_enum_fields
                    .get(&(resolved.clone(), variant.clone()));
                let field_tys = self.lookup_enum_variant_field_tys(&resolved, lowered_type_args(pat_ty), variant);
                let mut parts = Vec::with_capacity(fields.len());
                for (i, sub) in fields.iter().enumerate() {
                    let is_boxed = boxed.and_then(|b| b.get(i).copied()).unwrap_or(false);
                    let fty = field_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                    if is_boxed {
                        match sub {
                            Pattern::Wildcard(_) => parts.push("_".to_string()),
                            Pattern::Var(v, _) if v != "_" => {
                                let tmp = next_tmp(tmp_counter, "box");
                                let ident = escape_ident(v);
                                if is_borrowed {
                                    post_bindings.push(format!("let {ident} = {tmp}.as_ref();"));
                                    arm_env.insert(v.clone(), VarInfo::borrowed(fty));
                                } else {
                                    post_bindings.push(format!("let {ident} = *{tmp};"));
                                    arm_env.insert(v.clone(), VarInfo::owned(fty));
                                }
                                parts.push(tmp);
                            }
                            _ => parts.push("_".to_string()),
                        }
                    } else {
                        parts.push(self.emit_direct_pattern(
                            sub,
                            &fty,
                            is_borrowed,
                            post_bindings,
                            arm_env,
                            tmp_counter,
                        ));
                    }
                }
                format!("{path}({})", parts.join(", "))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_ref_pattern_check(
        &self,
        scrut_ref: &str,
        pat: &Pattern,
        pat_ty: &LoweredTy,
        guard: Option<&Expr>,
        guard_env: &mut BTreeMap<String, VarInfo>,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let mut guard_bindings = Vec::new();
        let cond = self.emit_ref_pattern_check_inner(
            scrut_ref,
            pat,
            pat_ty,
            guard.is_some(),
            &mut guard_bindings,
            guard_env,
            tmp_counter,
        );
        if let Some(g) = guard {
            let gs = self.emit_expr(g, guard_env, &LiveSet::new(), tmp_counter)?;
            // Wrap guard evaluation inside the pattern match leaf via nested continuation.
            let _ = guard_bindings;
            self.emit_ref_pattern_check_with_cont(
                scrut_ref,
                pat,
                pat_ty,
                &gs,
                guard_env,
                tmp_counter,
            )
        } else {
            Ok(cond)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_ref_pattern_check_inner(
        &self,
        scrut_ref: &str,
        pat: &Pattern,
        pat_ty: &LoweredTy,
        _bind_vars: bool,
        _guard_bindings: &mut Vec<String>,
        _guard_env: &mut BTreeMap<String, VarInfo>,
        tmp_counter: &mut usize,
    ) -> String {
        let it = self.int_ty();
        match pat {
            Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Var(_, _) => "true".to_string(),
            Pattern::Int(n, _) => format!("(*({scrut_ref}) == {n}_{it})"),
            Pattern::Bool(b, _) => {
                let lit = if *b { "true" } else { "false" };
                format!("(*({scrut_ref}) == {lit})")
            }
            Pattern::Tuple(pats, _) => {
                let elem_tys = match pat_ty {
                    LoweredTy::Tuple(ts) => ts.clone(),
                    _ => vec![LoweredTy::Unknown; pats.len()],
                };
                let mut vars = Vec::with_capacity(pats.len());
                let mut checks = Vec::new();
                for (i, p) in pats.iter().enumerate() {
                    if matches!(p, Pattern::Wildcard(_) | Pattern::Var(_, _) | Pattern::Unit(_)) {
                        vars.push("_".to_string());
                    } else {
                        let tv = next_tmp(tmp_counter, "tp");
                        let ety = elem_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                        let sub_check = self.emit_ref_pattern_check_inner(
                            &tv,
                            p,
                            &ety,
                            false,
                            _guard_bindings,
                            _guard_env,
                            tmp_counter,
                        );
                        vars.push(tv);
                        if sub_check != "true" {
                            checks.push(sub_check);
                        }
                    }
                }
                if checks.is_empty() {
                    "true".to_string()
                } else {
                    let pat_tuple = if vars.len() == 1 {
                        format!("({},)", vars[0])
                    } else {
                        format!("({})", vars.join(", "))
                    };
                    format!("{{ let {pat_tuple} = {scrut_ref}; {} }}", checks.join(" && "))
                }
            }
            Pattern::Struct { name, fields, .. } => {
                let mut binds = Vec::new();
                let mut checks = Vec::new();
                for (fname, fpat) in fields {
                    if !matches!(
                        fpat,
                        Pattern::Wildcard(_) | Pattern::Var(_, _) | Pattern::Unit(_)
                    ) {
                        let tv = next_tmp(tmp_counter, "sf");
                        let fty = self.lookup_struct_field_ty(name, lowered_type_args(pat_ty), fname);
                        let sub = self.emit_ref_pattern_check_inner(
                            &tv,
                            fpat,
                            &fty,
                            false,
                            _guard_bindings,
                            _guard_env,
                            tmp_counter,
                        );
                        binds.push(format!("{}: {tv}", escape_ident(fname)));
                        if sub != "true" {
                            checks.push(sub);
                        }
                    }
                }
                if checks.is_empty() {
                    "true".to_string()
                } else {
                    binds.push("..".to_string());
                    format!(
                        "{{ let {} {{ {} }} = {scrut_ref}; {} }}",
                        escape_ident(name),
                        binds.join(", "),
                        checks.join(" && ")
                    )
                }
            }
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let resolved = self
                    .resolve_enum_name(enum_name.as_deref(), variant)
                    .unwrap_or_default();
                let path = if resolved.is_empty() {
                    escape_ident(variant)
                } else {
                    format!("{}::{}", escape_ident(&resolved), escape_ident(variant))
                };
                if fields.is_empty() {
                    return format!("matches!({scrut_ref}, {path})");
                }
                let boxed = self
                    .boxed_enum_fields
                    .get(&(resolved.clone(), variant.clone()));
                let field_tys = self.lookup_enum_variant_field_tys(&resolved, lowered_type_args(pat_ty), variant);
                let mut vars = Vec::with_capacity(fields.len());
                let mut checks = Vec::new();
                for (i, sub) in fields.iter().enumerate() {
                    if matches!(
                        sub,
                        Pattern::Wildcard(_) | Pattern::Var(_, _) | Pattern::Unit(_)
                    ) {
                        vars.push("_".to_string());
                    } else {
                        let tv = next_tmp(tmp_counter, "ef");
                        let is_boxed = boxed.and_then(|b| b.get(i).copied()).unwrap_or(false);
                        let sub_ref = if is_boxed {
                            format!("{tv}.as_ref()")
                        } else {
                            tv.clone()
                        };
                        let fty = field_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                        let sub_check = self.emit_ref_pattern_check_inner(
                            &sub_ref,
                            sub,
                            &fty,
                            false,
                            _guard_bindings,
                            _guard_env,
                            tmp_counter,
                        );
                        vars.push(tv);
                        if sub_check != "true" {
                            checks.push(sub_check);
                        }
                    }
                }
                let body = if checks.is_empty() {
                    "true".to_string()
                } else {
                    checks.join(" && ")
                };
                format!(
                    "match {scrut_ref} {{ {path}({}) => {{ {body} }}, _ => false }}",
                    vars.join(", ")
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_ref_pattern_check_with_cont(
        &self,
        scrut_ref: &str,
        pat: &Pattern,
        pat_ty: &LoweredTy,
        cont_expr: &str,
        guard_env: &mut BTreeMap<String, VarInfo>,
        tmp_counter: &mut usize,
    ) -> Result<String, String> {
        let it = self.int_ty();
        match pat {
            Pattern::Wildcard(_) | Pattern::Unit(_) => Ok(cont_expr.to_string()),
            Pattern::Int(n, _) => Ok(format!(
                "(if *({scrut_ref}) == {n}_{it} {{ {cont_expr} }} else {{ false }})"
            )),
            Pattern::Bool(b, _) => {
                let lit = if *b { "true" } else { "false" };
                Ok(format!(
                    "(if *({scrut_ref}) == {lit} {{ {cont_expr} }} else {{ false }})"
                ))
            }
            Pattern::Var(name, _) => {
                if name == "_" {
                    return Ok(cont_expr.to_string());
                }
                let ident = escape_ident(name);
                if pat_ty.is_copy() {
                    guard_env.insert(name.clone(), VarInfo::owned(pat_ty.clone()));
                    Ok(format!("{{ let {ident} = *({scrut_ref}); {cont_expr} }}"))
                } else {
                    guard_env.insert(name.clone(), VarInfo::borrowed(pat_ty.clone()));
                    Ok(format!("{{ let {ident} = {scrut_ref}; {cont_expr} }}"))
                }
            }
            Pattern::Tuple(pats, _) => {
                let elem_tys = match pat_ty {
                    LoweredTy::Tuple(ts) => ts.clone(),
                    _ => vec![LoweredTy::Unknown; pats.len()],
                };
                let vars: Vec<String> = (0..pats.len())
                    .map(|_| next_tmp(tmp_counter, "tp"))
                    .collect();
                let mut inner = cont_expr.to_string();
                for i in (0..pats.len()).rev() {
                    let ety = elem_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                    inner = self.emit_ref_pattern_check_with_cont(
                        &vars[i],
                        &pats[i],
                        &ety,
                        &inner,
                        guard_env,
                        tmp_counter,
                    )?;
                }
                let pat_tuple = if vars.len() == 1 {
                    format!("({},)", vars[0])
                } else {
                    format!("({})", vars.join(", "))
                };
                Ok(format!("{{ let {pat_tuple} = {scrut_ref}; {inner} }}"))
            }
            Pattern::Struct { name, fields, .. } => {
                let vars: Vec<String> = (0..fields.len())
                    .map(|_| next_tmp(tmp_counter, "sf"))
                    .collect();
                let mut inner = cont_expr.to_string();
                for i in (0..fields.len()).rev() {
                    let (fname, fpat) = &fields[i];
                    let fty = self.lookup_struct_field_ty(name, lowered_type_args(pat_ty), fname);
                    inner = self.emit_ref_pattern_check_with_cont(
                        &vars[i],
                        fpat,
                        &fty,
                        &inner,
                        guard_env,
                        tmp_counter,
                    )?;
                }
                let mut binds: Vec<String> = fields
                    .iter()
                    .zip(vars.iter())
                    .map(|((fname, _), v)| format!("{}: {v}", escape_ident(fname)))
                    .collect();
                binds.push("..".to_string());
                Ok(format!(
                    "{{ let {} {{ {} }} = {scrut_ref}; {inner} }}",
                    escape_ident(name),
                    binds.join(", ")
                ))
            }
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let resolved = self
                    .resolve_enum_name(enum_name.as_deref(), variant)
                    .unwrap_or_default();
                let path = if resolved.is_empty() {
                    escape_ident(variant)
                } else {
                    format!("{}::{}", escape_ident(&resolved), escape_ident(variant))
                };
                if fields.is_empty() {
                    return Ok(format!(
                        "match {scrut_ref} {{ {path} => {{ {cont_expr} }}, _ => false }}"
                    ));
                }
                let boxed = self
                    .boxed_enum_fields
                    .get(&(resolved.clone(), variant.clone()));
                let field_tys = self.lookup_enum_variant_field_tys(&resolved, lowered_type_args(pat_ty), variant);
                let vars: Vec<String> = (0..fields.len())
                    .map(|_| next_tmp(tmp_counter, "ef"))
                    .collect();
                let mut inner = cont_expr.to_string();
                for i in (0..fields.len()).rev() {
                    let is_boxed = boxed.and_then(|b| b.get(i).copied()).unwrap_or(false);
                    let sub_ref = if is_boxed {
                        format!("{}.as_ref()", vars[i])
                    } else {
                        vars[i].clone()
                    };
                    let fty = field_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                    inner = self.emit_ref_pattern_check_with_cont(
                        &sub_ref,
                        &fields[i],
                        &fty,
                        &inner,
                        guard_env,
                        tmp_counter,
                    )?;
                }
                Ok(format!(
                    "match {scrut_ref} {{ {path}({}) => {{ {inner} }}, _ => false }}",
                    vars.join(", ")
                ))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_phase2_destructure(
        &self,
        scrut_expr: &str,
        pat: &Pattern,
        pat_ty: &LoweredTy,
        is_borrowed: bool,
        stmts: &mut Vec<String>,
        arm_env: &mut BTreeMap<String, VarInfo>,
        tmp_counter: &mut usize,
    ) {
        match pat {
            Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(_, _) | Pattern::Bool(_, _) => {}
            Pattern::Var(name, _) => {
                if name == "_" {
                    return;
                }
                let ident = escape_ident(name);
                if is_borrowed && pat_ty.is_copy() {
                    stmts.push(format!("let {ident} = *({scrut_expr});"));
                    arm_env.insert(name.clone(), VarInfo::owned(pat_ty.clone()));
                } else {
                    stmts.push(format!("let {ident} = {scrut_expr};"));
                    arm_env.insert(
                        name.clone(),
                        if is_borrowed && !pat_ty.is_copy() {
                            VarInfo::borrowed(pat_ty.clone())
                        } else {
                            VarInfo::owned(pat_ty.clone())
                        },
                    );
                }
            }
            Pattern::Tuple(pats, _) => {
                let elem_tys = match pat_ty {
                    LoweredTy::Tuple(ts) => ts.clone(),
                    _ => vec![LoweredTy::Unknown; pats.len()],
                };
                let mut vars = Vec::with_capacity(pats.len());
                let mut pending = Vec::new();
                for (i, p) in pats.iter().enumerate() {
                    if matches!(
                        p,
                        Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(_, _) | Pattern::Bool(_, _)
                    ) {
                        vars.push("_".to_string());
                    } else {
                        let tv = next_tmp(tmp_counter, "dt");
                        let ety = elem_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                        pending.push((tv.clone(), p, ety));
                        vars.push(tv);
                    }
                }
                if !pending.is_empty() {
                    let pat_tuple = if vars.len() == 1 {
                        format!("({},)", vars[0])
                    } else {
                        format!("({})", vars.join(", "))
                    };
                    stmts.push(format!("let {pat_tuple} = {scrut_expr};"));
                    for (tv, p, ety) in pending {
                        self.emit_phase2_destructure(
                            &tv,
                            p,
                            &ety,
                            is_borrowed,
                            stmts,
                            arm_env,
                            tmp_counter,
                        );
                    }
                }
            }
            Pattern::Struct { name, fields, .. } => {
                let mut binds = Vec::new();
                let mut pending = Vec::new();
                for (fname, fpat) in fields {
                    if !matches!(
                        fpat,
                        Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(_, _) | Pattern::Bool(_, _)
                    ) {
                        let tv = next_tmp(tmp_counter, "ds");
                        let fty = self.lookup_struct_field_ty(name, lowered_type_args(pat_ty), fname);
                        binds.push(format!("{}: {tv}", escape_ident(fname)));
                        pending.push((tv, fpat, fty));
                    }
                }
                if !pending.is_empty() {
                    binds.push("..".to_string());
                    stmts.push(format!(
                        "let {} {{ {} }} = {scrut_expr};",
                        escape_ident(name),
                        binds.join(", ")
                    ));
                    for (tv, fpat, fty) in pending {
                        self.emit_phase2_destructure(
                            &tv,
                            fpat,
                            &fty,
                            is_borrowed,
                            stmts,
                            arm_env,
                            tmp_counter,
                        );
                    }
                }
            }
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                if fields.is_empty() {
                    return;
                }
                let resolved = self
                    .resolve_enum_name(enum_name.as_deref(), variant)
                    .unwrap_or_default();
                let path = if resolved.is_empty() {
                    escape_ident(variant)
                } else {
                    format!("{}::{}", escape_ident(&resolved), escape_ident(variant))
                };
                let boxed = self
                    .boxed_enum_fields
                    .get(&(resolved.clone(), variant.clone()));
                let field_tys = self.lookup_enum_variant_field_tys(&resolved, lowered_type_args(pat_ty), variant);

                let mut vars = Vec::with_capacity(fields.len());
                let mut pending = Vec::new();
                for (i, sub) in fields.iter().enumerate() {
                    if matches!(
                        sub,
                        Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(_, _) | Pattern::Bool(_, _)
                    ) {
                        vars.push("_".to_string());
                    } else {
                        let tv = next_tmp(tmp_counter, "de");
                        let is_boxed = boxed.and_then(|b| b.get(i).copied()).unwrap_or(false);
                        let sub_expr = if is_boxed {
                            if is_borrowed {
                                format!("{tv}.as_ref()")
                            } else {
                                format!("*{tv}")
                            }
                        } else {
                            tv.clone()
                        };
                        let fty = field_tys.get(i).cloned().unwrap_or(LoweredTy::Unknown);
                        pending.push((sub_expr, sub, fty));
                        vars.push(tv);
                    }
                }
                if !pending.is_empty() {
                    stmts.push(format!(
                        "let {path}({}) = {scrut_expr} else {{ unreachable!() }};",
                        vars.join(", ")
                    ));
                    for (sub_expr, sub, fty) in pending {
                        self.emit_phase2_destructure(
                            &sub_expr,
                            sub,
                            &fty,
                            is_borrowed,
                            stmts,
                            arm_env,
                            tmp_counter,
                        );
                    }
                }
            }
        }
    }

    fn resolve_enum_name(&self, explicit: Option<&str>, variant: &str) -> Option<String> {
        if let Some(en) = explicit {
            return Some(en.to_string());
        }
        self.variant_to_enum.get(variant).cloned()
    }

    fn lookup_struct_field_ty(
        &self,
        struct_name: &str,
        type_args: &[LoweredTy],
        field_name: &str,
    ) -> LoweredTy {
        let Some(st) = self.structs.get(struct_name) else {
            return LoweredTy::Unknown;
        };
        let Some(field) = st.fields.iter().find(|f| f.name == field_name) else {
            return LoweredTy::Unknown;
        };
        let tps: BTreeSet<String> = st.type_params.iter().cloned().collect();
        let raw = lower_type_expr(&field.ty, &self.structs, &self.enums, &tps);
        if st.type_params.is_empty() || type_args.is_empty() {
            return raw;
        }
        let subst: BTreeMap<String, LoweredTy> = st
            .type_params
            .iter()
            .zip(type_args.iter())
            .map(|(tp, arg)| (tp.clone(), arg.clone()))
            .collect();
        subst_lowered_ty(&raw, &subst)
    }

    fn lookup_enum_variant_field_tys(
        &self,
        enum_name: &str,
        type_args: &[LoweredTy],
        variant: &str,
    ) -> Vec<LoweredTy> {
        let Some(en) = self.enums.get(enum_name) else {
            return Vec::new();
        };
        let Some(v) = en.variants.iter().find(|v| v.name == variant) else {
            return Vec::new();
        };
        let tps: BTreeSet<String> = en.type_params.iter().cloned().collect();
        let subst: BTreeMap<String, LoweredTy> = en
            .type_params
            .iter()
            .zip(type_args.iter())
            .map(|(tp, arg)| (tp.clone(), arg.clone()))
            .collect();
        v.fields
            .iter()
            .map(|t| {
                let raw = lower_type_expr(t, &self.structs, &self.enums, &tps);
                if subst.is_empty() {
                    raw
                } else {
                    subst_lowered_ty(&raw, &subst)
                }
            })
            .collect()
    }

    fn infer_expr_ty(&self, expr: &Expr, env: &BTreeMap<String, VarInfo>) -> LoweredTy {
        match expr {
            Expr::Unit(_)
            | Expr::ObsProbe { .. }
            | Expr::ObsDiagram { .. }
            | Expr::DefEq { .. }
            | Expr::Forall { .. }
            | Expr::Exists { .. } => LoweredTy::Unit,
            Expr::Int(n, _) => {
                if self.opts.int_width == IntWidth::I64 && *n > i64::MAX as i128 {
                    LoweredTy::U64
                } else {
                    LoweredTy::Int
                }
            }
            Expr::Float(_, _) => LoweredTy::Float,
            Expr::Bool(_, _) => LoweredTy::Bool,
            Expr::Str(_, _) => LoweredTy::Str,
            Expr::Var(name, _) => {
                if let Some(info) = env.get(name) {
                    info.ty.clone()
                } else if let Some((en, _)) = name.rsplit_once("::") {
                    LoweredTy::Enum(en.to_string(), Vec::new())
                } else {
                    LoweredTy::Unknown
                }
            }
            Expr::Unary { op, operand, .. } => match op {
                UnOp::Not => LoweredTy::Bool,
                UnOp::Neg => {
                    let inner = self.infer_expr_ty(operand, env);
                    if inner == LoweredTy::Float || inner.is_fixed_int() {
                        inner
                    } else {
                        LoweredTy::Int
                    }
                }
            },
            Expr::Binary { op, lhs, rhs, .. } => match op {
                BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies => LoweredTy::Bool,
                _ => {
                    let lt = self.infer_expr_ty(lhs, env);
                    let rt = self.infer_expr_ty(rhs, env);
                    if lt == LoweredTy::Float || rt == LoweredTy::Float {
                        LoweredTy::Float
                    } else if lt.is_fixed_int() {
                        lt
                    } else if rt.is_fixed_int() {
                        rt
                    } else {
                        LoweredTy::Int
                    }
                }
            },
            Expr::Call { callee, args, .. } => {
                if matches!(callee.as_str(), "sqrt_f64" | "abs_f64" | "int_to_float") {
                    return LoweredTy::Float;
                }
                if matches!(
                    callee.as_str(),
                    "float_to_int" | "str_len" | "str_byte_at" | "vec_len"
                ) {
                    return LoweredTy::Int;
                }
                if matches!(callee.as_str(), "read_file" | "str_slice" | "str_concat") {
                    return LoweredTy::Str;
                }
                if matches!(callee.as_str(), "write_file" | "str_eq") {
                    return LoweredTy::Bool;
                }
                if callee == "vec_new" {
                    return LoweredTy::Array(Box::new(LoweredTy::Int));
                }
                if matches!(callee.as_str(), "vec_push" | "vec_set") && !args.is_empty() {
                    let vty = self.infer_expr_ty(&args[0], env);
                    if vty.is_array() {
                        return vty;
                    }
                    return LoweredTy::Array(Box::new(LoweredTy::Int));
                }
                if callee == "vec_pop" && args.len() == 1 {
                    let vty = self.infer_expr_ty(&args[0], env);
                    let elem = match &vty {
                        LoweredTy::Array(e) => (**e).clone(),
                        _ => LoweredTy::Int,
                    };
                    let arr_ty = if vty.is_array() {
                        vty
                    } else {
                        LoweredTy::Array(Box::new(elem.clone()))
                    };
                    return LoweredTy::Tuple(vec![arr_ty, elem]);
                }
                if callee == "vec_get" && !args.is_empty() {
                    return match self.infer_expr_ty(&args[0], env) {
                        LoweredTy::Array(elem) => *elem,
                        _ => LoweredTy::Int,
                    };
                }
                if callee == "Array::fill" && args.len() == 2 {
                    return LoweredTy::Array(Box::new(self.infer_expr_ty(&args[1], env)));
                }
                if callee == "Array::clone" && args.len() == 1 {
                    return self.infer_expr_ty(&args[0], env);
                }
                if matches!(callee.as_str(), "carry_split" | "carry_split_signed") {
                    return LoweredTy::Tuple(vec![LoweredTy::Int, LoweredTy::Int]);
                }
                if callee == "declassify_ct" && args.len() == 1 {
                    return self.infer_expr_ty(&args[0], env);
                }
                if matches!(callee.as_str(), "print_str" | "print_int" | "print_float") {
                    return LoweredTy::Unit;
                }
                if callee == "force" && args.len() == 1 {
                    return match self.infer_expr_ty(&args[0], env) {
                        LoweredTy::LazyOnce(inner) | LoweredTy::LazyMany(inner) => *inner,
                        _ => LoweredTy::Unknown,
                    };
                }
                if callee == "range" {
                    return LoweredTy::Stream(Box::new(LoweredTy::Int));
                }
                if matches!(callee.as_str(), "filter" | "take") && !args.is_empty() {
                    return self.infer_expr_ty(&args[0], env);
                }
                if callee == "map" && args.len() == 2 {
                    let elem_ty = match self.infer_expr_ty(&args[0], env) {
                        LoweredTy::Stream(et) => *et,
                        _ => LoweredTy::Int,
                    };
                    let out_ty = match &args[1] {
                        Expr::Closure { params, body, .. } if params.len() == 1 => {
                            let mut inner_env = env.clone();
                            inner_env.insert(params[0].name.clone(), VarInfo::owned(elem_ty));
                            self.infer_expr_ty(body, &inner_env)
                        }
                        Expr::Var(fn_name, _) if self.fn_sigs.contains_key(fn_name) => {
                            self.fn_sigs[fn_name].ret_ty.clone()
                        }
                        other => match self.infer_expr_ty(other, env) {
                            LoweredTy::Closure(_, ret) => *ret,
                            _ => LoweredTy::Int,
                        },
                    };
                    return LoweredTy::Stream(Box::new(out_ty));
                }
                if callee == "fold" && args.len() >= 2 {
                    return self.infer_expr_ty(&args[1], env);
                }
                if callee == "sum" && args.len() == 1 {
                    return match self.infer_expr_ty(&args[0], env) {
                        LoweredTy::Stream(et) => *et,
                        _ => LoweredTy::Int,
                    };
                }
                if let Some(VarInfo {
                    ty: LoweredTy::Closure(_, ret),
                    ..
                }) = env.get(callee)
                {
                    return (**ret).clone();
                }
                if let Some(sig) = self.fn_sigs.get(callee) {
                    if sig.type_params.is_empty() {
                        return sig.ret_ty.clone();
                    }
                    let mut subst = BTreeMap::new();
                    for ((_, pty, _), arg) in sig.params.iter().zip(args.iter()) {
                        let aty = self.infer_expr_ty(arg, env);
                        unify_lowered_ty(pty, &aty, &mut subst);
                    }
                    return subst_lowered_ty(&sig.ret_ty, &subst);
                }
                if let Some((en, variant)) = callee.rsplit_once("::") {
                    if let Some(edecl) = self.enums.get(en)
                        && !edecl.type_params.is_empty()
                        && let Some(v) = edecl.variants.iter().find(|v| v.name == variant)
                    {
                        let tps: BTreeSet<String> = edecl.type_params.iter().cloned().collect();
                        let mut subst = BTreeMap::new();
                        for (fty, arg) in v.fields.iter().zip(args.iter()) {
                            let pat = lower_type_expr(fty, &self.structs, &self.enums, &tps);
                            let aty = self.infer_expr_ty(arg, env);
                            unify_lowered_ty(&pat, &aty, &mut subst);
                        }
                        if edecl.type_params.iter().all(|tp| subst.contains_key(tp)) {
                            let resolved = edecl
                                .type_params
                                .iter()
                                .filter_map(|tp| subst.get(tp).cloned())
                                .collect();
                            return LoweredTy::Enum(en.to_string(), resolved);
                        }
                    }
                    return LoweredTy::Enum(en.to_string(), Vec::new());
                }
                LoweredTy::Unknown
            }
            Expr::MethodCall {
                receiver, method, ..
            } => match method.as_str() {
                "len" => LoweredTy::Int,
                "get" => match self.infer_expr_ty(receiver, env) {
                    LoweredTy::Array(elem) => *elem,
                    _ => LoweredTy::Int,
                },
                "set_inplace" | "borrow" => self.infer_expr_ty(receiver, env),
                _ => LoweredTy::Unknown,
            },
            Expr::Index { base, .. } => match self.infer_expr_ty(base, env) {
                LoweredTy::Array(elem) => *elem,
                _ => LoweredTy::Int,
            },
            Expr::Field { base, field, .. } => match self.infer_expr_ty(base, env) {
                LoweredTy::Tuple(elems) => field
                    .parse::<usize>()
                    .ok()
                    .and_then(|idx| elems.get(idx).cloned())
                    .unwrap_or(LoweredTy::Unknown),
                LoweredTy::Struct(sname, sargs) => {
                    self.lookup_struct_field_ty(&sname, &sargs, field)
                }
                _ => LoweredTy::Unknown,
            },
            Expr::Tuple(elems, _) => {
                LoweredTy::Tuple(elems.iter().map(|e| self.infer_expr_ty(e, env)).collect())
            }
            Expr::ArrayLit(elems, _) => {
                let elem_ty = elems
                    .first()
                    .map(|e| self.infer_expr_ty(e, env))
                    .unwrap_or(LoweredTy::Int);
                LoweredTy::Array(Box::new(elem_ty))
            }
            Expr::StructLit {
                name, fields, base, ..
            } => {
                if let Some(st) = self.structs.get(name)
                    && !st.type_params.is_empty()
                {
                    let tps: BTreeSet<String> = st.type_params.iter().cloned().collect();
                    let mut subst = BTreeMap::new();
                    if let Some(b) = base
                        && let LoweredTy::Struct(bn, bargs) = self.infer_expr_ty(b, env)
                        && bn == *name
                    {
                        for (tp, ba) in st.type_params.iter().zip(bargs) {
                            subst.entry(tp.clone()).or_insert(ba);
                        }
                    }
                    for (fname, fexpr) in fields {
                        if let Some(sf) = st.fields.iter().find(|f| f.name == *fname) {
                            let pat = lower_type_expr(&sf.ty, &self.structs, &self.enums, &tps);
                            let aty = self.infer_expr_ty(fexpr, env);
                            unify_lowered_ty(&pat, &aty, &mut subst);
                        }
                    }
                    if st.type_params.iter().all(|tp| subst.contains_key(tp)) {
                        let resolved = st
                            .type_params
                            .iter()
                            .filter_map(|tp| subst.get(tp).cloned())
                            .collect();
                        return LoweredTy::Struct(name.clone(), resolved);
                    }
                }
                LoweredTy::Struct(name.clone(), Vec::new())
            }
            Expr::Match { arms, .. } => arms
                .iter()
                .map(|a| self.infer_expr_ty(&a.body, env))
                .find(|t| *t != LoweredTy::Unknown)
                .unwrap_or(LoweredTy::Unknown),
            Expr::Region { body, .. } | Expr::Block(body) => self.infer_block_ty(body, env),
            Expr::Provide {
                cap_name,
                effect_name,
                body,
                ..
            } => {
                let mut inner_env = env.clone();
                inner_env.insert(cap_name.clone(), VarInfo::cap_local(effect_name.clone()));
                self.infer_block_ty(body, &inner_env)
            }
            Expr::Perform { cap, op, .. } => {
                if let Some(VarInfo {
                    ty: LoweredTy::Cap(eff_name),
                    ..
                }) = env.get(cap)
                    && let Some(edecl) = self.effects.get(eff_name)
                    && let Some(op_decl) = edecl.ops.iter().find(|o| o.name == *op)
                {
                    return self.lower_type(&op_decl.ret_ty);
                }
                LoweredTy::Unknown
            }
            Expr::Closure { params, body, .. } => {
                let mut inner_env = env.clone();
                let mut ptys = Vec::with_capacity(params.len());
                for p in params {
                    let pty = self.lower_type(&p.ty);
                    inner_env.insert(p.name.clone(), VarInfo::owned(pty.clone()));
                    ptys.push(pty);
                }
                let rty = self.infer_expr_ty(body, &inner_env);
                LoweredTy::Closure(ptys, Box::new(rty))
            }
            Expr::Thunk { .. } => LoweredTy::Unknown,
            Expr::Lazy { body, .. } => {
                let inner = self.infer_expr_ty(body, env);
                LoweredTy::LazyMany(Box::new(inner))
            }
        }
    }

    fn infer_block_ty(&self, block: &Block, env: &BTreeMap<String, VarInfo>) -> LoweredTy {
        let mut local_env = env.clone();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    name, ty, value, ..
                } => {
                    let lty = ty
                        .as_ref()
                        .map(|t| self.lower_type(t))
                        .unwrap_or_else(|| self.infer_expr_ty(value, &local_env));
                    local_env.insert(name.clone(), VarInfo::owned(lty));
                }
                Stmt::LetTuple {
                    bindings,
                    ty,
                    value,
                    ..
                } => {
                    let tuple_ty = ty
                        .as_ref()
                        .map(|t| self.lower_type(t))
                        .unwrap_or_else(|| self.infer_expr_ty(value, &local_env));
                    let elem_tys = match tuple_ty {
                        LoweredTy::Tuple(ts) => ts,
                        _ => vec![LoweredTy::Unknown; bindings.len()],
                    };
                    for (b, ety) in bindings.iter().zip(elem_tys) {
                        if b.name != "_" {
                            local_env.insert(b.name.clone(), VarInfo::owned(ety));
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(tail) = &block.tail_expr {
            return self.infer_expr_ty(tail, &local_env);
        }
        if let Some(Stmt::Defer { body, .. }) = block.stmts.last()
            && block_produces_value(body)
        {
            return self.infer_block_ty(body, &local_env);
        }
        if let Some(Stmt::If {
            then_block,
            else_block: Some(eb),
            ..
        }) = block.stmts.last()
            && block_produces_value(then_block)
            && block_produces_value(eb)
        {
            let t = self.infer_block_ty(then_block, &local_env);
            if t != LoweredTy::Unknown {
                return t;
            }
            return self.infer_block_ty(eb, &local_env);
        }
        LoweredTy::Unit
    }
}

fn block_produces_value(block: &Block) -> bool {
    if block.tail_expr.is_some() {
        return true;
    }
    match block.stmts.last() {
        Some(Stmt::Defer { body, .. }) => block_produces_value(body),
        Some(Stmt::If {
            then_block,
            else_block: Some(eb),
            ..
        }) => block_produces_value(then_block) && block_produces_value(eb),
        _ => false,
    }
}

fn lowered_type_args(ty: &LoweredTy) -> &[LoweredTy] {
    match ty {
        LoweredTy::Struct(_, args) | LoweredTy::Enum(_, args) => args.as_slice(),
        _ => &[],
    }
}

fn subst_lowered_ty(ty: &LoweredTy, subst: &BTreeMap<String, LoweredTy>) -> LoweredTy {
    if subst.is_empty() {
        return ty.clone();
    }
    match ty {
        LoweredTy::TypeParam(name) => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
        LoweredTy::Array(elem) => LoweredTy::Array(Box::new(subst_lowered_ty(elem, subst))),
        LoweredTy::Struct(name, args) => LoweredTy::Struct(
            name.clone(),
            args.iter().map(|a| subst_lowered_ty(a, subst)).collect(),
        ),
        LoweredTy::Enum(name, args) => LoweredTy::Enum(
            name.clone(),
            args.iter().map(|a| subst_lowered_ty(a, subst)).collect(),
        ),
        LoweredTy::Tuple(elems) => {
            LoweredTy::Tuple(elems.iter().map(|e| subst_lowered_ty(e, subst)).collect())
        }
        other => other.clone(),
    }
}

fn unify_lowered_ty(
    pattern: &LoweredTy,
    actual: &LoweredTy,
    subst: &mut BTreeMap<String, LoweredTy>,
) {
    if *actual == LoweredTy::Unknown {
        return;
    }
    match (pattern, actual) {
        (LoweredTy::TypeParam(tp), act) => {
            subst.entry(tp.clone()).or_insert_with(|| act.clone());
        }
        (LoweredTy::Array(p), LoweredTy::Array(a)) => unify_lowered_ty(p, a, subst),
        (LoweredTy::Tuple(p), LoweredTy::Tuple(a)) if p.len() == a.len() => {
            for (x, y) in p.iter().zip(a.iter()) {
                unify_lowered_ty(x, y, subst);
            }
        }
        (LoweredTy::Struct(n1, a1), LoweredTy::Struct(n2, a2))
        | (LoweredTy::Enum(n1, a1), LoweredTy::Enum(n2, a2))
            if n1 == n2 && a1.len() == a2.len() =>
        {
            for (x, y) in a1.iter().zip(a2.iter()) {
                unify_lowered_ty(x, y, subst);
            }
        }
        _ => {}
    }
}

// ============================================================================
// Interprocedural Analyses: Recursive Enum Boxing & Borrow/Owned Parameters
// ============================================================================

fn lower_type_expr(
    ty: &TypeExpr,
    structs: &BTreeMap<String, &StructDecl>,
    enums: &BTreeMap<String, &EnumDecl>,
    type_params: &BTreeSet<String>,
) -> LoweredTy {
    match &ty.kind {
        TypeKind::Unit | TypeKind::View => LoweredTy::Unit,
        TypeKind::Cap(eff) => LoweredTy::Cap(eff.clone()),
        TypeKind::Bool => LoweredTy::Bool,
        TypeKind::Nat | TypeKind::Int => LoweredTy::Int,
        TypeKind::Float => LoweredTy::Float,
        TypeKind::U8 => LoweredTy::U8,
        TypeKind::U32 => LoweredTy::U32,
        TypeKind::U64 => LoweredTy::U64,
        TypeKind::I64 => LoweredTy::I64,
        TypeKind::Usize => LoweredTy::Usize,
        TypeKind::String => LoweredTy::Str,
        TypeKind::Refined { base, .. } => lower_type_expr(base, structs, enums, type_params),
        TypeKind::Tuple(elems) => LoweredTy::Tuple(
            elems
                .iter()
                .map(|e| lower_type_expr(e, structs, enums, type_params))
                .collect(),
        ),
        TypeKind::Named {
            name, type_args, ..
        } => {
            if type_args.is_empty() && type_params.contains(name) {
                LoweredTy::TypeParam(name.clone())
            } else if matches!(name.as_str(), "Array" | "Vec" | "Seq") {
                let elem = type_args
                    .first()
                    .map(|t| lower_type_expr(t, structs, enums, type_params))
                    .unwrap_or(LoweredTy::Int);
                LoweredTy::Array(Box::new(elem))
            } else if name == "Stream" {
                let elem = type_args
                    .first()
                    .map(|t| lower_type_expr(t, structs, enums, type_params))
                    .unwrap_or(LoweredTy::Int);
                LoweredTy::Stream(Box::new(elem))
            } else if structs.contains_key(name) {
                let args = type_args
                    .iter()
                    .map(|t| lower_type_expr(t, structs, enums, type_params))
                    .collect();
                LoweredTy::Struct(name.clone(), args)
            } else if enums.contains_key(name) {
                let args = type_args
                    .iter()
                    .map(|t| lower_type_expr(t, structs, enums, type_params))
                    .collect();
                LoweredTy::Enum(name.clone(), args)
            } else {
                LoweredTy::Int
            }
        }
        TypeKind::Fn { params, ret, .. } => LoweredTy::Closure(
            params
                .iter()
                .map(|p| lower_type_expr(p, structs, enums, type_params))
                .collect(),
            Box::new(lower_type_expr(ret, structs, enums, type_params)),
        ),
        TypeKind::Lazy(inner) => {
            let lowered = lower_type_expr(inner, structs, enums, type_params);
            if ty.mode.linearity == Linearity::Once {
                LoweredTy::LazyOnce(Box::new(lowered))
            } else {
                LoweredTy::LazyMany(Box::new(lowered))
            }
        }
        TypeKind::Infer => LoweredTy::Unknown,
    }
}

fn collect_direct_type_deps(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match &ty.kind {
        TypeKind::Named { name, .. } => {
            // `Array`/`Vec`/`Seq` already heap-allocate via `Vec<T>`, breaking size recursion.
            if !matches!(name.as_str(), "Array" | "Vec" | "Seq") {
                out.insert(name.clone());
            }
        }
        TypeKind::Refined { base, .. } => collect_direct_type_deps(base, out),
        TypeKind::Tuple(elems) => {
            for e in elems {
                collect_direct_type_deps(e, out);
            }
        }
        _ => {}
    }
}

fn compute_boxed_enum_fields(
    structs: &BTreeMap<String, &StructDecl>,
    enums: &BTreeMap<String, &EnumDecl>,
) -> BTreeMap<(String, String), Vec<bool>> {
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, st) in structs {
        let entry = adj.entry(name.clone()).or_default();
        for f in &st.fields {
            collect_direct_type_deps(&f.ty, entry);
        }
    }
    for (name, en) in enums {
        let entry = adj.entry(name.clone()).or_default();
        for v in &en.variants {
            for fty in &v.fields {
                collect_direct_type_deps(fty, entry);
            }
        }
    }

    let can_reach = |start: &str, target: &str| -> bool {
        let mut stack = vec![start.to_string()];
        let mut visited = BTreeSet::new();
        while let Some(cur) = stack.pop() {
            if cur == target {
                return true;
            }
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(nexts) = adj.get(&cur) {
                for n in nexts {
                    stack.push(n.clone());
                }
            }
        }
        false
    };

    let mut result = BTreeMap::new();
    for (ename, en) in enums {
        for v in &en.variants {
            let mut flags = Vec::with_capacity(v.fields.len());
            for fty in &v.fields {
                let mut deps = BTreeSet::new();
                collect_direct_type_deps(fty, &mut deps);
                let recursive = deps.iter().any(|d| can_reach(d, ename));
                flags.push(recursive);
            }
            result.insert((ename.clone(), v.name.clone()), flags);
        }
    }
    result
}

pub(crate) fn extern_fn_default_bool(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    !(lower.contains("cancel")
        || lower.contains("abort")
        || lower.contains("fail")
        || lower.contains("err"))
}

fn effects_can_abort(fn_effects: &[String], effects: &BTreeMap<String, &EffectDecl>) -> bool {
    fn_effects.iter().any(|ename| {
        effects
            .get(ename)
            .is_some_and(|e| e.cfl == ControlFlowLinearity::AbortiveOneShot)
    })
}

fn effects_multishot(
    fn_effects: &[String],
    effects: &BTreeMap<String, &EffectDecl>,
) -> Option<String> {
    fn_effects
        .iter()
        .find(|ename| {
            effects
                .get(ename.as_str())
                .is_some_and(|e| e.cfl == ControlFlowLinearity::Multishot)
        })
        .cloned()
}

fn compute_fn_signatures(
    fns: &[&FnDecl],
    extern_fns: &[&ExternFnDecl],
    structs: &BTreeMap<String, &StructDecl>,
    enums: &BTreeMap<String, &EnumDecl>,
    effects: &BTreeMap<String, &EffectDecl>,
) -> BTreeMap<String, FnSig> {
    let mut param_tys: BTreeMap<String, Vec<(String, LoweredTy)>> = BTreeMap::new();
    let mut ret_tys: BTreeMap<String, LoweredTy> = BTreeMap::new();
    let mut owned: BTreeMap<(String, usize), bool> = BTreeMap::new();
    let mut mutated_directly: BTreeMap<(String, usize), bool> = BTreeMap::new();

    // Register `extern fn` signatures first so fixed-point ownership propagation sees them.
    let empty_tps = BTreeSet::new();
    for ef in extern_fns {
        let pts: Vec<(String, LoweredTy)> = ef
            .params
            .iter()
            .map(|p| {
                (
                    p.name.clone(),
                    lower_type_expr(&p.ty, structs, enums, &empty_tps),
                )
            })
            .collect();
        for (i, (p, (_, pty))) in ef.params.iter().zip(pts.iter()).enumerate() {
            if !pty.is_copy() && !matches!(pty, LoweredTy::Cap(_)) {
                let needs_own = p.mode.uniqueness == Uniqueness::Unique
                    || p.mode.linearity == Linearity::Once
                    || p.grade == Grade::One
                    || p.ty.mode.uniqueness == Uniqueness::Unique
                    || p.ty.mode.linearity == Linearity::Once
                    || p.ty.grade == Grade::One;
                owned.insert((ef.name.clone(), i), needs_own);
            }
        }
        param_tys.insert(ef.name.clone(), pts);
        ret_tys.insert(
            ef.name.clone(),
            lower_type_expr(&ef.ret_ty, structs, enums, &empty_tps),
        );
    }

    for f in fns {
        let tps: BTreeSet<String> = f.type_params.iter().cloned().collect();
        let pts: Vec<(String, LoweredTy)> = f
            .params
            .iter()
            .map(|p| (p.name.clone(), lower_type_expr(&p.ty, structs, enums, &tps)))
            .collect();
        for (i, (pname, pty)) in pts.iter().enumerate() {
            if !pty.is_copy() && !matches!(pty, LoweredTy::Cap(_)) {
                owned.insert((f.name.clone(), i), false);
                let directly_mut = block_mutates_var(&f.body, pname);
                mutated_directly.insert((f.name.clone(), i), directly_mut);
                if directly_mut {
                    owned.insert((f.name.clone(), i), true);
                }
            }
        }
        param_tys.insert(f.name.clone(), pts);
        ret_tys.insert(
            f.name.clone(),
            lower_type_expr(&f.ret_ty, structs, enums, &tps),
        );
    }

    // Fixed-point propagation: mark a non-Copy parameter `Owned` if it (or any non-Copy alias
    // destructured from it in a `match`) is mutated, returned, placed inside a constructed value,
    // bound to an owned local variable, or passed to an `Owned` parameter of another function.
    let mut changed = true;
    while changed {
        changed = false;
        for f in fns {
            let pts = &param_tys[&f.name];
            for (i, (pname, pty)) in pts.iter().enumerate() {
                if pty.is_copy()
                    || matches!(pty, LoweredTy::Cap(_))
                    || owned.get(&(f.name.clone(), i)).copied().unwrap_or(false)
                {
                    continue;
                }
                let mut tracked = BTreeSet::new();
                tracked.insert(pname.clone());
                if block_needs_owned(&f.body, &tracked, &owned, true) {
                    owned.insert((f.name.clone(), i), true);
                    changed = true;
                }
            }
        }
    }

    let mut sigs = BTreeMap::new();
    for ef in extern_fns {
        let pts = &param_tys[&ef.name];
        let params = pts
            .iter()
            .enumerate()
            .map(|(i, (pname, pty))| {
                let pass = if let LoweredTy::Cap(eff) = pty {
                    ParamPassMode::Cap(eff.clone())
                } else if pty.is_copy() {
                    ParamPassMode::Copy
                } else if owned.get(&(ef.name.clone(), i)).copied().unwrap_or(false) {
                    ParamPassMode::Owned { mutable: false }
                } else {
                    ParamPassMode::Borrowed
                };
                (pname.clone(), pty.clone(), pass)
            })
            .collect();
        sigs.insert(
            ef.name.clone(),
            FnSig {
                type_params: Vec::new(),
                params,
                ret_ty: ret_tys[&ef.name].clone(),
                can_abort: effects_can_abort(&ef.effects, effects),
                multishot_effect: effects_multishot(&ef.effects, effects),
            },
        );
    }

    for f in fns {
        let pts = &param_tys[&f.name];
        let params = pts
            .iter()
            .enumerate()
            .map(|(i, (pname, pty))| {
                let pass = if let LoweredTy::Cap(eff) = pty {
                    ParamPassMode::Cap(eff.clone())
                } else if pty.is_copy() {
                    ParamPassMode::Copy
                } else if owned.get(&(f.name.clone(), i)).copied().unwrap_or(false) {
                    ParamPassMode::Owned {
                        mutable: mutated_directly
                            .get(&(f.name.clone(), i))
                            .copied()
                            .unwrap_or(false),
                    }
                } else {
                    ParamPassMode::Borrowed
                };
                (pname.clone(), pty.clone(), pass)
            })
            .collect();
        sigs.insert(
            f.name.clone(),
            FnSig {
                type_params: f.type_params.clone(),
                params,
                ret_ty: ret_tys[&f.name].clone(),
                can_abort: effects_can_abort(&f.effects, effects),
                multishot_effect: effects_multishot(&f.effects, effects),
            },
        );
    }
    sigs
}

fn extract_array_len_param(ty: &TypeExpr) -> Option<String> {
    match &ty.kind {
        TypeKind::Refined { base, .. } => extract_array_len_param(base),
        TypeKind::Named {
            name,
            value_indices,
            ..
        } if matches!(name.as_str(), "Array" | "Vec" | "Seq") => {
            if value_indices.len() == 1
                && let Expr::Var(v, _) = &value_indices[0]
            {
                Some(v.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_array_len_const(ty: &TypeExpr) -> Option<usize> {
    match &ty.kind {
        TypeKind::Refined { base, .. } => extract_array_len_const(base),
        TypeKind::Named {
            name,
            value_indices,
            ..
        } if matches!(name.as_str(), "Array" | "Vec" | "Seq") => {
            if value_indices.len() == 1
                && let Expr::Int(k, _) = &value_indices[0]
                && *k > 0
            {
                usize::try_from(*k).ok()
            } else {
                None
            }
        }
        _ => None,
    }
}

fn lowered_int_range(ty: &LoweredTy, int_width: IntWidth) -> Option<(i128, i128, u32)> {
    match ty {
        LoweredTy::Int => match int_width {
            IntWidth::I64 => Some((i128::from(i64::MIN), i128::from(i64::MAX), 64)),
            IntWidth::I128 => Some((i128::MIN, i128::MAX, 128)),
        },
        LoweredTy::I64 => Some((i128::from(i64::MIN), i128::from(i64::MAX), 64)),
        LoweredTy::U8 => Some((0, i128::from(u8::MAX), 8)),
        LoweredTy::U32 => Some((0, i128::from(u32::MAX), 32)),
        LoweredTy::U64 => Some((0, i128::from(u64::MAX), 64)),
        LoweredTy::Usize => Some((0, usize::MAX as i128, usize::BITS)),
        _ => None,
    }
}

fn intersect_bounds(a: (i128, i128), b: (i128, i128)) -> Option<(i128, i128)> {
    let lo = a.0.max(b.0);
    let hi = a.1.min(b.1);
    if lo <= hi { Some((lo, hi)) } else { None }
}

fn intersect_opt_bounds(
    a: Option<(i128, i128)>,
    b: Option<(i128, i128)>,
) -> Option<(i128, i128)> {
    match (a, b) {
        (Some(x), Some(y)) => intersect_bounds(x, y),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

fn eval_const_int(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Int(k, _) => Some(*k),
        Expr::Unary {
            op: UnOp::Neg,
            operand,
            ..
        } => eval_const_int(operand)?.checked_neg(),
        _ => None,
    }
}

fn apply_var_cmp_bound(
    cur: (i128, i128),
    op: BinOp,
    k: i128,
    truth: bool,
) -> Option<(i128, i128)> {
    let eff = if truth {
        op
    } else {
        match op {
            BinOp::Lt => BinOp::Ge,
            BinOp::Le => BinOp::Gt,
            BinOp::Gt => BinOp::Le,
            BinOp::Ge => BinOp::Lt,
            BinOp::Eq => BinOp::Ne,
            BinOp::Ne => BinOp::Eq,
            _ => return Some(cur),
        }
    };
    let next = match eff {
        BinOp::Lt => (cur.0, cur.1.min(k.saturating_sub(1))),
        BinOp::Le => (cur.0, cur.1.min(k)),
        BinOp::Gt => (cur.0.max(k.saturating_add(1)), cur.1),
        BinOp::Ge => (cur.0.max(k), cur.1),
        BinOp::Eq => (cur.0.max(k), cur.1.min(k)),
        BinOp::Ne => {
            if k == cur.0 {
                (cur.0.saturating_add(1), cur.1)
            } else if k == cur.1 {
                (cur.0, cur.1.saturating_sub(1))
            } else {
                cur
            }
        }
        _ => cur,
    };
    if next.0 <= next.1 { Some(next) } else { None }
}

fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        _ => None,
    }
}

fn refine_bound_from_pred(var: &str, pred: &Expr, cur: (i128, i128)) -> (i128, i128) {
    match pred {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            let b1 = refine_bound_from_pred(var, lhs, cur);
            refine_bound_from_pred(var, rhs, b1)
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            if let Expr::Var(v, _) = lhs.as_ref()
                && v == var
                && let Some(k) = eval_const_int(rhs)
            {
                apply_var_cmp_bound(cur, *op, k, true).unwrap_or(cur)
            } else if let Expr::Var(v, _) = rhs.as_ref()
                && v == var
                && let Some(k) = eval_const_int(lhs)
                && let Some(fop) = flip_cmp(*op)
            {
                apply_var_cmp_bound(cur, fop, k, true).unwrap_or(cur)
            } else {
                cur
            }
        }
        _ => cur,
    }
}

/// Extracts sound closed `i128` interval bounds guaranteed by a verified QME `TypeExpr`.
fn type_bounds(ty: &TypeExpr, int_width: IntWidth) -> Option<(i128, i128)> {
    let base_max = match int_width {
        IntWidth::I64 => i128::from(i64::MAX),
        IntWidth::I128 => i128::MAX,
    };
    let base_min = match int_width {
        IntWidth::I64 => i128::from(i64::MIN),
        IntWidth::I128 => i128::MIN,
    };
    match &ty.kind {
        TypeKind::Int => Some((base_min, base_max)),
        TypeKind::Nat => Some((0, base_max)),
        TypeKind::I64 => Some((i128::from(i64::MIN), i128::from(i64::MAX))),
        TypeKind::U8 => Some((0, i128::from(u8::MAX))),
        TypeKind::U32 => Some((0, i128::from(u32::MAX))),
        TypeKind::U64 => Some((0, i128::from(u64::MAX))),
        TypeKind::Usize => Some((0, usize::MAX as i128)),
        TypeKind::Refined { var, base, pred } => {
            let b = type_bounds(base, int_width)?;
            Some(refine_bound_from_pred(var, pred, b))
        }
        _ => None,
    }
}

/// Computes a sound closed mathematical `i128` interval for an integer expression using
/// checked `i128` arithmetic (returns `None` on any uncertainty or `i128` overflow).
fn expr_bounds(
    expr: &Expr,
    env: &BTreeMap<String, VarInfo>,
    int_width: IntWidth,
) -> Option<(i128, i128)> {
    match expr {
        Expr::Int(k, _) => Some((*k, *k)),
        Expr::Unary {
            op: UnOp::Neg,
            operand,
            ..
        } => {
            let (lo, hi) = expr_bounds(operand, env, int_width)?;
            Some((hi.checked_neg()?, lo.checked_neg()?))
        }
        Expr::Var(name, _) => {
            let info = env.get(name)?;
            info.bounds.or_else(|| {
                let (lo, hi, _) = lowered_int_range(&info.ty, int_width)?;
                let lo = if info.is_nonneg { lo.max(0) } else { lo };
                Some((lo, hi))
            })
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let (l_lo, l_hi) = expr_bounds(lhs, env, int_width)?;
            let (r_lo, r_hi) = expr_bounds(rhs, env, int_width)?;
            match op {
                BinOp::Add => Some((l_lo.checked_add(r_lo)?, l_hi.checked_add(r_hi)?)),
                BinOp::Sub => Some((l_lo.checked_sub(r_hi)?, l_hi.checked_sub(r_lo)?)),
                BinOp::Mul => {
                    let p1 = l_lo.checked_mul(r_lo)?;
                    let p2 = l_lo.checked_mul(r_hi)?;
                    let p3 = l_hi.checked_mul(r_lo)?;
                    let p4 = l_hi.checked_mul(r_hi)?;
                    Some((p1.min(p2).min(p3).min(p4), p1.max(p2).max(p3).max(p4)))
                }
                BinOp::Div if l_lo >= 0 && r_lo > 0 => Some((l_lo / r_hi, l_hi / r_lo)),
                BinOp::Rem if l_lo >= 0 && r_lo > 0 => Some((0, r_hi - 1)),
                BinOp::Shr if l_lo >= 0 && r_lo >= 0 && r_hi < 127 => {
                    Some((l_lo >> (r_hi as u32), l_hi >> (r_lo as u32)))
                }
                BinOp::Shl if l_lo >= 0 && r_lo >= 0 && r_hi < 63 => {
                    let lo = l_lo.checked_shl(r_lo as u32)?;
                    let hi = l_hi.checked_shl(r_hi as u32)?;
                    if hi >= lo { Some((lo, hi)) } else { None }
                }
                BinOp::BitAnd if l_lo >= 0 && r_lo >= 0 => Some((0, l_hi.min(r_hi))),
                _ => None,
            }
        }
        _ => None,
    }
}

fn narrow_env_from_cond(cond: &Expr, truth: bool, env: &mut BTreeMap<String, VarInfo>) {
    match cond {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } if truth => {
            narrow_env_from_cond(lhs, true, env);
            narrow_env_from_cond(rhs, true, env);
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } if !truth => {
            narrow_env_from_cond(lhs, false, env);
            narrow_env_from_cond(rhs, false, env);
        }
        Expr::Unary {
            op: UnOp::Not,
            operand,
            ..
        } => narrow_env_from_cond(operand, !truth, env),
        Expr::Binary { op, lhs, rhs, .. } => {
            if let Expr::Var(v, _) = lhs.as_ref()
                && let Some(k) = eval_const_int(rhs)
                && let Some(info) = env.get_mut(v)
                && let Some(cur) = info.bounds
                && let Some(next) = apply_var_cmp_bound(cur, *op, k, truth)
            {
                info.bounds = Some(next);
                if next.0 >= 0 {
                    info.is_nonneg = true;
                }
            } else if let Expr::Var(v, _) = rhs.as_ref()
                && let Some(k) = eval_const_int(lhs)
                && let Some(fop) = flip_cmp(*op)
                && let Some(info) = env.get_mut(v)
                && let Some(cur) = info.bounds
                && let Some(next) = apply_var_cmp_bound(cur, fop, k, truth)
            {
                info.bounds = Some(next);
                if next.0 >= 0 {
                    info.is_nonneg = true;
                }
            }
        }
        _ => {}
    }
}

fn widen_mutated_in_block(block: &Block, env: &mut BTreeMap<String, VarInfo>) {
    let names: Vec<String> = env.keys().cloned().collect();
    for name in names {
        if block_mutates_var(block, &name)
            && let Some(info) = env.get_mut(&name)
        {
            info.bounds = info.decl_bounds;
            info.is_nonneg = info.is_nat_typed || info.ty.is_unsigned_int();
        }
    }
}

fn block_always_exits(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Return { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => return true,
            Stmt::If {
                then_block,
                else_block: Some(eb),
                ..
            } if block_always_exits(then_block) && block_always_exits(eb) => return true,
            Stmt::Defer { body, .. } if block_always_exits(body) => return true,
            _ => {}
        }
    }
    false
}

fn type_is_nonneg(ty: &TypeExpr) -> bool {
    match &ty.kind {
        TypeKind::Nat | TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::Usize => true,
        TypeKind::Refined { base, .. } => type_is_nonneg(base),
        _ => false,
    }
}

fn expr_is_nonneg(expr: &Expr, env: &BTreeMap<String, VarInfo>) -> bool {
    match expr {
        Expr::Int(n, _) => *n >= 0,
        Expr::Var(name, _) => env
            .get(name)
            .is_some_and(|i| i.is_nonneg || i.ty.is_unsigned_int()),
        Expr::Binary {
            op: BinOp::Add | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shr | BinOp::BitAnd,
            lhs,
            rhs,
            ..
        } => expr_is_nonneg(lhs, env) && expr_is_nonneg(rhs, env),
        _ => false,
    }
}

fn block_mutates_or_rebinds_var(block: &Block, var: &str) -> bool {
    if block_mutates_var(block, var) {
        return true;
    }
    for stmt in &block.stmts {
        let hit = match stmt {
            Stmt::Let { name, .. } => name == var,
            Stmt::LetTuple { bindings, .. } => bindings.iter().any(|b| b.name == var),
            Stmt::For {
                var: lv, body, ..
            } => lv == var || block_mutates_or_rebinds_var(body, var),
            Stmt::While { body, .. } | Stmt::Loop { body, .. } | Stmt::Defer { body, .. } => {
                block_mutates_or_rebinds_var(body, var)
            }
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                block_mutates_or_rebinds_var(then_block, var)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| block_mutates_or_rebinds_var(eb, var))
            }
            _ => false,
        };
        if hit {
            return true;
        }
    }
    false
}

fn expr_mentions_var(expr: &Expr, var: &str) -> bool {
    let mut reads = LiveSet::new();
    add_expr_reads(expr, &mut reads);
    is_var_live(&reads, var)
}

fn expr_calls_fn(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            callee == target || args.iter().any(|a| expr_calls_fn(a, target))
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_calls_fn(receiver, target) || args.iter().any(|a| expr_calls_fn(a, target))
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => expr_calls_fn(operand, target),
        Expr::Binary { lhs, rhs, .. } => expr_calls_fn(lhs, target) || expr_calls_fn(rhs, target),
        Expr::Index { base, index, .. } => {
            expr_calls_fn(base, target) || expr_calls_fn(index, target)
        }
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) | Expr::Perform { args: elems, .. } => {
            elems.iter().any(|e| expr_calls_fn(e, target))
        }
        Expr::StructLit { fields, base, .. } => {
            base.as_deref().is_some_and(|b| expr_calls_fn(b, target))
                || fields.iter().any(|(_, v)| expr_calls_fn(v, target))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_calls_fn(scrutinee, target)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(|g| expr_calls_fn(g, target))
                        || expr_calls_fn(&a.body, target)
                })
        }
        Expr::Region { body, .. } | Expr::Block(body) => block_calls_fn(body, target),
        Expr::Provide { clauses, body, .. } => {
            clauses.iter().any(|c| block_calls_fn(&c.body, target)) || block_calls_fn(body, target)
        }
        _ => false,
    }
}

fn block_calls_fn(block: &Block, target: &str) -> bool {
    for stmt in &block.stmts {
        let hit = match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => expr_calls_fn(value, target),
            Stmt::IndexAssign { index, value, .. } => {
                expr_calls_fn(index, target) || expr_calls_fn(value, target)
            }
            Stmt::For {
                start, end, body, ..
            } => {
                expr_calls_fn(start, target)
                    || expr_calls_fn(end, target)
                    || block_calls_fn(body, target)
            }
            Stmt::While { cond, body, .. } => {
                expr_calls_fn(cond, target) || block_calls_fn(body, target)
            }
            Stmt::Loop { body, .. } => block_calls_fn(body, target),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                expr_calls_fn(cond, target)
                    || block_calls_fn(then_block, target)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| block_calls_fn(eb, target))
            }
            Stmt::Defer { cleanup, body, .. } => {
                expr_calls_fn(cleanup, target) || block_calls_fn(body, target)
            }
            _ => false,
        };
        if hit {
            return true;
        }
    }
    block
        .tail_expr
        .as_ref()
        .is_some_and(|t| expr_calls_fn(t, target))
}

fn expr_reads_array_as_slice(
    expr: &Expr,
    var: &str,
    fn_sigs: &BTreeMap<String, FnSig>,
) -> bool {
    if !expr_mentions_var(expr, var) {
        return true;
    }
    match expr {
        Expr::Index { base, index, .. } => {
            let base_ok = matches!(base.as_ref(), Expr::Var(v, _) if v == var)
                || expr_reads_array_as_slice(base, var, fn_sigs);
            base_ok && expr_reads_array_as_slice(index, var, fn_sigs)
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } if matches!(method.as_str(), "len" | "get") => {
            let recv_ok = matches!(receiver.as_ref(), Expr::Var(v, _) if v == var)
                || expr_reads_array_as_slice(receiver, var, fn_sigs);
            recv_ok
                && args
                    .iter()
                    .all(|a| expr_reads_array_as_slice(a, var, fn_sigs))
        }
        Expr::Call { callee, args, .. } => {
            if (callee == "vec_len" && args.len() == 1)
                || (callee == "vec_get" && args.len() == 2)
            {
                let first_ok = matches!(&args[0], Expr::Var(v, _) if v == var)
                    || expr_reads_array_as_slice(&args[0], var, fn_sigs);
                return first_ok
                    && args[1..]
                        .iter()
                        .all(|a| expr_reads_array_as_slice(a, var, fn_sigs));
            }
            let Some(sig) = fn_sigs.get(callee) else {
                return false;
            };
            args.iter().enumerate().all(|(i, a)| {
                if matches!(a, Expr::Var(v, _) if v == var) {
                    sig.params
                        .get(i)
                        .is_some_and(|(_, _, pm)| matches!(pm, ParamPassMode::Borrowed))
                } else {
                    expr_reads_array_as_slice(a, var, fn_sigs)
                }
            })
        }
        Expr::Unary { operand, .. } => expr_reads_array_as_slice(operand, var, fn_sigs),
        Expr::Binary { lhs, rhs, .. } => {
            expr_reads_array_as_slice(lhs, var, fn_sigs)
                && expr_reads_array_as_slice(rhs, var, fn_sigs)
        }
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) => elems
            .iter()
            .all(|e| expr_reads_array_as_slice(e, var, fn_sigs)),
        Expr::StructLit { fields, base, .. } => {
            base.as_deref()
                .is_none_or(|b| expr_reads_array_as_slice(b, var, fn_sigs))
                && fields
                    .iter()
                    .all(|(_, v)| expr_reads_array_as_slice(v, var, fn_sigs))
        }
        _ => false,
    }
}

fn is_inplace_passthrough_call(
    expr: &Expr,
    var: &str,
    inplace_map: &BTreeMap<String, InplaceArrayInfo>,
    fn_sigs: &BTreeMap<String, FnSig>,
) -> bool {
    let Expr::Call { callee, args, .. } = expr else {
        return false;
    };
    let Some(info) = inplace_map.get(callee) else {
        return false;
    };
    if !matches!(args.get(info.param_idx), Some(Expr::Var(v, _)) if v == var) {
        return false;
    }
    args.iter().enumerate().all(|(j, a)| {
        j == info.param_idx
            || (!expr_mentions_var(a, var) && expr_reads_array_as_slice(a, var, fn_sigs))
    })
}

fn is_inplace_self_assign_rhs(
    rhs: &Expr,
    var: &str,
    inplace_map: &BTreeMap<String, InplaceArrayInfo>,
    fn_sigs: &BTreeMap<String, FnSig>,
) -> bool {
    if let Expr::MethodCall {
        receiver,
        method,
        args,
        ..
    } = rhs
        && method == "set_inplace"
        && args.len() == 2
        && matches!(receiver.as_ref(), Expr::Var(v, _) if v == var)
    {
        return args
            .iter()
            .all(|a| expr_reads_array_as_slice(a, var, fn_sigs));
    }
    if let Expr::Call { callee, args, .. } = rhs
        && callee == "vec_set"
        && args.len() == 3
        && matches!(&args[0], Expr::Var(v, _) if v == var)
    {
        return args[1..]
            .iter()
            .all(|a| expr_reads_array_as_slice(a, var, fn_sigs));
    }
    is_inplace_passthrough_call(rhs, var, inplace_map, fn_sigs)
}

fn block_preserves_inplace_param(
    block: &Block,
    var: &str,
    inplace_map: &BTreeMap<String, InplaceArrayInfo>,
    fn_sigs: &BTreeMap<String, FnSig>,
    is_fn_tail: bool,
) -> bool {
    let last_idx = block.stmts.len().saturating_sub(1);
    for (idx, stmt) in block.stmts.iter().enumerate() {
        let stmt_is_tail = is_fn_tail && block.tail_expr.is_none() && idx == last_idx;
        let ok = match stmt {
            Stmt::ObsBlock { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => true,
            Stmt::Let { name, value, .. } => {
                name != var && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::LetTuple { bindings, value, .. } => {
                bindings.iter().all(|b| b.name != var)
                    && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::Assign { name, value, .. } => {
                if name == var {
                    is_inplace_self_assign_rhs(value, var, inplace_map, fn_sigs)
                } else {
                    expr_reads_array_as_slice(value, var, fn_sigs)
                }
            }
            Stmt::IndexAssign { index, value, .. } => {
                expr_reads_array_as_slice(index, var, fn_sigs)
                    && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::FieldAssign { target, value, .. } => {
                target != var && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::Return { value, .. } => {
                matches!(value, Expr::Var(v, _) if v == var)
                    || is_inplace_passthrough_call(value, var, inplace_map, fn_sigs)
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                expr_reads_array_as_slice(cond, var, fn_sigs)
                    && block_preserves_inplace_param(
                        then_block,
                        var,
                        inplace_map,
                        fn_sigs,
                        stmt_is_tail,
                    )
                    && else_block.as_ref().is_none_or(|eb| {
                        block_preserves_inplace_param(eb, var, inplace_map, fn_sigs, stmt_is_tail)
                    })
            }
            Stmt::For {
                var: lv,
                start,
                end,
                body,
                ..
            } => {
                lv != var
                    && expr_reads_array_as_slice(start, var, fn_sigs)
                    && expr_reads_array_as_slice(end, var, fn_sigs)
                    && block_preserves_inplace_param(body, var, inplace_map, fn_sigs, false)
            }
            Stmt::While { cond, body, .. } => {
                expr_reads_array_as_slice(cond, var, fn_sigs)
                    && block_preserves_inplace_param(body, var, inplace_map, fn_sigs, false)
            }
            Stmt::Loop { body, .. } => {
                block_preserves_inplace_param(body, var, inplace_map, fn_sigs, false)
            }
            Stmt::Defer { .. } => false,
            Stmt::Expr { expr, .. } => expr_reads_array_as_slice(expr, var, fn_sigs),
        };
        if !ok {
            return false;
        }
    }
    if let Some(tail) = &block.tail_expr {
        if is_fn_tail {
            matches!(tail.as_ref(), Expr::Var(v, _) if v == var)
                || is_inplace_passthrough_call(tail, var, inplace_map, fn_sigs)
        } else {
            expr_reads_array_as_slice(tail, var, fn_sigs)
        }
    } else {
        true
    }
}

fn compute_inplace_array_fns(
    fns: &[&FnDecl],
    fn_sigs: &BTreeMap<String, FnSig>,
) -> BTreeMap<String, InplaceArrayInfo> {
    let mut candidates: BTreeMap<String, InplaceArrayInfo> = BTreeMap::new();
    for f in fns {
        let Some(sig) = fn_sigs.get(&f.name) else {
            continue;
        };
        if sig.can_abort || sig.multishot_effect.is_some() {
            continue;
        }
        let LoweredTy::Array(ref ret_elem) = sig.ret_ty else {
            continue;
        };
        // Find unique pass-through Array parameter matching the return type.
        let mut chosen: Option<InplaceArrayInfo> = None;
        for (i, (ast_p, (pname, pty, pass))) in
            f.params.iter().zip(sig.params.iter()).enumerate()
        {
            let is_unique = ast_p.mode.uniqueness == Uniqueness::Unique
                || ast_p.ty.mode.uniqueness == Uniqueness::Unique;
            if !is_unique || pty != &sig.ret_ty || !matches!(pass, ParamPassMode::Owned { .. }) {
                continue;
            }
            let (body_var, skip_first_stmt) = if let Some(Stmt::Let {
                name: local,
                mutable: true,
                value: Expr::Var(param_ref, _),
                ..
            }) = f.body.stmts.first()
                && param_ref == pname
                && !sig
                    .params
                    .iter()
                    .enumerate()
                    .any(|(j, (pn, _, _))| j != i && pn == local)
            {
                let rest = Block {
                    stmts: f.body.stmts[1..].to_vec(),
                    tail_expr: f.body.tail_expr.clone(),
                    span: f.body.span,
                };
                let rest_live = liveness_block(&rest, &LiveSet::new());
                if !is_var_live(&rest_live, param_ref) {
                    (local.clone(), true)
                } else {
                    (pname.clone(), false)
                }
            } else {
                (pname.clone(), false)
            };
            chosen = Some(InplaceArrayInfo {
                param_idx: i,
                param_name: pname.clone(),
                body_var,
                skip_first_stmt,
                elem_ty: (**ret_elem).clone(),
            });
            break;
        }
        if let Some(info) = chosen {
            candidates.insert(f.name.clone(), info);
        }
    }

    // Greatest fixed-point pruning: keep only functions whose bodies preserve the unique array
    // purely in-place across every branch, return, and callee.
    loop {
        let mut to_remove = Vec::new();
        for f in fns {
            let Some(info) = candidates.get(&f.name) else {
                continue;
            };
            let body = if info.skip_first_stmt {
                Block {
                    stmts: f.body.stmts[1..].to_vec(),
                    tail_expr: f.body.tail_expr.clone(),
                    span: f.body.span,
                }
            } else {
                f.body.clone()
            };
            if !block_preserves_inplace_param(&body, &info.body_var, &candidates, fn_sigs, true) {
                to_remove.push(f.name.clone());
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for name in to_remove {
            candidates.remove(&name);
        }
    }
    candidates
}

fn block_var_is_local_slice(
    block: &Block,
    var: &str,
    inplace_fns: &BTreeMap<String, InplaceArrayInfo>,
    fn_sigs: &BTreeMap<String, FnSig>,
) -> bool {
    for stmt in &block.stmts {
        let ok = match stmt {
            Stmt::ObsBlock { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => true,
            Stmt::Let { name, value, .. } => {
                name != var && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::LetTuple { bindings, value, .. } => {
                bindings.iter().all(|b| b.name != var)
                    && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::Assign { name, value, .. } => {
                if name == var {
                    is_inplace_self_assign_rhs(value, var, inplace_fns, fn_sigs)
                } else {
                    expr_reads_array_as_slice(value, var, fn_sigs)
                }
            }
            Stmt::IndexAssign { index, value, .. } => {
                expr_reads_array_as_slice(index, var, fn_sigs)
                    && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::FieldAssign { target, value, .. } => {
                target != var && expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::Return { value, .. } | Stmt::Expr { expr: value, .. } => {
                expr_reads_array_as_slice(value, var, fn_sigs)
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                expr_reads_array_as_slice(cond, var, fn_sigs)
                    && block_var_is_local_slice(then_block, var, inplace_fns, fn_sigs)
                    && else_block
                        .as_ref()
                        .is_none_or(|eb| block_var_is_local_slice(eb, var, inplace_fns, fn_sigs))
            }
            Stmt::For {
                var: lv,
                start,
                end,
                body,
                ..
            } => {
                lv != var
                    && expr_reads_array_as_slice(start, var, fn_sigs)
                    && expr_reads_array_as_slice(end, var, fn_sigs)
                    && block_var_is_local_slice(body, var, inplace_fns, fn_sigs)
            }
            Stmt::While { cond, body, .. } => {
                expr_reads_array_as_slice(cond, var, fn_sigs)
                    && block_var_is_local_slice(body, var, inplace_fns, fn_sigs)
            }
            Stmt::Loop { body, .. } => block_var_is_local_slice(body, var, inplace_fns, fn_sigs),
            Stmt::Defer { .. } => false,
        };
        if !ok {
            return false;
        }
    }
    block
        .tail_expr
        .as_ref()
        .is_none_or(|t| expr_reads_array_as_slice(t, var, fn_sigs))
}

fn is_copy_lowered_ty(ty: &LoweredTy, copy_structs: &BTreeSet<String>) -> bool {
    match ty {
        LoweredTy::Struct(name, args) => args.is_empty() && copy_structs.contains(name),
        LoweredTy::Tuple(elems) => elems.iter().all(|e| is_copy_lowered_ty(e, copy_structs)),
        other => other.is_copy(),
    }
}

fn compute_copy_structs(
    structs: &BTreeMap<String, &StructDecl>,
    enums: &BTreeMap<String, &EnumDecl>,
) -> BTreeSet<String> {
    let empty_tps = BTreeSet::new();
    let mut copy_set = BTreeSet::new();
    loop {
        let mut changed = false;
        for (name, st) in structs {
            if copy_set.contains(name) || !st.type_params.is_empty() {
                continue;
            }
            let all_copy = st.fields.iter().all(|f| {
                let fty = lower_type_expr(&f.ty, structs, enums, &empty_tps);
                !matches!(fty, LoweredTy::Unknown) && is_copy_lowered_ty(&fty, &copy_set)
            });
            if all_copy {
                copy_set.insert(name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    copy_set
}

fn compute_reuse_slab_fns(
    fns: &[&FnDecl],
    fn_sigs: &BTreeMap<String, FnSig>,
    inplace_fns: &BTreeMap<String, InplaceArrayInfo>,
    copy_structs: &BTreeSet<String>,
    structs: &BTreeMap<String, &StructDecl>,
    enums: &BTreeMap<String, &EnumDecl>,
) -> BTreeMap<String, ReuseSlabInfo> {
    let mut out = BTreeMap::new();
    let empty_tps = BTreeSet::new();
    for f in fns {
        let Some(sig) = fn_sigs.get(&f.name) else {
            continue;
        };
        if sig.can_abort
            || sig.multishot_effect.is_some()
            || !f.type_params.is_empty()
            || inplace_fns.contains_key(&f.name)
            || block_calls_fn(&f.body, &f.name)
        {
            continue;
        }
        for (stmt_idx, stmt) in f.body.stmts.iter().enumerate() {
            let Stmt::Let {
                name,
                mode,
                ty,
                value: Expr::Call { callee, args, .. },
                ..
            } = stmt
            else {
                continue;
            };
            if callee != "Array::fill" || args.len() != 2 {
                continue;
            }
            let is_unique = mode.uniqueness == Uniqueness::Unique
                || ty
                    .as_ref()
                    .is_some_and(|t| t.mode.uniqueness == Uniqueness::Unique);
            if !is_unique {
                continue;
            }
            let elem_ty = match ty
                .as_ref()
                .map(|t| lower_type_expr(t, structs, enums, &empty_tps))
            {
                Some(LoweredTy::Array(et)) => *et,
                _ => continue,
            };
            if !is_copy_lowered_ty(&elem_ty, copy_structs) {
                continue;
            }
            let post_block = Block {
                stmts: f.body.stmts[stmt_idx + 1..].to_vec(),
                tail_expr: f.body.tail_expr.clone(),
                span: f.body.span,
            };
            if block_var_is_local_slice(&post_block, name, inplace_fns, fn_sigs) {
                out.insert(
                    f.name.clone(),
                    ReuseSlabInfo {
                        stmt_idx,
                        var_name: name.clone(),
                        elem_ty,
                    },
                );
                break;
            }
        }
    }
    // Only emit Perceus reuse-slab variants for functions actually called inside a loop or
    // multiple times by another function (avoids unnecessary helper wrappers on top-level entries).
    let mut actually_reused = BTreeSet::new();
    for caller in fns {
        let mut counts: BTreeMap<String, (usize, bool)> = BTreeMap::new();
        collect_reuse_callee_uses_block(&caller.body, &out, false, false, &mut counts);
        for (callee, (count, in_loop)) in counts {
            if callee != caller.name && (in_loop || count >= 2) {
                actually_reused.insert(callee);
            }
        }
    }
    out.retain(|name, _| actually_reused.contains(name));
    out
}

fn collect_reuse_callee_uses_expr(
    expr: &Expr,
    reuse_fns: &BTreeMap<String, ReuseSlabInfo>,
    in_loop: bool,
    in_closure: bool,
    out: &mut BTreeMap<String, (usize, bool)>,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if !in_closure
                && reuse_fns.contains_key(callee)
                && !args.iter().any(|a| expr_calls_fn(a, callee))
            {
                let entry = out.entry(callee.clone()).or_insert((0, false));
                entry.0 += 1;
                entry.1 |= in_loop;
            }
            for a in args {
                collect_reuse_callee_uses_expr(a, reuse_fns, in_loop, in_closure, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_reuse_callee_uses_expr(receiver, reuse_fns, in_loop, in_closure, out);
            for a in args {
                collect_reuse_callee_uses_expr(a, reuse_fns, in_loop, in_closure, out);
            }
        }
        Expr::Unary { operand, .. } | Expr::Field { base: operand, .. } => {
            collect_reuse_callee_uses_expr(operand, reuse_fns, in_loop, in_closure, out);
        }
        Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => {
            collect_reuse_callee_uses_expr(operand, reuse_fns, in_loop, true, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_reuse_callee_uses_expr(lhs, reuse_fns, in_loop, in_closure, out);
            collect_reuse_callee_uses_expr(rhs, reuse_fns, in_loop, in_closure, out);
        }
        Expr::Index { base, index, .. } => {
            collect_reuse_callee_uses_expr(base, reuse_fns, in_loop, in_closure, out);
            collect_reuse_callee_uses_expr(index, reuse_fns, in_loop, in_closure, out);
        }
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) | Expr::Perform { args: elems, .. } => {
            for e in elems {
                collect_reuse_callee_uses_expr(e, reuse_fns, in_loop, in_closure, out);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_reuse_callee_uses_expr(b, reuse_fns, in_loop, in_closure, out);
            }
            for (_, v) in fields {
                collect_reuse_callee_uses_expr(v, reuse_fns, in_loop, in_closure, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_reuse_callee_uses_expr(scrutinee, reuse_fns, in_loop, in_closure, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_reuse_callee_uses_expr(g, reuse_fns, in_loop, in_closure, out);
                }
                collect_reuse_callee_uses_expr(&a.body, reuse_fns, in_loop, in_closure, out);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            collect_reuse_callee_uses_block(body, reuse_fns, in_loop, in_closure, out);
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                collect_reuse_callee_uses_block(&c.body, reuse_fns, in_loop, true, out);
            }
            collect_reuse_callee_uses_block(body, reuse_fns, in_loop, in_closure, out);
        }
        _ => {}
    }
}

fn collect_reuse_callee_uses_block(
    block: &Block,
    reuse_fns: &BTreeMap<String, ReuseSlabInfo>,
    in_loop: bool,
    in_closure: bool,
    out: &mut BTreeMap<String, (usize, bool)>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => {
                collect_reuse_callee_uses_expr(value, reuse_fns, in_loop, in_closure, out);
            }
            Stmt::IndexAssign { index, value, .. } => {
                collect_reuse_callee_uses_expr(index, reuse_fns, in_loop, in_closure, out);
                collect_reuse_callee_uses_expr(value, reuse_fns, in_loop, in_closure, out);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_reuse_callee_uses_expr(start, reuse_fns, in_loop, in_closure, out);
                collect_reuse_callee_uses_expr(end, reuse_fns, in_loop, in_closure, out);
                collect_reuse_callee_uses_block(body, reuse_fns, true, in_closure, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_reuse_callee_uses_expr(cond, reuse_fns, true, in_closure, out);
                collect_reuse_callee_uses_block(body, reuse_fns, true, in_closure, out);
            }
            Stmt::Loop { body, .. } => {
                collect_reuse_callee_uses_block(body, reuse_fns, true, in_closure, out);
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_reuse_callee_uses_expr(cond, reuse_fns, in_loop, in_closure, out);
                collect_reuse_callee_uses_block(then_block, reuse_fns, in_loop, in_closure, out);
                if let Some(eb) = else_block {
                    collect_reuse_callee_uses_block(eb, reuse_fns, in_loop, in_closure, out);
                }
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_reuse_callee_uses_expr(cleanup, reuse_fns, in_loop, in_closure, out);
                collect_reuse_callee_uses_block(body, reuse_fns, in_loop, in_closure, out);
            }
            _ => {}
        }
    }
    if let Some(t) = &block.tail_expr {
        collect_reuse_callee_uses_expr(t, reuse_fns, in_loop, in_closure, out);
    }
}

fn block_mutates_var(block: &Block, var: &str) -> bool {
    for stmt in &block.stmts {
        let hit = match stmt {
            Stmt::Assign { name, value, .. } => name == var || expr_mutates_var(value, var),
            Stmt::IndexAssign { target, value, .. } => {
                target == var || expr_mutates_var(value, var)
            }
            Stmt::FieldAssign { target, value, .. } => {
                target == var || expr_mutates_var(value, var)
            }
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => expr_mutates_var(value, var),
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                block_mutates_var(then_block, var)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| block_mutates_var(eb, var))
            }
            Stmt::For { body, .. }
            | Stmt::While { body, .. }
            | Stmt::Loop { body, .. }
            | Stmt::Defer { body, .. } => block_mutates_var(body, var),
            _ => false,
        };
        if hit {
            return true;
        }
    }
    block
        .tail_expr
        .as_deref()
        .is_some_and(|e| expr_mutates_var(e, var))
}

fn expr_mutates_var(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Region { body, .. } | Expr::Block(body) => block_mutates_var(body, var),
        Expr::Provide { clauses, body, .. } => {
            clauses
                .iter()
                .any(|c| !c.params.iter().any(|p| p.name == var) && block_mutates_var(&c.body, var))
                || block_mutates_var(body, var)
        }
        Expr::Match { arms, .. } => arms.iter().any(|a| expr_mutates_var(&a.body, var)),
        _ => false,
    }
}

fn block_needs_owned(
    block: &Block,
    tracked: &BTreeSet<String>,
    owned: &BTreeMap<(String, usize), bool>,
    tail_is_returned: bool,
) -> bool {
    let mut active = tracked.clone();
    for stmt in &block.stmts {
        match stmt {
            Stmt::ObsBlock { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
            Stmt::Let {
                name,
                mutable,
                value,
                ..
            } => {
                let is_borrow = matches!(
                    value,
                    Expr::MethodCall { method, .. } if method == "borrow"
                );
                if !is_borrow {
                    if expr_needs_owned(value, &active, owned, true) {
                        return true;
                    }
                } else if *mutable && expr_mentions_any(value, &active) {
                    return true;
                }
                // Shadowing kills tracking of the outer name inside this block.
                active.remove(name);
            }
            Stmt::LetTuple {
                bindings, value, ..
            } => {
                if expr_needs_owned(value, &active, owned, true) {
                    return true;
                }
                for b in bindings {
                    active.remove(&b.name);
                }
            }
            Stmt::Assign { name, value, .. } => {
                if active.contains(name) || expr_needs_owned(value, &active, owned, true) {
                    return true;
                }
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                if active.contains(target)
                    || expr_needs_owned(index, &active, owned, false)
                    || expr_needs_owned(value, &active, owned, true)
                {
                    return true;
                }
            }
            Stmt::FieldAssign { target, value, .. } => {
                if active.contains(target) || expr_needs_owned(value, &active, owned, true) {
                    return true;
                }
            }
            Stmt::Return { value, .. } => {
                if expr_needs_owned(value, &active, owned, true) {
                    return true;
                }
            }
            Stmt::Defer { cleanup, body, .. } => {
                if expr_needs_owned(cleanup, &active, owned, false)
                    || block_needs_owned(body, &active, owned, false)
                {
                    return true;
                }
            }
            Stmt::For {
                var,
                start,
                end,
                body,
                ..
            } => {
                if expr_needs_owned(start, &active, owned, false)
                    || expr_needs_owned(end, &active, owned, false)
                {
                    return true;
                }
                let mut inner = active.clone();
                inner.remove(var);
                if block_needs_owned(body, &inner, owned, false) {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_needs_owned(cond, &active, owned, false)
                    || block_needs_owned(body, &active, owned, false)
                {
                    return true;
                }
            }
            Stmt::Loop { body, .. } => {
                if block_needs_owned(body, &active, owned, false) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                if expr_needs_owned(cond, &active, owned, false)
                    || block_needs_owned(then_block, &active, owned, false)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| block_needs_owned(eb, &active, owned, false))
                {
                    return true;
                }
            }
            Stmt::Expr { expr, .. } => {
                if expr_needs_owned(expr, &active, owned, false) {
                    return true;
                }
            }
        }
    }
    if let Some(tail) = &block.tail_expr {
        return expr_needs_owned(tail, &active, owned, tail_is_returned);
    }
    false
}

fn expr_needs_owned(
    expr: &Expr,
    tracked: &BTreeSet<String>,
    owned: &BTreeMap<(String, usize), bool>,
    in_owned_pos: bool,
) -> bool {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. }
        | Expr::DefEq { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. } => false,
        Expr::Var(name, _) => in_owned_pos && tracked.contains(name),
        Expr::Unary { operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => expr_needs_owned(operand, tracked, owned, false),
        Expr::Binary { lhs, rhs, .. } => {
            expr_needs_owned(lhs, tracked, owned, false)
                || expr_needs_owned(rhs, tracked, owned, false)
        }
        Expr::Index { base, index, .. } => {
            expr_needs_owned(base, tracked, owned, false)
                || expr_needs_owned(index, tracked, owned, false)
        }
        Expr::Field { base, .. } => {
            if in_owned_pos && matches!(base.as_ref(), Expr::Var(v, _) if tracked.contains(v)) {
                return true;
            }
            expr_needs_owned(base, tracked, owned, false)
        }
        Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) => elems
            .iter()
            .any(|e| expr_needs_owned(e, tracked, owned, true)),
        Expr::StructLit { fields, base, .. } => {
            base.as_deref()
                .is_some_and(|b| expr_needs_owned(b, tracked, owned, true))
                || fields
                    .iter()
                    .any(|(_, v)| expr_needs_owned(v, tracked, owned, true))
        }
        Expr::Call { callee, args, .. } => {
            if callee == "Array::clone"
                || matches!(
                    callee.as_str(),
                    "print_str"
                        | "print_int"
                        | "print_float"
                        | "sqrt_f64"
                        | "abs_f64"
                        | "int_to_float"
                        | "float_to_int"
                        | "read_file"
                        | "write_file"
                        | "str_len"
                        | "str_byte_at"
                        | "str_slice"
                        | "str_concat"
                        | "str_eq"
                        | "vec_new"
                        | "vec_len"
                        | "vec_get"
                )
            {
                return args
                    .iter()
                    .any(|a| expr_needs_owned(a, tracked, owned, false));
            }
            if matches!(callee.as_str(), "vec_push" | "vec_pop" | "vec_set" | "resume") {
                return args
                    .iter()
                    .any(|a| expr_needs_owned(a, tracked, owned, true));
            }
            if callee == "Array::fill" && args.len() == 2 {
                return expr_needs_owned(&args[0], tracked, owned, false)
                    || expr_needs_owned(&args[1], tracked, owned, true);
            }
            if matches!(
                callee.as_str(),
                "carry_split" | "carry_split_signed" | "declassify_ct"
            ) {
                return args
                    .iter()
                    .any(|a| expr_needs_owned(a, tracked, owned, in_owned_pos));
            }
            if callee.contains("::") {
                // Enum constructor takes ownership of payload fields.
                return args
                    .iter()
                    .any(|a| expr_needs_owned(a, tracked, owned, true));
            }
            for (i, arg) in args.iter().enumerate() {
                let param_is_owned = owned
                    .get(&(callee.clone(), i))
                    .copied()
                    .unwrap_or(false);
                if expr_needs_owned(arg, tracked, owned, param_is_owned) {
                    return true;
                }
            }
            false
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => match method.as_str() {
            "set_inplace" => {
                expr_needs_owned(receiver, tracked, owned, true)
                    || args
                        .iter()
                        .enumerate()
                        .any(|(i, a)| expr_needs_owned(a, tracked, owned, i == 1))
            }
            "len" | "get" | "borrow" => {
                expr_needs_owned(receiver, tracked, owned, false)
                    || args
                        .iter()
                        .any(|a| expr_needs_owned(a, tracked, owned, false))
            }
            _ => {
                expr_needs_owned(receiver, tracked, owned, true)
                    || args
                        .iter()
                        .any(|a| expr_needs_owned(a, tracked, owned, true))
            }
        },
        Expr::Match {
            scrutinee, arms, ..
        } => {
            // Matching on a tracked variable (or tuple containing a tracked variable)
            // does NOT itself require ownership unless a destructured sub-binding escapes
            // into an owned position in an arm body!
            let scrut_mentions = expr_mentions_any(scrutinee, tracked);
            if !matches!(scrutinee.as_ref(), Expr::Var(_, _) | Expr::Tuple(_, _))
                && expr_needs_owned(scrutinee, tracked, owned, false)
            {
                return true;
            }
            for arm in arms {
                let mut bound = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut bound);
                let mut arm_tracked = tracked.clone();
                if scrut_mentions {
                    // Any pattern variable bound while matching a tracked value inherits tracking.
                    arm_tracked.extend(bound);
                } else {
                    for b in &bound {
                        arm_tracked.remove(b);
                    }
                }
                if arm
                    .guard
                    .as_ref()
                    .is_some_and(|g| expr_needs_owned(g, &arm_tracked, owned, false))
                {
                    return true;
                }
                if expr_needs_owned(&arm.body, &arm_tracked, owned, in_owned_pos) {
                    return true;
                }
            }
            false
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            block_needs_owned(body, tracked, owned, in_owned_pos)
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                let mut c_tracked = tracked.clone();
                for p in &c.params {
                    c_tracked.remove(&p.name);
                }
                if block_needs_owned(&c.body, &c_tracked, owned, true) {
                    return true;
                }
            }
            block_needs_owned(body, tracked, owned, in_owned_pos)
        }
        Expr::Perform { args, .. } => args
            .iter()
            .any(|a| expr_needs_owned(a, tracked, owned, true)),
        Expr::Closure { params, body, .. } => {
            let mut inner = tracked.clone();
            for p in params {
                inner.remove(&p.name);
            }
            expr_needs_owned(body, &inner, owned, true)
        }
    }
}

fn expr_mentions_any(expr: &Expr, vars: &BTreeSet<String>) -> bool {
    let mut reads = LiveSet::new();
    add_expr_reads(expr, &mut reads);
    vars.iter().any(|v| is_var_live(&reads, v))
}

fn is_borrow_expr(expr: &Expr, env: &BTreeMap<String, VarInfo>) -> bool {
    match expr {
        Expr::MethodCall { method, .. } if method == "borrow" => true,
        Expr::Var(v, _) => env.get(v).is_some_and(|i| i.is_borrowed),
        _ => false,
    }
}

fn scan_builtin_helpers(fns: &[&FnDecl]) -> (bool, bool, bool) {
    let mut cs = false;
    let mut css = false;
    let mut many_lazy = false;
    for f in fns {
        for p in &f.params {
            if matches!(p.ty.kind, TypeKind::Lazy(_)) && p.mode.linearity != Linearity::Once {
                many_lazy = true;
            }
        }
        if matches!(f.ret_ty.kind, TypeKind::Lazy(_)) && f.ret_ty.mode.linearity != Linearity::Once
        {
            many_lazy = true;
        }
        scan_block_helpers(&f.body, &mut cs, &mut css, &mut many_lazy);
    }
    (cs, css, many_lazy)
}

fn scan_block_helpers(block: &Block, cs: &mut bool, css: &mut bool, many_lazy: &mut bool) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                mode, ty, value, ..
            } => {
                if let Expr::Lazy { body, .. } = value {
                    let is_once = mode.linearity == Linearity::Once
                        || ty
                            .as_ref()
                            .is_some_and(|t| t.mode.linearity == Linearity::Once);
                    if !is_once {
                        *many_lazy = true;
                    }
                    scan_expr_helpers(body, cs, css, many_lazy);
                } else {
                    scan_expr_helpers(value, cs, css, many_lazy);
                }
            }
            Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. } => scan_expr_helpers(value, cs, css, many_lazy),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                scan_expr_helpers(index, cs, css, many_lazy);
                scan_expr_helpers(value, cs, css, many_lazy);
            }
            Stmt::Defer { cleanup, body, .. } => {
                scan_expr_helpers(cleanup, cs, css, many_lazy);
                scan_block_helpers(body, cs, css, many_lazy);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                scan_expr_helpers(start, cs, css, many_lazy);
                scan_expr_helpers(end, cs, css, many_lazy);
                scan_block_helpers(body, cs, css, many_lazy);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_helpers(cond, cs, css, many_lazy);
                scan_block_helpers(body, cs, css, many_lazy);
            }
            Stmt::Loop { body, .. } => scan_block_helpers(body, cs, css, many_lazy),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                scan_expr_helpers(cond, cs, css, many_lazy);
                scan_block_helpers(then_block, cs, css, many_lazy);
                if let Some(eb) = else_block {
                    scan_block_helpers(eb, cs, css, many_lazy);
                }
            }
            Stmt::Expr { expr, .. } => scan_expr_helpers(expr, cs, css, many_lazy),
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        scan_expr_helpers(tail, cs, css, many_lazy);
    }
}

fn scan_expr_helpers(expr: &Expr, cs: &mut bool, css: &mut bool, many_lazy: &mut bool) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if callee == "carry_split" {
                *cs = true;
            } else if callee == "carry_split_signed" {
                *css = true;
            }
            for a in args {
                scan_expr_helpers(a, cs, css, many_lazy);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            scan_expr_helpers(lhs, cs, css, many_lazy);
            scan_expr_helpers(rhs, cs, css, many_lazy);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. } => scan_expr_helpers(operand, cs, css, many_lazy),
        Expr::Lazy { body, .. } => {
            *many_lazy = true;
            scan_expr_helpers(body, cs, css, many_lazy);
        }
        Expr::MethodCall { receiver, args, .. } => {
            scan_expr_helpers(receiver, cs, css, many_lazy);
            for a in args {
                scan_expr_helpers(a, cs, css, many_lazy);
            }
        }
        Expr::Index { base, index, .. } => {
            scan_expr_helpers(base, cs, css, many_lazy);
            scan_expr_helpers(index, cs, css, many_lazy);
        }
        Expr::Tuple(args, _) | Expr::ArrayLit(args, _) | Expr::Perform { args, .. } => {
            for a in args {
                scan_expr_helpers(a, cs, css, many_lazy);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                scan_expr_helpers(b, cs, css, many_lazy);
            }
            for (_, v) in fields {
                scan_expr_helpers(v, cs, css, many_lazy);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            scan_expr_helpers(scrutinee, cs, css, many_lazy);
            for a in arms {
                if let Some(g) = &a.guard {
                    scan_expr_helpers(g, cs, css, many_lazy);
                }
                scan_expr_helpers(&a.body, cs, css, many_lazy);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            scan_block_helpers(body, cs, css, many_lazy);
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                scan_block_helpers(&c.body, cs, css, many_lazy);
            }
            scan_block_helpers(body, cs, css, many_lazy);
        }
        _ => {}
    }
}

/// Returns true iff `expr` references any variable currently stored in a `LocalCell` (RefCell)
/// or borrowed ref, in which case a lazy closure should borrow (`||`) rather than `move ||`.
fn expr_captures_local_cell(expr: &Expr, env: &BTreeMap<String, VarInfo>) -> bool {
    let mut reads = LiveSet::new();
    add_expr_reads(expr, &mut reads);
    let mut written = BTreeSet::new();
    collect_written_vars_in_expr(expr, &BTreeSet::new(), &mut written);
    for v in &written {
        if let Some(info) = env.get(v)
            && matches!(info.capture, CaptureKind::LocalCell(_) | CaptureKind::SelfCell)
        {
            return true;
        }
    }
    for lp in &reads {
        let v = match lp {
            LivePlace::Whole(v) | LivePlace::Field(v, _) => v,
        };
        if let Some(info) = env.get(v)
            && (matches!(info.capture, CaptureKind::LocalCell(_) | CaptureKind::SelfCell)
                || info.is_borrowed)
        {
            return true;
        }
    }
    false
}

/// Collects outer mutable variable names that are mutated inside any `Expr::Lazy` or `Expr::Closure`
/// within `block`, so codegen promotes them to `std::cell::RefCell<T>` (`CaptureKind::LocalCell`).
fn collect_lazy_mutated_vars_block(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => collect_lazy_mutated_vars_expr(value, out),
            Stmt::IndexAssign { index, value, .. } => {
                collect_lazy_mutated_vars_expr(index, out);
                collect_lazy_mutated_vars_expr(value, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_lazy_mutated_vars_expr(cleanup, out);
                collect_lazy_mutated_vars_block(body, out);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_lazy_mutated_vars_expr(start, out);
                collect_lazy_mutated_vars_expr(end, out);
                collect_lazy_mutated_vars_block(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_lazy_mutated_vars_expr(cond, out);
                collect_lazy_mutated_vars_block(body, out);
            }
            Stmt::Loop { body, .. } => collect_lazy_mutated_vars_block(body, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_lazy_mutated_vars_expr(cond, out);
                collect_lazy_mutated_vars_block(then_block, out);
                if let Some(eb) = else_block {
                    collect_lazy_mutated_vars_block(eb, out);
                }
            }
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ObsBlock { .. }
            | Stmt::ProofBlock { .. } => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_lazy_mutated_vars_expr(tail, out);
    }
}

fn collect_lazy_mutated_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Lazy { body, .. } => {
            collect_written_vars_in_expr(body, &BTreeSet::new(), out);
        }
        Expr::Closure { params, body, .. } => {
            let bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
            collect_written_vars_in_expr(body, &bound, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_lazy_mutated_vars_expr(lhs, out);
            collect_lazy_mutated_vars_expr(rhs, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Thunk { body: operand, .. } => collect_lazy_mutated_vars_expr(operand, out),
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => {
            for a in args {
                collect_lazy_mutated_vars_expr(a, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_lazy_mutated_vars_expr(receiver, out);
            for a in args {
                collect_lazy_mutated_vars_expr(a, out);
            }
        }
        Expr::Index { base, index, .. } => {
            collect_lazy_mutated_vars_expr(base, out);
            collect_lazy_mutated_vars_expr(index, out);
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_lazy_mutated_vars_expr(b, out);
            }
            for (_, v) in fields {
                collect_lazy_mutated_vars_expr(v, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_lazy_mutated_vars_expr(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_lazy_mutated_vars_expr(g, out);
                }
                collect_lazy_mutated_vars_expr(&a.body, out);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => collect_lazy_mutated_vars_block(body, out),
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                collect_lazy_mutated_vars_block(&c.body, out);
            }
            collect_lazy_mutated_vars_block(body, out);
        }
        _ => {}
    }
}

fn collect_written_vars_in_block(
    block: &Block,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut inner = bound.clone();
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                collect_written_vars_in_expr(value, &inner, out);
                inner.insert(name.clone());
            }
            Stmt::LetTuple {
                bindings, value, ..
            } => {
                collect_written_vars_in_expr(value, &inner, out);
                for b in bindings {
                    if b.name != "_" {
                        inner.insert(b.name.clone());
                    }
                }
            }
            Stmt::Assign { name, value, .. } => {
                if !inner.contains(name) {
                    out.insert(name.clone());
                }
                collect_written_vars_in_expr(value, &inner, out);
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                if !inner.contains(target) {
                    out.insert(target.clone());
                }
                collect_written_vars_in_expr(index, &inner, out);
                collect_written_vars_in_expr(value, &inner, out);
            }
            Stmt::FieldAssign { target, value, .. } => {
                if !inner.contains(target) {
                    out.insert(target.clone());
                }
                collect_written_vars_in_expr(value, &inner, out);
            }
            Stmt::Return { value, .. } | Stmt::Expr { expr: value, .. } => {
                collect_written_vars_in_expr(value, &inner, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_written_vars_in_expr(cleanup, &inner, out);
                collect_written_vars_in_block(body, &inner, out);
            }
            Stmt::For {
                var,
                start,
                end,
                body,
                ..
            } => {
                collect_written_vars_in_expr(start, &inner, out);
                collect_written_vars_in_expr(end, &inner, out);
                let mut fb = inner.clone();
                fb.insert(var.clone());
                collect_written_vars_in_block(body, &fb, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_written_vars_in_expr(cond, &inner, out);
                collect_written_vars_in_block(body, &inner, out);
            }
            Stmt::Loop { body, .. } => collect_written_vars_in_block(body, &inner, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_written_vars_in_expr(cond, &inner, out);
                collect_written_vars_in_block(then_block, &inner, out);
                if let Some(eb) = else_block {
                    collect_written_vars_in_block(eb, &inner, out);
                }
            }
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ObsBlock { .. }
            | Stmt::ProofBlock { .. } => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_written_vars_in_expr(tail, &inner, out);
    }
}

fn collect_written_vars_in_expr(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Block(b) | Expr::Region { body: b, .. } => collect_written_vars_in_block(b, bound, out),
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                let mut cb = bound.clone();
                for p in &c.params {
                    cb.insert(p.name.clone());
                }
                collect_written_vars_in_block(&c.body, &cb, out);
            }
            collect_written_vars_in_block(body, bound, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_written_vars_in_expr(lhs, bound, out);
            collect_written_vars_in_expr(rhs, bound, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => collect_written_vars_in_expr(operand, bound, out),
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => {
            for a in args {
                collect_written_vars_in_expr(a, bound, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_written_vars_in_expr(receiver, bound, out);
            for a in args {
                collect_written_vars_in_expr(a, bound, out);
            }
        }
        Expr::Index { base, index, .. } => {
            collect_written_vars_in_expr(base, bound, out);
            collect_written_vars_in_expr(index, bound, out);
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_written_vars_in_expr(b, bound, out);
            }
            for (_, v) in fields {
                collect_written_vars_in_expr(v, bound, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_written_vars_in_expr(scrutinee, bound, out);
            for a in arms {
                let mut ab = bound.clone();
                collect_pattern_vars(&a.pattern, &mut ab);
                if let Some(g) = &a.guard {
                    collect_written_vars_in_expr(g, &ab, out);
                }
                collect_written_vars_in_expr(&a.body, &ab, out);
            }
        }
        Expr::Closure { params, body, .. } => {
            let mut cb = bound.clone();
            for p in params {
                cb.insert(p.name.clone());
            }
            collect_written_vars_in_expr(body, &cb, out);
        }
        _ => {}
    }
}

fn match_swap_idiom<'a>(
    s0: &'a Stmt,
    s1: &'a Stmt,
    s2: &'a Stmt,
) -> Option<(&'a str, &'a Expr, &'a Expr, &'a str)> {
    let Stmt::Let {
        name: tmp,
        mutable: false,
        value: Expr::Index {
            base: b0,
            index: i0,
            ..
        },
        ..
    } = s0
    else {
        return None;
    };
    let Expr::Var(arr0, _) = b0.as_ref() else {
        return None;
    };
    let Expr::Var(iv0, _) = i0.as_ref() else {
        return None;
    };

    let (arr1, i1, v1) = extract_index_write(s1)?;
    let (arr2, j2, v2) = extract_index_write(s2)?;
    if arr1 != arr0 || arr2 != arr0 {
        return None;
    }
    let Expr::Var(iv1, _) = i1 else {
        return None;
    };
    if iv1 != iv0 {
        return None;
    }
    let Expr::Index {
        base: b1,
        index: j1,
        ..
    } = v1
    else {
        return None;
    };
    let Expr::Var(arr_rhs, _) = b1.as_ref() else {
        return None;
    };
    let Expr::Var(jv1, _) = j1.as_ref() else {
        return None;
    };
    let Expr::Var(jv2, _) = j2 else {
        return None;
    };
    let Expr::Var(tmp2, _) = v2 else {
        return None;
    };
    if arr_rhs != arr0 || jv1 != jv2 || tmp2 != tmp || iv0 == arr0 || jv1 == arr0 {
        return None;
    }
    Some((arr0.as_str(), i0.as_ref(), j1.as_ref(), tmp.as_str()))
}

fn extract_index_write(stmt: &Stmt) -> Option<(&str, &Expr, &Expr)> {
    match stmt {
        Stmt::IndexAssign {
            target,
            index,
            value,
            ..
        } => Some((target.as_str(), index, value)),
        Stmt::Assign {
            name,
            value:
                Expr::MethodCall {
                    receiver,
                    method,
                    args,
                    ..
                },
            ..
        } if method == "set_inplace"
            && args.len() == 2
            && matches!(receiver.as_ref(), Expr::Var(rv, _) if rv == name) =>
        {
            Some((name.as_str(), &args[0], &args[1]))
        }
        _ => None,
    }
}

fn is_matching_exit_flag_cond(cond: &Expr, flag: &str, init_val: bool) -> bool {
    if init_val {
        matches!(cond, Expr::Var(v, _) if v == flag)
    } else {
        matches!(
            cond,
            Expr::Unary {
                op: UnOp::Not,
                operand,
                ..
            } if matches!(operand.as_ref(), Expr::Var(v, _) if v == flag)
        )
    }
}

fn can_lower_exit_flag_body(block: &Block, flag: &str, exit_val: bool) -> bool {
    if block.tail_expr.is_some() || block.stmts.is_empty() {
        return false;
    }
    let last_idx = block.stmts.len() - 1;
    for stmt in &block.stmts[..last_idx] {
        if stmt_mentions_var_anywhere(stmt, flag) {
            return false;
        }
    }
    can_lower_exit_flag_tail_stmt(&block.stmts[last_idx], flag, exit_val)
}

fn can_lower_exit_flag_tail_stmt(stmt: &Stmt, flag: &str, exit_val: bool) -> bool {
    match stmt {
        Stmt::Assign {
            name,
            value: Expr::Bool(v, _),
            ..
        } if name == flag && *v == exit_val => true,
        Stmt::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            let mut cond_reads = LiveSet::new();
            add_expr_reads(cond, &mut cond_reads);
            if is_var_live(&cond_reads, flag) {
                return false;
            }
            let then_ok = !block_mentions_var_anywhere(then_block, flag)
                || can_lower_exit_flag_body(then_block, flag, exit_val);
            let else_ok = else_block.as_ref().is_none_or(|eb| {
                !block_mentions_var_anywhere(eb, flag) || can_lower_exit_flag_body(eb, flag, exit_val)
            });
            then_ok && else_ok
        }
        other => !stmt_mentions_var_anywhere(other, flag),
    }
}

fn block_mentions_var_anywhere(block: &Block, var: &str) -> bool {
    if block.stmts.iter().any(|s| stmt_mentions_var_anywhere(s, var)) {
        return true;
    }
    if let Some(tail) = &block.tail_expr {
        let mut r = LiveSet::new();
        add_expr_reads(tail, &mut r);
        if is_var_live(&r, var) {
            return true;
        }
    }
    false
}

fn stmt_mentions_var_anywhere(stmt: &Stmt, var: &str) -> bool {
    let mut r = LiveSet::new();
    match stmt {
        Stmt::Let { name, value, .. } | Stmt::Assign { name, value, .. } => {
            if name == var {
                return true;
            }
            add_expr_reads(value, &mut r);
            is_var_live(&r, var)
        }
        Stmt::LetTuple {
            bindings, value, ..
        } => {
            if bindings.iter().any(|b| b.name == var) {
                return true;
            }
            add_expr_reads(value, &mut r);
            is_var_live(&r, var)
        }
        Stmt::IndexAssign {
            target,
            index,
            value,
            ..
        } => {
            if target == var {
                return true;
            }
            add_expr_reads(index, &mut r);
            add_expr_reads(value, &mut r);
            is_var_live(&r, var)
        }
        Stmt::FieldAssign { target, value, .. } => {
            if target == var {
                return true;
            }
            add_expr_reads(value, &mut r);
            is_var_live(&r, var)
        }
        Stmt::Break { .. } | Stmt::Continue { .. } => false,
        Stmt::Return { value, .. } | Stmt::Expr { expr: value, .. } => {
            add_expr_reads(value, &mut r);
            is_var_live(&r, var)
        }
        Stmt::Defer { cleanup, body, .. } => {
            add_expr_reads(cleanup, &mut r);
            is_var_live(&r, var) || block_mentions_var_anywhere(body, var)
        }
        Stmt::For {
            var: lv,
            start,
            end,
            body,
            ..
        } => {
            add_expr_reads(start, &mut r);
            add_expr_reads(end, &mut r);
            lv == var || is_var_live(&r, var) || block_mentions_var_anywhere(body, var)
        }
        Stmt::While { cond, body, .. } => {
            add_expr_reads(cond, &mut r);
            is_var_live(&r, var) || block_mentions_var_anywhere(body, var)
        }
        Stmt::Loop { body, .. } => block_mentions_var_anywhere(body, var),
        Stmt::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            add_expr_reads(cond, &mut r);
            is_var_live(&r, var)
                || block_mentions_var_anywhere(then_block, var)
                || else_block
                    .as_ref()
                    .is_some_and(|eb| block_mentions_var_anywhere(eb, var))
        }
        Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => false,
    }
}

// ============================================================================
// Identifier Escaping & Pure-Rust FIPS 180-4 SHA-256
// ============================================================================

fn next_tmp(counter: &mut usize, prefix: &str) -> String {
    let id = *counter;
    *counter += 1;
    format!("__qme_{prefix}_{id}")
}

fn escape_path(path: &str) -> String {
    path.split("::")
        .map(escape_ident)
        .collect::<Vec<_>>()
        .join("::")
}

fn escape_field(field: &str) -> String {
    if field.chars().all(|c| c.is_ascii_digit()) {
        field.to_string()
    } else {
        escape_ident(field)
    }
}

fn escape_ident(name: &str) -> String {
    match name {
        "self" | "Self" | "super" | "crate" => format!("__qme_{name}"),
        "as" | "async" | "await" | "break" | "const" | "continue" | "dyn" | "else" | "enum"
        | "extern" | "false" | "fn" | "for" | "if" | "impl" | "in" | "let" | "loop" | "match"
        | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "static" | "struct" | "trait"
        | "true" | "type" | "unsafe" | "use" | "where" | "while" | "abstract" | "become"
        | "box" | "do" | "final" | "macro" | "override" | "priv" | "try" | "typeof"
        | "unsized" | "virtual" | "yield" | "gen" => format!("r#{name}"),
        _ => name.to_string(),
    }
}

/// Pure-Rust FIPS 180-4 SHA-256 hex digest (`#![forbid(unsafe_code)]`, zero external crates).
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4,
        0xab1c_5ed5, 0xd807_aa98, 0x1283_5b01, 0x2431_85be, 0x550c_7dc3, 0x72be_5d74, 0x80de_b1fe,
        0x9bdc_06a7, 0xc19b_f174, 0xe49b_69c1, 0xefbe_4786, 0x0fc1_9dc6, 0x240c_a1cc, 0x2de9_2c6f,
        0x4a74_84aa, 0x5cb0_a9dc, 0x76f9_88da, 0x983e_5152, 0xa831_c66d, 0xb003_27c8, 0xbf59_7fc7,
        0xc6e0_0bf3, 0xd5a7_9147, 0x06ca_6351, 0x1429_2967, 0x27b7_0a85, 0x2e1b_2138, 0x4d2c_6dfc,
        0x5338_0d13, 0x650a_7354, 0x766a_0abb, 0x81c2_c92e, 0x9272_2c85, 0xa2bf_e8a1, 0xa81a_664b,
        0xc24b_8b70, 0xc76c_51a3, 0xd192_e819, 0xd699_0624, 0xf40e_3585, 0x106a_a070, 0x19a4_c116,
        0x1e37_6c08, 0x2748_774c, 0x34b0_bcb5, 0x391c_0cb3, 0x4ed8_aa4a, 0x5b9c_ca4f, 0x682e_6ff3,
        0x748f_82ee, 0x78a5_636f, 0x84c8_7814, 0x8cc7_0208, 0x90be_fffa, 0xa450_6ceb, 0xbef9_a3f7,
        0xc671_78f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut hex = String::with_capacity(64);
    for word in h {
        let _ = write!(hex, "{word:08x}");
    }
    hex
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_matches_nist_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn emits_zero_overhead_obs_erased_rust_with_identical_hash() {
        let with_obs = r#"
            fn sum_arr(a: unique Array<Int, n>) -> Int {
              let n: Nat = a.len();
              let mut s: Int = 0;
              for i in 0..n {
                s = s + a[i];
                obs { #probe(i, s, a); }
              }
              return s;
            }
        "#;
        let without_obs = r#"
            fn sum_arr(a: unique Array<Int, n>) -> Int {
              let n: Nat = a.len();
              let mut s: Int = 0;
              for i in 0..n {
                s = s + a[i];
              }
              return s;
            }
        "#;
        let opts = RustCodegenOptions::default();
        let e1 = emit_rust_from_source(with_obs, &opts).expect("emit with obs");
        let e2 = emit_rust_from_source(without_obs, &opts).expect("emit without obs");
        assert_eq!(e1.erased_obs_stmts, 1);
        assert_eq!(e2.erased_obs_stmts, 0);
        assert_eq!(e1.rust_source, e2.rust_source);
        assert_eq!(e1.sha256_hex, e2.sha256_hex);
        // Read-only param `a` must lower to zero-copy slice `&[i64]`!
        assert!(e1.rust_source.contains("pub fn sum_arr(a: &[i64]) -> i64"));
    }

    #[test]
    fn abstraction_driven_dependent_reslice_and_nat_shift_soundness() {
        let src = r#"
            fn half_nat(x: Nat) -> Nat {
              return (x * (x + 1)) / 2;
            }
            fn half_signed(x: Int) -> Int {
              return x / 2;
            }
            fn scale_add(n: Nat, u: Array<Float, n>, out: unique Array<Float, n>) -> unique Array<Float, n> {
              let mut dst: unique Array<Float, n> = out;
              for i in 0..n {
                dst[i] = u[i] * 2.0;
              }
              return dst;
            }
        "#;
        let emitted = emit_rust_from_source(src, &RustCodegenOptions::default()).expect("emit");
        let rs = &emitted.rust_source;
        // `Nat` division by 2 strength-reduces to `>> 1_u32`; signed `Int` MUST stay `/ (2_i64)`!
        assert!(
            rs.contains(">> 1_u32"),
            "expected Nat / 2 strength reduction:\n{rs}"
        );
        assert!(
            rs.contains("pub fn half_signed(x: i64) -> i64 {\n    return ((x) / (2_i64));"),
            "signed Int / 2 must NOT be strength-reduced to shift:\n{rs}"
        );
        // Dependent `Array<Float, n>` emits safe entry reslicing + direct `usize` indexing + `&mut [f64]` helper!
        assert!(
            rs.contains("fn __qme_inplace_scale_add(n: i64, u: &[f64], dst: &mut [f64])"),
            "expected unique pass-through &mut [f64] helper:\n{rs}"
        );
        assert!(
            rs.contains("let u: &[f64] = &u[..__qme_len_n];")
                && rs.contains("let dst: &mut [f64] = &mut dst[..__qme_len_n];"),
            "expected safe dependent-length reslices:\n{rs}"
        );
        assert!(
            rs.contains("dst[__qme_u_0] = ((u[__qme_u_0]) * (2.0_f64));"),
            "expected direct usize loop-index addressing:\n{rs}"
        );
    }

    #[test]
    fn perceus_local_slab_reuse_and_pod_copy_struct_soundness() {
        let src = r#"
            struct PairU32 {
              left: U32,
              right: U32,
            }
            struct OwnedBox {
              label: String,
              count: Int,
            }
            fn scratch_step(n: Nat) -> Int {
              let z: U32 = 0;
              let mut buf: unique Array<PairU32, n> = Array::fill(n, PairU32 { left: z, right: z });
              let p: PairU32 = buf[0];
              let one: U32 = 1;
              let next: U32 = p.left + one;
              buf[0] = PairU32 { left: next, right: p.right };
              let after: PairU32 = buf[0];
              return after.left;
            }
            fn run_loop() -> Int {
              let mut total: Int = 0;
              for _i in 0..5 {
                total = total + scratch_step(8);
              }
              return total;
            }
        "#;
        let emitted = emit_rust_from_source(src, &RustCodegenOptions::default()).expect("emit");
        let rs = &emitted.rust_source;
        // POD struct `PairU32` derives `Copy`; `OwnedBox` (contains `String`) must NOT derive `Copy`.
        assert!(
            rs.contains("#[derive(Debug, Clone, Copy, PartialEq)]\npub struct PairU32"),
            "expected POD Copy derive on PairU32:\n{rs}"
        );
        assert!(
            rs.contains("#[derive(Debug, Clone, PartialEq)]\npub struct OwnedBox"),
            "non-POD OwnedBox must NOT derive Copy:\n{rs}"
        );
        // Loop caller must hoist one reusable slab and callee must re-fill on every call (no stale reads!).
        assert!(
            rs.contains("let mut __qme_slab_scratch_step: Vec<PairU32> = Vec::new();"),
            "expected hoisted Perceus slab in run_loop:\n{rs}"
        );
        assert!(
            rs.contains("fn __qme_reuse_scratch_step(n: i64, __qme_slab: &mut Vec<PairU32>) -> i64")
                && rs.contains("buf.fill(__qme_rinit);"),
            "expected sound slab re-initialization in __qme_reuse_scratch_step:\n{rs}"
        );

        // Compile and execute the generated Rust to prove `run_loop() == 5` (NOT `1+2+3+4+5 = 15`!).
        let tmp = std::env::temp_dir().join(format!("qme_slab_sound_{}", std::process::id()));
        let rs_path = tmp.with_extension("rs");
        let bin_path = tmp.with_extension("bin");
        let full = format!("{rs}\nfn main() {{ println!(\"{{}}\", run_loop()); }}\n");
        std::fs::write(&rs_path, &full).expect("write test rs");
        let status = std::process::Command::new("rustc")
            .args(["-C", "opt-level=2", "--edition=2024", "-o"])
            .arg(&bin_path)
            .arg(&rs_path)
            .status()
            .expect("spawn rustc");
        assert!(status.success(), "rustc failed on generated slab reuse test:\n{full}");
        let out = std::process::Command::new(&bin_path)
            .output()
            .expect("run compiled binary");
        let _ = std::fs::remove_file(&rs_path);
        let _ = std::fs::remove_file(&bin_path);
        assert!(out.status.success());
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            "5",
            "Perceus slab reuse MUST reinitialize slice so 5 iterations sum to 5 (not stale 15)"
        );
    }

    #[test]
    fn smt_interval_overflow_elision_and_const_reslice_soundness() {
        let src = r#"
            fn refined_eval(i: { v: Nat | v < 1000000000 }, j: { v: Nat | v < 1000000000 }) -> Int {
              let ij: Nat = i + j;
              return (ij * (ij + 1)) / 2 + i + 1;
            }
            fn unrefined_mul(a: Int, b: Int) -> Int {
              return a * b + a;
            }
            fn guarded_shift(d: { v: Nat | v <= 24 }) -> Int {
              if d == 0 {
                return 0;
              }
              let prev: Nat = d - 1;
              return (1 << d) + prev;
            }
            fn unguarded_sub(d: Int) -> Int {
              return d - 1;
            }
            fn nat_mut_mod(n: Nat) -> Int {
              let mut c: Nat = 0;
              for _i in 0..n {
                c = c + 1;
              }
              return c % 2;
            }
            fn signed_mut_mod(x: Int) -> Int {
              let mut c: Int = x;
              c = c - 3;
              return c % 2;
            }
            fn const_len_sum(a: Array<Float, 35>, b: unique Array<Float, 35>) -> unique Array<Float, 35> {
              let mut out: unique Array<Float, 35> = b;
              for i in 0..35 {
                out[i] = a[i] + out[i];
              }
              return out;
            }
        "#;
        let emitted = emit_rust_from_source(src, &RustCodegenOptions::default()).expect("emit");
        let rs = &emitted.rust_source;

        // 1. Refined `eval_a`-style nonlinear expression proves no i64 overflow -> wrapping_add / wrapping_mul!
        let ref_fn = rs.split("pub fn refined_eval").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(
            ref_fn.contains(".wrapping_add(") && ref_fn.contains(".wrapping_mul(") && ref_fn.contains(">> 1_u32"),
            "expected interval-proven wrapping_add/wrapping_mul & shift in refined_eval:\n{ref_fn}"
        );

        // 2. Unrefined `Int * Int + Int` MUST NOT elide overflow checks!
        let unref_fn = rs.split("pub fn unrefined_mul").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(
            !unref_fn.contains("wrapping_"),
            "unrefined_mul MUST NOT emit wrapping_*:\n{unref_fn}"
        );

        // 3. Early-return guard narrows `d` from [0, 24] to [1, 24] -> wrapping_sub & wrapping_shl!
        let g_fn = rs.split("pub fn guarded_shift").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(
            g_fn.contains(".wrapping_sub(") && g_fn.contains(".wrapping_shl("),
            "expected early-return narrowed wrapping_sub & wrapping_shl in guarded_shift:\n{g_fn}"
        );

        // 4. Unguarded signed `d - 1` MUST NOT elide overflow!
        let ug_fn = rs.split("pub fn unguarded_sub").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(
            !ug_fn.contains("wrapping_"),
            "unguarded_sub MUST NOT emit wrapping_*:\n{ug_fn}"
        );

        // 5. `Nat`-typed `mut` preserves non-negativity (`% 2` -> `& 1_i64`); signed `Int` does NOT!
        let nat_fn = rs.split("pub fn nat_mut_mod").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(
            nat_fn.contains("& 1_i64"),
            "expected Nat mut % 2 -> & 1_i64 in nat_mut_mod:\n{nat_fn}"
        );
        let sig_fn = rs.split("pub fn signed_mut_mod").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(
            !sig_fn.contains("& 1_i64"),
            "signed_mut_mod MUST NOT strength-reduce % 2 to & 1:\n{sig_fn}"
        );

        // 6. Constant-length `Array<Float, 35>` reslices both `&[f64]` and `&mut [f64]` to `..35_usize`!
        let cl_fn = rs.split("fn __qme_inplace_const_len_sum").nth(1).unwrap().split("\n\n").next().unwrap();
        assert!(
            cl_fn.contains("let a: &[f64] = &a[..35_usize];")
                && cl_fn.contains("let out: &mut [f64] = &mut out[..35_usize];"),
            "expected constant-length ..35_usize reslicing:\n{cl_fn}"
        );
    }
}

