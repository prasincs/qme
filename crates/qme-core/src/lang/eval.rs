//! Grade-0 Erasure Pass (`⌊ · ⌋_erase`) & Pure Evaluator for `.qme` Functions.
//!
//! Replaces every `obs { ... }` block, `#probe(...)`, `#diagram[...]`, grade-0 `let` binding,
//! `defeq(...)`, and `while ... decreases` clause with unit `()` / erased form prior to MIR
//! lowering, and evaluates pure zero-argument functions to verify operational equivalence.

use crate::codegen_rust::extern_fn_default_bool;
use crate::effects::ControlFlowLinearity;
use crate::lang::ast::{
    BinOp, Block, EffectDecl, Expr, ExternFnDecl, FnDecl, Item, MatchArm, Pattern, Program, Stmt,
    TypeExpr, TypeKind, UnOp,
};
use std::collections::BTreeMap;
use std::fmt::{self, Write as _};

/// Runtime value produced by pure evaluation of a `.qme` function.
#[derive(Debug, Clone)]
pub enum EvalValue {
    Unit,
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    Tuple(Vec<EvalValue>),
    Array(Vec<EvalValue>),
    Struct {
        name: String,
        fields: BTreeMap<String, EvalValue>,
    },
    Enum {
        enum_name: String,
        variant: String,
        fields: Vec<EvalValue>,
    },
}

impl PartialEq for EvalValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Unit, Self::Unit) => true,
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Float(a), Self::Float(b)) => a.to_bits() == b.to_bits(),
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Tuple(a), Self::Tuple(b)) => a == b,
            (Self::Array(a), Self::Array(b)) => a == b,
            (
                Self::Struct {
                    name: n1,
                    fields: f1,
                },
                Self::Struct {
                    name: n2,
                    fields: f2,
                },
            ) => n1 == n2 && f1 == f2,
            (
                Self::Enum {
                    enum_name: e1,
                    variant: v1,
                    fields: f1,
                },
                Self::Enum {
                    enum_name: e2,
                    variant: v2,
                    fields: f2,
                },
            ) => e1 == e2 && v1 == v2 && f1 == f2,
            _ => false,
        }
    }
}

impl Eq for EvalValue {}

impl fmt::Display for EvalValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unit => write!(f, "()"),
            Self::Int(n) => write!(f, "{n}"),
            Self::Float(x) => write!(f, "{x:?}"),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Str(s) => write!(f, "{s}"),
            Self::Tuple(elems) => {
                write!(f, "(")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{e}")?;
                }
                write!(f, ")")
            }
            Self::Array(elems) => {
                write!(f, "[")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{e}")?;
                }
                write!(f, "]")
            }
            Self::Struct { name, fields } => {
                write!(f, "{name} {{ ")?;
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                write!(f, " }}")
            }
            Self::Enum {
                enum_name,
                variant,
                fields,
            } => {
                write!(f, "{enum_name}::{variant}")?;
                if !fields.is_empty() {
                    write!(f, "(")?;
                    for (i, e) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{e}")?;
                    }
                    write!(f, ")")?;
                }
                Ok(())
            }
        }
    }
}

/// Erases all Grade-0 (`Obs_0`, `Prop_0`, grade `0` bindings) constructs from `f`.
pub fn erase_fn_grade0(f: &FnDecl) -> FnDecl {
    FnDecl {
        is_comptime: f.is_comptime,
        name: f.name.clone(),
        type_params: f.type_params.clone(),
        params: f
            .params
            .iter()
            .filter(|p| !p.grade.is_erased() && !p.ty.is_view())
            .cloned()
            .collect(),
        ret_ty: f.ret_ty.clone(),
        effects: f.effects.clone(),
        body: erase_block(&f.body),
        span: f.span,
    }
}

fn erase_block(block: &Block) -> Block {
    let mut stmts = Vec::new();
    for stmt in &block.stmts {
        match stmt {
            Stmt::ObsBlock { .. } => {
                // Erases completely to `()` (omitted in statement sequence)
            }
            Stmt::Let {
                name,
                mutable,
                grade,
                mode,
                is_secret,
                is_comptime,
                ty,
                value,
                span,
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(|t| t.is_view()) {
                    // Grade-0 / Obs_0 binding erases completely
                } else {
                    stmts.push(Stmt::Let {
                        name: name.clone(),
                        mutable: *mutable,
                        grade: *grade,
                        mode: *mode,
                        is_secret: *is_secret,
                        is_comptime: *is_comptime,
                        ty: ty.clone(),
                        value: erase_expr(value),
                        span: *span,
                    });
                }
            }
            Stmt::LetTuple {
                bindings,
                grade,
                mode,
                is_secret,
                is_comptime,
                ty,
                value,
                span,
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(|t| t.is_view()) {
                    // Grade-0 / Obs_0 binding erases completely
                } else {
                    stmts.push(Stmt::LetTuple {
                        bindings: bindings.clone(),
                        grade: *grade,
                        mode: *mode,
                        is_secret: *is_secret,
                        is_comptime: *is_comptime,
                        ty: ty.clone(),
                        value: erase_expr(value),
                        span: *span,
                    });
                }
            }
            Stmt::Assign { name, value, span } => stmts.push(Stmt::Assign {
                name: name.clone(),
                value: erase_expr(value),
                span: *span,
            }),
            Stmt::IndexAssign {
                target,
                index,
                value,
                span,
            } => stmts.push(Stmt::IndexAssign {
                target: target.clone(),
                index: erase_expr(index),
                value: erase_expr(value),
                span: *span,
            }),
            Stmt::Return { value, span } => stmts.push(Stmt::Return {
                value: erase_expr(value),
                span: *span,
            }),
            Stmt::Defer {
                binding,
                cleanup,
                body,
                span,
            } => stmts.push(Stmt::Defer {
                binding: binding.clone(),
                cleanup: erase_expr(cleanup),
                body: erase_block(body),
                span: *span,
            }),
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                span,
            } => stmts.push(Stmt::For {
                var: var.clone(),
                start: erase_expr(start),
                end: erase_expr(end),
                inclusive: *inclusive,
                body: erase_block(body),
                span: *span,
            }),
            Stmt::While { cond, body, span } => stmts.push(Stmt::While {
                cond: erase_expr(cond),
                body: erase_block(body),
                span: *span,
            }),
            Stmt::Loop { body, span } => stmts.push(Stmt::Loop {
                body: erase_block(body),
                span: *span,
            }),
            Stmt::If {
                cond,
                then_block,
                else_block,
                span,
            } => stmts.push(Stmt::If {
                cond: erase_expr(cond),
                then_block: erase_block(then_block),
                else_block: else_block.as_ref().map(erase_block),
                span: *span,
            }),
            Stmt::ProofBlock { .. } => {
                // Prop_0 proof hints erase completely to `()` before MIR
            }
            Stmt::Expr { expr, span } => {
                let erased = erase_expr(expr);
                if !matches!(erased, Expr::Unit(_)) {
                    stmts.push(Stmt::Expr {
                        expr: erased,
                        span: *span,
                    });
                }
            }
        }
    }
    Block {
        stmts,
        tail_expr: block.tail_expr.as_ref().map(|e| Box::new(erase_expr(e))),
        span: block.span,
    }
}

fn erase_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::ObsProbe { span, .. }
        | Expr::ObsDiagram { span, .. }
        | Expr::DefEq { span, .. } => Expr::Unit(*span),
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _) => expr.clone(),
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(erase_expr(lhs)),
            rhs: Box::new(erase_expr(rhs)),
            span: *span,
        },
        Expr::Unary { op, operand, span } => Expr::Unary {
            op: *op,
            operand: Box::new(erase_expr(operand)),
            span: *span,
        },
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(erase_expr).collect(),
            span: *span,
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
            span,
        } => Expr::MethodCall {
            receiver: Box::new(erase_expr(receiver)),
            method: method.clone(),
            args: args.iter().map(erase_expr).collect(),
            span: *span,
        },
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(erase_expr(base)),
            field: field.clone(),
            span: *span,
        },
        Expr::Index { base, index, span } => Expr::Index {
            base: Box::new(erase_expr(base)),
            index: Box::new(erase_expr(index)),
            span: *span,
        },
        Expr::Tuple(elems, span) => Expr::Tuple(elems.iter().map(erase_expr).collect(), *span),
        Expr::ArrayLit(elems, span) => {
            Expr::ArrayLit(elems.iter().map(erase_expr).collect(), *span)
        }
        Expr::StructLit { name, fields, span } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), erase_expr(v)))
                .collect(),
            span: *span,
        },
        Expr::Match {
            scrutinee,
            arms,
            span,
        } => Expr::Match {
            scrutinee: Box::new(erase_expr(scrutinee)),
            arms: arms
                .iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern.clone(),
                    guard: arm.guard.as_ref().map(erase_expr),
                    body: erase_expr(&arm.body),
                    span: arm.span,
                })
                .collect(),
            span: *span,
        },
        Expr::Region { name, body, span } => Expr::Region {
            name: name.clone(),
            body: erase_block(body),
            span: *span,
        },
        Expr::Provide {
            cap_name,
            effect_name,
            body,
            span,
        } => Expr::Provide {
            cap_name: cap_name.clone(),
            effect_name: effect_name.clone(),
            body: erase_block(body),
            span: *span,
        },
        Expr::Perform {
            cap,
            op,
            args,
            span,
        } => Expr::Perform {
            cap: cap.clone(),
            op: op.clone(),
            args: args.iter().map(erase_expr).collect(),
            span: *span,
        },
        Expr::Closure {
            mode,
            params,
            body,
            span,
        } => Expr::Closure {
            mode: *mode,
            params: params.clone(),
            body: Box::new(erase_expr(body)),
            span: *span,
        },
        Expr::Thunk { body, span } => Expr::Thunk {
            body: Box::new(erase_expr(body)),
            span: *span,
        },
        Expr::Forall { span, .. } | Expr::Exists { span, .. } => Expr::Unit(*span),
        Expr::Block(b) => Expr::Block(erase_block(b)),
    }
}

/// Pretty-prints a `.qme` function (used to display `⌊M⌋_erase` in `--erase` and `:erase`).
pub fn pretty_print_fn(f: &FnDecl) -> String {
    let mut out = String::new();
    let _ = write!(out, "fn {}(", f.name);
    for (i, p) in f.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: {} {}", p.name, p.grade, p.mode);
    }
    out.push(')');
    if !f.effects.is_empty() {
        let _ = write!(out, " ! ({})", f.effects.join(" + "));
    }
    out.push_str(" {\n");
    pretty_block(&f.body, 2, &mut out);
    out.push('}');
    out
}

fn pretty_block(block: &Block, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                name,
                mutable,
                value,
                ..
            } => {
                let mut_kw = if *mutable { "mut " } else { "" };
                let _ = writeln!(out, "{pad}let {mut_kw}{name} = {value};");
            }
            Stmt::LetTuple {
                bindings, value, ..
            } => {
                let names: Vec<String> = bindings
                    .iter()
                    .map(|b| {
                        if b.mutable {
                            format!("mut {}", b.name)
                        } else {
                            b.name.clone()
                        }
                    })
                    .collect();
                let _ = writeln!(out, "{pad}let ({}) = {value};", names.join(", "));
            }
            Stmt::Assign { name, value, .. } => {
                let _ = writeln!(out, "{pad}{name} = {value};");
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                let _ = writeln!(out, "{pad}{target}[{index}] = {value};");
            }
            Stmt::Return { value, .. } => {
                let _ = writeln!(out, "{pad}return {value};");
            }
            Stmt::Defer {
                binding,
                cleanup,
                body,
                ..
            } => {
                let _ = writeln!(out, "{pad}defer {binding} => {cleanup} {{");
                pretty_block(body, indent + 2, out);
                let _ = writeln!(out, "{pad}}}");
            }
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                let dots = if *inclusive { "..=" } else { ".." };
                let _ = writeln!(out, "{pad}for {var} in {start}{dots}{end} {{");
                pretty_block(body, indent + 2, out);
                let _ = writeln!(out, "{pad}}}");
            }
            Stmt::While { cond, body, .. } => {
                let _ = writeln!(out, "{pad}while {cond} {{");
                pretty_block(body, indent + 2, out);
                let _ = writeln!(out, "{pad}}}");
            }
            Stmt::Loop { body, .. } => {
                let _ = writeln!(out, "{pad}loop {{");
                pretty_block(body, indent + 2, out);
                let _ = writeln!(out, "{pad}}}");
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let _ = writeln!(out, "{pad}if {cond} {{");
                pretty_block(then_block, indent + 2, out);
                if let Some(eb) = else_block {
                    let _ = writeln!(out, "{pad}}} else {{");
                    pretty_block(eb, indent + 2, out);
                }
                let _ = writeln!(out, "{pad}}}");
            }
            Stmt::ProofBlock { .. } => {
                let _ = writeln!(out, "{pad}proof {{ ... }}");
            }
            Stmt::ObsBlock { exprs, .. } => {
                let _ = write!(out, "{pad}obs {{ ");
                for e in exprs {
                    let _ = write!(out, "{e}; ");
                }
                let _ = writeln!(out, "}}");
            }
            Stmt::Expr { expr, .. } => {
                let _ = writeln!(out, "{pad}{expr};");
            }
        }
    }
    if let Some(tail) = &block.tail_expr {
        let _ = writeln!(out, "{pad}{tail}");
    }
}

/// Builds parallel lookup maps of original and Grade-0-erased functions for a parsed [`Program`].
pub fn build_fn_tables(program: &Program) -> (BTreeMap<String, FnDecl>, BTreeMap<String, FnDecl>) {
    let mut orig_fns = BTreeMap::new();
    let mut erased_fns = BTreeMap::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            orig_fns.insert(f.name.clone(), f.clone());
            erased_fns.insert(f.name.clone(), erase_fn_grade0(f));
        }
    }
    (orig_fns, erased_fns)
}

/// Evaluates a pure zero-argument `.qme` function with a step fuel budget (for `--eval` / `:eval`).
pub fn eval_zero_arg_fn(f: &FnDecl) -> Result<EvalValue, String> {
    eval_zero_arg_in_program(f, &BTreeMap::new())
}

/// Evaluates a pure zero-argument `.qme` function with access to sibling functions in the module.
pub fn eval_zero_arg_in_program(
    f: &FnDecl,
    fns: &BTreeMap<String, FnDecl>,
) -> Result<EvalValue, String> {
    eval_fn_with_args(f, Vec::new(), fns)
}

/// Evaluates a named pure `.qme` function with explicit runtime [`EvalValue`] arguments.
pub fn eval_fn_call_in_program(
    callee: &str,
    args: Vec<EvalValue>,
    fns: &BTreeMap<String, FnDecl>,
) -> Result<EvalValue, String> {
    let target_fn = fns
        .get(callee)
        .ok_or_else(|| format!("unknown pure function `{callee}` in module"))?;
    eval_fn_with_args(target_fn, args, fns)
}

/// Structured abort payload produced by an `AbortiveOneShot` effect operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalAbort {
    pub effect: String,
    pub op: String,
    pub code: i128,
}

/// Result of evaluating a function inside a full [`Program`] (including effects and `extern fn` hooks).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalProgramOutcome {
    pub result: Result<EvalValue, EvalAbort>,
    pub extern_log: Vec<String>,
}

/// Evaluates any function in `program` (including functions declaring effects, `provide`/`perform`,
/// abort-only `defer`, and `extern fn` calls) with optional boolean overrides for `extern fn` hooks.
///
/// Capability parameters (`Cap<Eff>`) are supplied automatically as default handlers; pass only
/// non-capability arguments, OR pass `EvalValue::Unit` placeholders for capability parameters
/// (either arity is accepted).
pub fn eval_program_fn_with_hooks(
    program: &Program,
    callee: &str,
    args: Vec<EvalValue>,
    extern_bool_overrides: BTreeMap<String, bool>,
    erased: bool,
) -> Result<EvalProgramOutcome, String> {
    let mut fns = BTreeMap::new();
    let mut effects = BTreeMap::new();
    let mut extern_fns = BTreeMap::new();
    for item in &program.items {
        match item {
            Item::Fn(f) => {
                let decl = if erased {
                    erase_fn_grade0(f)
                } else {
                    f.clone()
                };
                fns.insert(decl.name.clone(), decl);
            }
            Item::Effect(eff) => {
                effects.insert(eff.name.clone(), eff.clone());
            }
            Item::ExternFn(ef) => {
                extern_fns.insert(ef.name.clone(), ef.clone());
            }
            _ => {}
        }
    }

    let target_fn = fns
        .get(callee)
        .ok_or_else(|| format!("unknown function `{callee}` in program"))?
        .clone();

    let non_cap_count = target_fn
        .params
        .iter()
        .filter(|p| p.ty.cap_effect_name().is_none())
        .count();
    let full_arity = args.len() == target_fn.params.len();
    if !full_arity && args.len() != non_cap_count {
        return Err(format!(
            "function `{callee}` expected {} (or {} non-cap) arg(s), got {}",
            target_fn.params.len(),
            non_cap_count,
            args.len()
        ));
    }

    let mut ctx = EvalCtx {
        fns: &fns,
        effects,
        extern_fns,
        extern_bool_overrides,
        extern_log: Vec::new(),
        handlers: Vec::new(),
        cap_bindings: BTreeMap::new(),
    };

    let mut env = BTreeMap::new();
    let mut arg_iter = args.into_iter();
    for param in &target_fn.params {
        if let Some(eff_name) = param.ty.cap_effect_name() {
            if full_arity {
                let _ = arg_iter.next();
            }
            let cfl = ctx.effect_cfl(eff_name);
            let hid = ctx.handlers.len();
            ctx.handlers.push(EvalHandlerState {
                effect: eff_name.to_string(),
                cfl,
                resumes: 0,
                fair_turn: 0,
                aborts: 0,
            });
            ctx.cap_bindings.insert(param.name.clone(), hid);
            env.insert(param.name.clone(), EvalValue::Unit);
        } else {
            let val = arg_iter.next().expect("arity checked");
            env.insert(param.name.clone(), val);
        }
    }

    let mut fuel = 5_000_000usize;
    let result = match eval_block(&target_fn.body, &mut env, &mut ctx, &mut fuel) {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
        Err(EvalErr::Abort(ab)) => Err(ab),
        Err(EvalErr::Error(msg)) => return Err(msg),
    };

    Ok(EvalProgramOutcome {
        result,
        extern_log: ctx.extern_log,
    })
}

fn eval_fn_with_args(
    f: &FnDecl,
    args: Vec<EvalValue>,
    fns: &BTreeMap<String, FnDecl>,
) -> Result<EvalValue, String> {
    if f.params.len() != args.len() {
        return Err(format!(
            "cannot auto-eval `{}`: expected {} argument(s), got {}",
            f.name,
            f.params.len(),
            args.len()
        ));
    }
    if !f.effects.is_empty() {
        return Err(format!(
            "cannot pure-eval `{}`: declares effects !({})",
            f.name,
            f.effects.join(" + ")
        ));
    }
    let mut env = BTreeMap::new();
    for (param, val) in f.params.iter().zip(args) {
        env.insert(param.name.clone(), val);
    }
    let mut ctx = EvalCtx::pure_only(fns);
    let mut fuel = 5_000_000usize;
    match eval_block(&f.body, &mut env, &mut ctx, &mut fuel) {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
        Err(EvalErr::Abort(ab)) => Err(format!(
            "unhandled abort from `{}.{}` (code {}) during pure eval",
            ab.effect, ab.op, ab.code
        )),
        Err(EvalErr::Error(msg)) => Err(msg),
    }
}

/// Evaluates a pure expression against a constant environment (used by `comptime.rs`).
pub(crate) fn eval_expr_in_env(
    expr: &Expr,
    env: &BTreeMap<String, EvalValue>,
    fns: &BTreeMap<String, FnDecl>,
) -> Result<EvalValue, String> {
    let mut local_env = env.clone();
    let mut ctx = EvalCtx::pure_only(fns);
    let mut fuel = 1_000_000usize;
    match eval_expr(expr, &mut local_env, &mut ctx, &mut fuel) {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
        Err(EvalErr::Abort(ab)) => Err(format!(
            "unhandled abort from `{}.{}` (code {}) during pure eval",
            ab.effect, ab.op, ab.code
        )),
        Err(EvalErr::Error(msg)) => Err(msg),
    }
}

struct EvalHandlerState {
    effect: String,
    cfl: ControlFlowLinearity,
    resumes: i128,
    fair_turn: i128,
    aborts: i128,
}

struct EvalCtx<'a> {
    fns: &'a BTreeMap<String, FnDecl>,
    effects: BTreeMap<String, EffectDecl>,
    extern_fns: BTreeMap<String, ExternFnDecl>,
    extern_bool_overrides: BTreeMap<String, bool>,
    extern_log: Vec<String>,
    handlers: Vec<EvalHandlerState>,
    cap_bindings: BTreeMap<String, usize>,
}

impl<'a> EvalCtx<'a> {
    fn pure_only(fns: &'a BTreeMap<String, FnDecl>) -> Self {
        Self {
            fns,
            effects: BTreeMap::new(),
            extern_fns: BTreeMap::new(),
            extern_bool_overrides: BTreeMap::new(),
            extern_log: Vec::new(),
            handlers: Vec::new(),
            cap_bindings: BTreeMap::new(),
        }
    }

    fn effect_cfl(&self, eff_name: &str) -> ControlFlowLinearity {
        if let Some(decl) = self.effects.get(eff_name) {
            return decl.cfl;
        }
        let lower = eff_name.to_ascii_lowercase();
        if lower.contains("cancel") || lower.contains("abort") || lower.contains("fail") {
            ControlFlowLinearity::AbortiveOneShot
        } else if lower.contains("choice") {
            ControlFlowLinearity::Multishot
        } else {
            ControlFlowLinearity::LinearOneShot
        }
    }
}

enum EvalErr {
    Return(EvalValue),
    Abort(EvalAbort),
    Error(String),
}

fn eval_err(msg: impl Into<String>) -> EvalErr {
    EvalErr::Error(msg.into())
}

fn default_value_for_type(ty: &TypeExpr) -> EvalValue {
    match &ty.kind {
        TypeKind::Unit | TypeKind::View | TypeKind::Cap(_) => EvalValue::Unit,
        TypeKind::Bool => EvalValue::Bool(false),
        TypeKind::Int
        | TypeKind::Nat
        | TypeKind::U8
        | TypeKind::U32
        | TypeKind::U64
        | TypeKind::I64
        | TypeKind::Usize => EvalValue::Int(0),
        TypeKind::Float => EvalValue::Float(0.0),
        TypeKind::String => EvalValue::Str(String::new()),
        TypeKind::Refined { base, .. } => default_value_for_type(base),
        TypeKind::Tuple(elems) => {
            EvalValue::Tuple(elems.iter().map(default_value_for_type).collect())
        }
        TypeKind::Named { name, .. } => {
            if matches!(name.as_str(), "Array" | "Vec" | "Seq") {
                EvalValue::Array(Vec::new())
            } else {
                EvalValue::Int(0)
            }
        }
        TypeKind::Fn { .. } => EvalValue::Unit,
    }
}

fn eval_block(
    block: &Block,
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
    for stmt in &block.stmts {
        if *fuel == 0 {
            return Err(eval_err("pure evaluator exceeded step fuel"));
        }
        *fuel -= 1;
        match stmt {
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => {}
            Stmt::Let {
                name,
                grade,
                ty,
                value,
                ..
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(|t| t.is_view()) {
                    continue;
                }
                let v = eval_expr(value, env, ctx, fuel)?;
                env.insert(name.clone(), v);
            }
            Stmt::LetTuple {
                bindings,
                grade,
                ty,
                value,
                ..
            } => {
                if grade.is_erased() || ty.as_ref().is_some_and(|t| t.is_view()) {
                    continue;
                }
                let v = eval_expr(value, env, ctx, fuel)?;
                let EvalValue::Tuple(elems) = v else {
                    return Err(eval_err(format!(
                        "tuple destructuring expected Tuple, got {v}"
                    )));
                };
                if elems.len() != bindings.len() {
                    return Err(eval_err(format!(
                        "tuple destructuring arity mismatch: expected {} element(s), got {}",
                        bindings.len(),
                        elems.len()
                    )));
                }
                for (b, elem) in bindings.iter().zip(elems) {
                    if b.name != "_" {
                        env.insert(b.name.clone(), elem);
                    }
                }
            }
            Stmt::Assign { name, value, .. } => {
                let v = eval_expr(value, env, ctx, fuel)?;
                env.insert(name.clone(), v);
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                let idx = match eval_expr(index, env, ctx, fuel)? {
                    EvalValue::Int(n) if n >= 0 => n as usize,
                    other => {
                        return Err(eval_err(format!(
                            "index assignment expected Int >= 0, got {other}"
                        )));
                    }
                };
                let val = eval_expr(value, env, ctx, fuel)?;
                let slot_ref = env.get_mut(target).ok_or_else(|| {
                    eval_err(format!("unbound variable `{target}` in index assignment"))
                })?;
                match slot_ref {
                    EvalValue::Array(elems) => {
                        let len = elems.len();
                        let slot = elems.get_mut(idx).ok_or_else(|| {
                            eval_err(format!(
                                "index assignment `{target}[{idx}]` out of bounds (len {len})"
                            ))
                        })?;
                        *slot = val;
                    }
                    other => {
                        return Err(eval_err(format!(
                            "cannot index-assign into `{target}` of value `{other}`"
                        )));
                    }
                }
            }
            Stmt::Return { value, .. } => {
                return Err(EvalErr::Return(eval_expr(value, env, ctx, fuel)?));
            }
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                let s = match eval_expr(start, env, ctx, fuel)? {
                    EvalValue::Int(n) => n,
                    other => {
                        return Err(eval_err(format!(
                            "`for` range start expected Int, got {other}"
                        )));
                    }
                };
                let e = match eval_expr(end, env, ctx, fuel)? {
                    EvalValue::Int(n) => n,
                    other => {
                        return Err(eval_err(format!(
                            "`for` range end expected Int, got {other}"
                        )));
                    }
                };
                let prev = env.get(var).cloned();
                let mut cur = s;
                while if *inclusive { cur <= e } else { cur < e } {
                    env.insert(var.clone(), EvalValue::Int(cur));
                    eval_block(body, env, ctx, fuel)?;
                    cur = cur
                        .checked_add(1)
                        .ok_or_else(|| eval_err("integer overflow in `for` loop"))?;
                }
                match prev {
                    Some(old) => {
                        env.insert(var.clone(), old);
                    }
                    None => {
                        env.remove(var);
                    }
                }
            }
            Stmt::While { cond, body, .. } => {
                while match eval_expr(cond, env, ctx, fuel)? {
                    EvalValue::Bool(b) => b,
                    other => {
                        return Err(eval_err(format!(
                            "`while` condition expected Bool, got {other}"
                        )));
                    }
                } {
                    eval_block(body, env, ctx, fuel)?;
                }
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let b = match eval_expr(cond, env, ctx, fuel)? {
                    EvalValue::Bool(b) => b,
                    other => {
                        return Err(eval_err(format!(
                            "`if` condition expected Bool, got {other}"
                        )));
                    }
                };
                if b {
                    eval_block(then_block, env, ctx, fuel)?;
                } else if let Some(eb) = else_block {
                    eval_block(eb, env, ctx, fuel)?;
                }
            }
            Stmt::Defer { cleanup, body, .. } => match eval_block(body, env, ctx, fuel) {
                Ok(_) => {
                    // Normal scope completion: abort-only `defer` cleanup MUST NOT run!
                }
                Err(EvalErr::Return(v)) => {
                    // Normal return: abort-only `defer` cleanup MUST NOT run!
                    return Err(EvalErr::Return(v));
                }
                Err(EvalErr::Abort(ab)) => {
                    // Abnormal abortive exit: run `cleanup` ONCE (LIFO across nested defers) and propagate!
                    let _ = eval_expr(cleanup, env, ctx, fuel)?;
                    return Err(EvalErr::Abort(ab));
                }
                Err(EvalErr::Error(msg)) => return Err(EvalErr::Error(msg)),
            },
            Stmt::Loop { .. } => {
                return Err(eval_err("cannot pure-eval unbounded `loop`"));
            }
            Stmt::Expr { expr, .. } => {
                let _ = eval_expr(expr, env, ctx, fuel)?;
            }
        }
    }
    if let Some(tail) = &block.tail_expr {
        eval_expr(tail, env, ctx, fuel)
    } else {
        Ok(EvalValue::Unit)
    }
}

fn eval_expr(
    expr: &Expr,
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
    if *fuel == 0 {
        return Err(eval_err("pure evaluator exceeded step fuel"));
    }
    *fuel -= 1;
    match expr {
        Expr::Unit(_) | Expr::ObsProbe { .. } | Expr::ObsDiagram { .. } | Expr::DefEq { .. } => {
            Ok(EvalValue::Unit)
        }
        Expr::Int(n, _) => Ok(EvalValue::Int(*n)),
        Expr::Float(s, _) => {
            let v = s
                .parse::<f64>()
                .map_err(|_| eval_err(format!("invalid float literal `{s}` during eval")))?;
            Ok(EvalValue::Float(v))
        }
        Expr::Bool(b, _) => Ok(EvalValue::Bool(*b)),
        Expr::Str(s, _) => Ok(EvalValue::Str(s.clone())),
        Expr::Var(name, _) => {
            if let Some(v) = env.get(name) {
                Ok(v.clone())
            } else if let Some((enum_name, variant)) = name.rsplit_once("::") {
                Ok(EvalValue::Enum {
                    enum_name: enum_name.to_string(),
                    variant: variant.to_string(),
                    fields: Vec::new(),
                })
            } else {
                Err(eval_err(format!("unbound variable `{name}` during pure eval")))
            }
        }
        Expr::Unary { op, operand, .. } => match (op, eval_expr(operand, env, ctx, fuel)?) {
            (UnOp::Not, EvalValue::Bool(b)) => Ok(EvalValue::Bool(!b)),
            (UnOp::Neg, EvalValue::Int(n)) => n
                .checked_neg()
                .map(EvalValue::Int)
                .ok_or_else(|| eval_err("integer overflow in unary `-`")),
            (UnOp::Neg, EvalValue::Float(x)) => Ok(EvalValue::Float(-x)),
            (op, val) => Err(eval_err(format!("invalid unary `{op}` on `{val}`"))),
        },
        Expr::Binary { op, lhs, rhs, .. } => {
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                let l = match eval_expr(lhs, env, ctx, fuel)? {
                    EvalValue::Bool(b) => b,
                    other => {
                        return Err(eval_err(format!("invalid binary `{op}` lhs `{other}`")));
                    }
                };
                return match op {
                    BinOp::And => {
                        if !l {
                            Ok(EvalValue::Bool(false))
                        } else {
                            match eval_expr(rhs, env, ctx, fuel)? {
                                EvalValue::Bool(r) => Ok(EvalValue::Bool(r)),
                                other => Err(eval_err(format!("invalid binary `&&` rhs `{other}`"))),
                            }
                        }
                    }
                    BinOp::Or => {
                        if l {
                            Ok(EvalValue::Bool(true))
                        } else {
                            match eval_expr(rhs, env, ctx, fuel)? {
                                EvalValue::Bool(r) => Ok(EvalValue::Bool(r)),
                                other => Err(eval_err(format!("invalid binary `||` rhs `{other}`"))),
                            }
                        }
                    }
                    BinOp::Implies => {
                        if !l {
                            Ok(EvalValue::Bool(true))
                        } else {
                            match eval_expr(rhs, env, ctx, fuel)? {
                                EvalValue::Bool(r) => Ok(EvalValue::Bool(r)),
                                other => Err(eval_err(format!("invalid binary `=>` rhs `{other}`"))),
                            }
                        }
                    }
                    _ => unreachable!(),
                };
            }
            let l = eval_expr(lhs, env, ctx, fuel)?;
            let r = eval_expr(rhs, env, ctx, fuel)?;
            match (op, l, r) {
                (BinOp::Add, EvalValue::Int(a), EvalValue::Int(b)) => a
                    .checked_add(b)
                    .map(EvalValue::Int)
                    .ok_or_else(|| eval_err("integer overflow in `+`")),
                (BinOp::Sub, EvalValue::Int(a), EvalValue::Int(b)) => a
                    .checked_sub(b)
                    .map(EvalValue::Int)
                    .ok_or_else(|| eval_err("integer overflow in `-`")),
                (BinOp::Mul, EvalValue::Int(a), EvalValue::Int(b)) => a
                    .checked_mul(b)
                    .map(EvalValue::Int)
                    .ok_or_else(|| eval_err("integer overflow in `*`")),
                (BinOp::Div, EvalValue::Int(a), EvalValue::Int(b)) if b != 0 => {
                    Ok(EvalValue::Int(a / b))
                }
                (BinOp::Rem, EvalValue::Int(a), EvalValue::Int(b)) if b != 0 => {
                    Ok(EvalValue::Int(a % b))
                }
                (BinOp::Add, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Float(a + b))
                }
                (BinOp::Sub, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Float(a - b))
                }
                (BinOp::Mul, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Float(a * b))
                }
                (BinOp::Div, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Float(a / b))
                }
                (BinOp::BitAnd, EvalValue::Int(a), EvalValue::Int(b)) => Ok(EvalValue::Int(a & b)),
                (BinOp::BitOr, EvalValue::Int(a), EvalValue::Int(b)) => Ok(EvalValue::Int(a | b)),
                (BinOp::BitXor, EvalValue::Int(a), EvalValue::Int(b)) => Ok(EvalValue::Int(a ^ b)),
                (BinOp::Shl, EvalValue::Int(a), EvalValue::Int(b)) => {
                    let shift = u32::try_from(b)
                        .map_err(|_| eval_err(format!("invalid negative/huge shift `{b}` in `<<`")))?;
                    a.checked_shl(shift)
                        .map(EvalValue::Int)
                        .ok_or_else(|| eval_err(format!("shift overflow `{a} << {shift}`")))
                }
                (BinOp::Shr, EvalValue::Int(a), EvalValue::Int(b)) => {
                    let shift = u32::try_from(b)
                        .map_err(|_| eval_err(format!("invalid negative/huge shift `{b}` in `>>`")))?;
                    a.checked_shr(shift)
                        .map(EvalValue::Int)
                        .ok_or_else(|| eval_err(format!("shift overflow `{a} >> {shift}`")))
                }
                (BinOp::Lt, EvalValue::Int(a), EvalValue::Int(b)) => Ok(EvalValue::Bool(a < b)),
                (BinOp::Le, EvalValue::Int(a), EvalValue::Int(b)) => Ok(EvalValue::Bool(a <= b)),
                (BinOp::Gt, EvalValue::Int(a), EvalValue::Int(b)) => Ok(EvalValue::Bool(a > b)),
                (BinOp::Ge, EvalValue::Int(a), EvalValue::Int(b)) => Ok(EvalValue::Bool(a >= b)),
                (BinOp::Lt, EvalValue::Float(a), EvalValue::Float(b)) => Ok(EvalValue::Bool(a < b)),
                (BinOp::Le, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Bool(a <= b))
                }
                (BinOp::Gt, EvalValue::Float(a), EvalValue::Float(b)) => Ok(EvalValue::Bool(a > b)),
                (BinOp::Ge, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Bool(a >= b))
                }
                (BinOp::Eq, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Bool(a == b))
                }
                (BinOp::Ne, EvalValue::Float(a), EvalValue::Float(b)) => {
                    Ok(EvalValue::Bool(a != b))
                }
                (BinOp::Eq, a, b) => Ok(EvalValue::Bool(a == b)),
                (BinOp::Ne, a, b) => Ok(EvalValue::Bool(a != b)),
                (op, a, b) => Err(eval_err(format!("invalid binary `{op}` on `{a}` and `{b}`"))),
            }
        }
        Expr::Call { callee, args, .. } => {
            if callee == "sqrt_f64" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Float(x) => Ok(EvalValue::Float(x.sqrt())),
                    other => Err(eval_err(format!("sqrt_f64 expected Float, got {other}"))),
                };
            }
            if callee == "abs_f64" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Float(x) => Ok(EvalValue::Float(x.abs())),
                    other => Err(eval_err(format!("abs_f64 expected Float, got {other}"))),
                };
            }
            if callee == "int_to_float" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Int(n) => Ok(EvalValue::Float(n as f64)),
                    other => Err(eval_err(format!("int_to_float expected Int, got {other}"))),
                };
            }
            if callee == "float_to_int" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Float(x) => Ok(EvalValue::Int(x as i128)),
                    other => Err(eval_err(format!(
                        "float_to_int expected Float, got {other}"
                    ))),
                };
            }
            if callee == "print_float" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Float(x) => {
                        println!("{x}");
                        Ok(EvalValue::Unit)
                    }
                    other => Err(eval_err(format!("print_float expected Float, got {other}"))),
                };
            }
            if callee == "Array::fill" && args.len() == 2 {
                let len = match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Int(n) if (0..=100_000).contains(&n) => n as usize,
                    other => {
                        return Err(eval_err(format!(
                            "Array::fill expected non-negative length, got {other}"
                        )));
                    }
                };
                let init = eval_expr(&args[1], env, ctx, fuel)?;
                return Ok(EvalValue::Array(vec![init; len]));
            }
            if callee == "Array::clone" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Array(elems) => Ok(EvalValue::Array(elems)),
                    other => Err(eval_err(format!("Array::clone expected Array, got {other}"))),
                };
            }
            if callee == "carry_split" && args.len() == 2 {
                let x = match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Int(n) if n >= 0 => n,
                    other => {
                        return Err(eval_err(format!(
                            "carry_split expected non-negative Int, got {other}"
                        )));
                    }
                };
                let width = match eval_expr(&args[1], env, ctx, fuel)? {
                    EvalValue::Int(w) if (1..126).contains(&w) => w as u32,
                    other => {
                        return Err(eval_err(format!(
                            "carry_split expected width in 1..126, got {other}"
                        )));
                    }
                };
                let mask = (1i128 << width) - 1;
                return Ok(EvalValue::Tuple(vec![
                    EvalValue::Int(x & mask),
                    EvalValue::Int(x >> width),
                ]));
            }
            if callee == "carry_split_signed" && args.len() == 2 {
                let x = match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Int(n) => n,
                    other => {
                        return Err(eval_err(format!(
                            "carry_split_signed expected Int, got {other}"
                        )));
                    }
                };
                let width = match eval_expr(&args[1], env, ctx, fuel)? {
                    EvalValue::Int(w) if (1..126).contains(&w) => w as u32,
                    other => {
                        return Err(eval_err(format!(
                            "carry_split_signed expected width in 1..126, got {other}"
                        )));
                    }
                };
                let modulus = 1i128 << width;
                let half = 1i128 << (width - 1);
                let mut lo = x.rem_euclid(modulus);
                let mut hi = x.div_euclid(modulus);
                if lo > half {
                    lo -= modulus;
                    hi = hi
                        .checked_add(1)
                        .ok_or_else(|| eval_err("integer overflow in carry_split_signed"))?;
                }
                return Ok(EvalValue::Tuple(vec![
                    EvalValue::Int(lo),
                    EvalValue::Int(hi),
                ]));
            }
            if callee == "declassify_ct" && args.len() == 1 {
                return eval_expr(&args[0], env, ctx, fuel);
            }
            if callee == "print_str" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Str(s) => {
                        println!("{s}");
                        Ok(EvalValue::Unit)
                    }
                    other => Err(eval_err(format!("print_str expected String, got {other}"))),
                };
            }
            if callee == "print_int" && args.len() == 1 {
                return match eval_expr(&args[0], env, ctx, fuel)? {
                    EvalValue::Int(n) => {
                        println!("{n}");
                        Ok(EvalValue::Unit)
                    }
                    other => Err(eval_err(format!("print_int expected Int, got {other}"))),
                };
            }
            if let Some(target_fn) = ctx.fns.get(callee) {
                if target_fn.params.len() != args.len() {
                    return Err(eval_err(format!(
                        "function `{callee}` expected {} arg(s), got {}",
                        target_fn.params.len(),
                        args.len()
                    )));
                }
                let mut call_env = BTreeMap::new();
                let mut callee_caps = BTreeMap::new();
                for (param, arg_expr) in target_fn.params.iter().zip(args.iter()) {
                    if param.ty.cap_effect_name().is_some() {
                        if let Expr::Var(vname, _) = arg_expr
                            && let Some(&hid) = ctx.cap_bindings.get(vname)
                        {
                            callee_caps.insert(param.name.clone(), hid);
                        }
                        call_env.insert(param.name.clone(), EvalValue::Unit);
                    } else {
                        let val = eval_expr(arg_expr, env, ctx, fuel)?;
                        call_env.insert(param.name.clone(), val);
                    }
                }
                let saved_caps = std::mem::replace(&mut ctx.cap_bindings, callee_caps);
                let res = eval_block(&target_fn.body, &mut call_env, ctx, fuel);
                ctx.cap_bindings = saved_caps;
                return match res {
                    Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
                    Err(EvalErr::Abort(ab)) => Err(EvalErr::Abort(ab)),
                    Err(EvalErr::Error(msg)) => Err(EvalErr::Error(msg)),
                };
            }
            if let Some(ef) = ctx.extern_fns.get(callee).cloned() {
                let mut eval_args = Vec::with_capacity(args.len());
                for (param, arg_expr) in ef.params.iter().zip(args.iter()) {
                    if param.ty.cap_effect_name().is_some() {
                        eval_args.push(EvalValue::Unit);
                    } else {
                        eval_args.push(eval_expr(arg_expr, env, ctx, fuel)?);
                    }
                }
                ctx.extern_log.push(ef.name.clone());
                let val = match &ef.ret_ty.kind {
                    TypeKind::Unit | TypeKind::View | TypeKind::Cap(_) => EvalValue::Unit,
                    TypeKind::Bool => {
                        let b = ctx
                            .extern_bool_overrides
                            .get(&ef.name)
                            .copied()
                            .unwrap_or_else(|| extern_fn_default_bool(&ef.name));
                        EvalValue::Bool(b)
                    }
                    TypeKind::Int
                    | TypeKind::Nat
                    | TypeKind::U8
                    | TypeKind::U32
                    | TypeKind::U64
                    | TypeKind::I64
                    | TypeKind::Usize => eval_args
                        .iter()
                        .find_map(|v| match v {
                            EvalValue::Int(n) => Some(EvalValue::Int(*n)),
                            _ => None,
                        })
                        .unwrap_or(EvalValue::Int(0)),
                    TypeKind::Named { name, .. }
                        if !matches!(name.as_str(), "Array" | "Vec" | "Seq") =>
                    {
                        eval_args
                            .iter()
                            .find_map(|v| match v {
                                EvalValue::Int(n) => Some(EvalValue::Int(*n)),
                                _ => None,
                            })
                            .unwrap_or(EvalValue::Int(0))
                    }
                    _ => default_value_for_type(&ef.ret_ty),
                };
                return Ok(val);
            }
            if let Some((enum_name, variant)) = callee.rsplit_once("::") {
                let mut fields = Vec::with_capacity(args.len());
                for a in args {
                    fields.push(eval_expr(a, env, ctx, fuel)?);
                }
                return Ok(EvalValue::Enum {
                    enum_name: enum_name.to_string(),
                    variant: variant.to_string(),
                    fields,
                });
            }
            Err(eval_err(format!(
                "unknown pure function `{callee}` during eval"
            )))
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => {
            let recv = eval_expr(receiver, env, ctx, fuel)?;
            match (recv, method.as_str()) {
                (EvalValue::Array(mut elems), "set_inplace") if args.len() == 2 => {
                    let idx = match eval_expr(&args[0], env, ctx, fuel)? {
                        EvalValue::Int(n) if n >= 0 => n as usize,
                        other => {
                            return Err(eval_err(format!(
                                "set_inplace expected index, got {other}"
                            )));
                        }
                    };
                    let val = eval_expr(&args[1], env, ctx, fuel)?;
                    let len = elems.len();
                    let slot = elems.get_mut(idx).ok_or_else(|| {
                        eval_err(format!("set_inplace index {idx} out of bounds (len {len})"))
                    })?;
                    *slot = val;
                    Ok(EvalValue::Array(elems))
                }
                (EvalValue::Array(elems), "borrow") => Ok(EvalValue::Array(elems)),
                (EvalValue::Array(elems), "get") if args.len() == 1 => {
                    let idx = match eval_expr(&args[0], env, ctx, fuel)? {
                        EvalValue::Int(n) if n >= 0 => n as usize,
                        other => return Err(eval_err(format!("get expected index, got {other}"))),
                    };
                    elems.get(idx).cloned().ok_or_else(|| {
                        eval_err(format!(
                            "get index {idx} out of bounds (len {})",
                            elems.len()
                        ))
                    })
                }
                (EvalValue::Array(elems), "len") if args.is_empty() => {
                    Ok(EvalValue::Int(elems.len() as i128))
                }
                (other, m) => Err(eval_err(format!("unsupported method `.{m}` on `{other}`"))),
            }
        }
        Expr::Index { base, index, .. } => {
            let b = eval_expr(base, env, ctx, fuel)?;
            let idx = match eval_expr(index, env, ctx, fuel)? {
                EvalValue::Int(n) if n >= 0 => n as usize,
                other => {
                    return Err(eval_err(format!(
                        "array index expected Int >= 0, got {other}"
                    )));
                }
            };
            match b {
                EvalValue::Array(elems) => elems.get(idx).cloned().ok_or_else(|| {
                    eval_err(format!("index {idx} out of bounds (len {})", elems.len()))
                }),
                other => Err(eval_err(format!("cannot index into `{other}`"))),
            }
        }
        Expr::Tuple(elems, _) => {
            let mut vals = Vec::with_capacity(elems.len());
            for e in elems {
                vals.push(eval_expr(e, env, ctx, fuel)?);
            }
            Ok(EvalValue::Tuple(vals))
        }
        Expr::ArrayLit(elems, _) => {
            let mut vals = Vec::with_capacity(elems.len());
            for e in elems {
                vals.push(eval_expr(e, env, ctx, fuel)?);
            }
            Ok(EvalValue::Array(vals))
        }
        Expr::StructLit { name, fields, .. } => {
            let mut map = BTreeMap::new();
            for (k, vexpr) in fields {
                let v = eval_expr(vexpr, env, ctx, fuel)?;
                map.insert(k.clone(), v);
            }
            Ok(EvalValue::Struct {
                name: name.clone(),
                fields: map,
            })
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let scrut_val = eval_expr(scrutinee, env, ctx, fuel)?;
            for arm in arms {
                let mut bindings = Vec::new();
                if match_pattern(&arm.pattern, &scrut_val, &mut bindings) {
                    let mut saved = Vec::with_capacity(bindings.len());
                    for (k, v) in bindings {
                        let prev = env.insert(k.clone(), v);
                        saved.push((k, prev));
                    }
                    let guard_ok = if let Some(guard) = &arm.guard {
                        match eval_expr(guard, env, ctx, fuel) {
                            Ok(EvalValue::Bool(b)) => b,
                            Ok(other) => {
                                restore_env(env, saved);
                                return Err(eval_err(format!(
                                    "match guard expected Bool, got {other}"
                                )));
                            }
                            Err(e) => {
                                restore_env(env, saved);
                                return Err(e);
                            }
                        }
                    } else {
                        true
                    };
                    if guard_ok {
                        let res = eval_expr(&arm.body, env, ctx, fuel);
                        restore_env(env, saved);
                        return res;
                    }
                    restore_env(env, saved);
                }
            }
            Err(eval_err(format!(
                "non-exhaustive match at runtime for value `{scrut_val}`"
            )))
        }
        Expr::Field { base, field, .. } => {
            let b = eval_expr(base, env, ctx, fuel)?;
            match b {
                EvalValue::Tuple(elems) => {
                    let idx: usize = field
                        .parse()
                        .map_err(|_| eval_err(format!("invalid tuple field `.{field}`")))?;
                    elems.get(idx).cloned().ok_or_else(|| {
                        eval_err(format!(
                            "tuple field `.{idx}` out of bounds (len {})",
                            elems.len()
                        ))
                    })
                }
                EvalValue::Struct { name, fields } => fields.get(field).cloned().ok_or_else(|| {
                    eval_err(format!("unknown field `.{field}` on struct `{name}`"))
                }),
                other => Err(eval_err(format!("unsupported field `.{field}` on `{other}`"))),
            }
        }
        Expr::Region { name, body, .. } => {
            let prev = env.insert(name.clone(), EvalValue::Unit);
            let res = eval_block(body, env, ctx, fuel);
            match prev {
                Some(old) => {
                    env.insert(name.clone(), old);
                }
                None => {
                    env.remove(name);
                }
            }
            res
        }
        Expr::Provide {
            cap_name,
            effect_name,
            body,
            ..
        } => {
            let cfl = ctx.effect_cfl(effect_name);
            let hid = ctx.handlers.len();
            ctx.handlers.push(EvalHandlerState {
                effect: effect_name.clone(),
                cfl,
                resumes: 0,
                fair_turn: 0,
                aborts: 0,
            });
            let prev_cap = ctx.cap_bindings.insert(cap_name.clone(), hid);
            let prev_env = env.insert(cap_name.clone(), EvalValue::Unit);
            let res = eval_block(body, env, ctx, fuel);
            match prev_cap {
                Some(old) => {
                    ctx.cap_bindings.insert(cap_name.clone(), old);
                }
                None => {
                    ctx.cap_bindings.remove(cap_name);
                }
            }
            match prev_env {
                Some(old) => {
                    env.insert(cap_name.clone(), old);
                }
                None => {
                    env.remove(cap_name);
                }
            }
            match res {
                Ok(v) => Ok(v),
                Err(EvalErr::Abort(ab)) if ab.effect == *effect_name => {
                    if body.tail_expr.is_none() {
                        Ok(EvalValue::Unit)
                    } else {
                        Ok(EvalValue::Int(ab.code))
                    }
                }
                Err(other) => Err(other),
            }
        }
        Expr::Perform { cap, op, args, .. } => {
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                arg_vals.push(eval_expr(a, env, ctx, fuel)?);
            }
            let &hid = ctx.cap_bindings.get(cap).ok_or_else(|| {
                eval_err(format!("unbound capability `{cap}` in `perform {cap}.{op}`"))
            })?;
            let (eff_name, cfl) = {
                let h = &ctx.handlers[hid];
                (h.effect.clone(), h.cfl)
            };
            if cfl == ControlFlowLinearity::AbortiveOneShot {
                ctx.handlers[hid].aborts += 1;
                let code = arg_vals
                    .iter()
                    .find_map(|v| match v {
                        EvalValue::Int(n) => Some(*n),
                        _ => None,
                    })
                    .unwrap_or(0);
                return Err(EvalErr::Abort(EvalAbort {
                    effect: eff_name,
                    op: op.clone(),
                    code,
                }));
            }
            ctx.handlers[hid].resumes += 1;
            ctx.handlers[hid].fair_turn ^= 1;
            let resumes = ctx.handlers[hid].resumes;
            let fair_turn = ctx.handlers[hid].fair_turn;
            if let Some(op_decl) = ctx
                .effects
                .get(&eff_name)
                .and_then(|e| e.ops.iter().find(|o| o.name == *op))
                .cloned()
            {
                let out = match &op_decl.ret_ty.kind {
                    TypeKind::Unit | TypeKind::View | TypeKind::Cap(_) => EvalValue::Unit,
                    TypeKind::Bool => EvalValue::Bool(fair_turn != 0),
                    TypeKind::Int
                    | TypeKind::Nat
                    | TypeKind::U8
                    | TypeKind::U32
                    | TypeKind::U64
                    | TypeKind::I64
                    | TypeKind::Usize => {
                        if let Some(EvalValue::Int(a0)) = arg_vals.first() {
                            EvalValue::Int(a0.wrapping_add(fair_turn))
                        } else {
                            EvalValue::Int(resumes)
                        }
                    }
                    TypeKind::Float => EvalValue::Float(resumes as f64),
                    _ => default_value_for_type(&op_decl.ret_ty),
                };
                Ok(out)
            } else if arg_vals.is_empty() {
                if op == "flip" {
                    Ok(EvalValue::Bool(fair_turn != 0))
                } else if op == "yield" {
                    Ok(EvalValue::Unit)
                } else {
                    Ok(EvalValue::Int(resumes))
                }
            } else if let Some(EvalValue::Int(a0)) = arg_vals.first() {
                Ok(EvalValue::Int(a0.wrapping_add(fair_turn)))
            } else {
                Ok(EvalValue::Unit)
            }
        }
        Expr::Block(body) => eval_block(body, env, ctx, fuel),
        other => Err(eval_err(format!(
            "pure evaluator does not execute `{other}`"
        ))),
    }
}

fn restore_env(env: &mut BTreeMap<String, EvalValue>, saved: Vec<(String, Option<EvalValue>)>) {
    for (k, prev) in saved.into_iter().rev() {
        match prev {
            Some(old) => {
                env.insert(k, old);
            }
            None => {
                env.remove(&k);
            }
        }
    }
}

fn match_pattern(
    pat: &Pattern,
    val: &EvalValue,
    bindings: &mut Vec<(String, EvalValue)>,
) -> bool {
    match pat {
        Pattern::Wildcard(_) => true,
        Pattern::Unit(_) => matches!(val, EvalValue::Unit),
        Pattern::Int(n, _) => matches!(val, EvalValue::Int(v) if v == n),
        Pattern::Bool(b, _) => matches!(val, EvalValue::Bool(v) if v == b),
        Pattern::Var(name, _) => {
            if name != "_" {
                bindings.push((name.clone(), val.clone()));
            }
            true
        }
        Pattern::Tuple(pats, _) => {
            let EvalValue::Tuple(vals) = val else {
                return false;
            };
            if pats.len() != vals.len() {
                return false;
            }
            let snap = bindings.len();
            for (p, v) in pats.iter().zip(vals.iter()) {
                if !match_pattern(p, v, bindings) {
                    bindings.truncate(snap);
                    return false;
                }
            }
            true
        }
        Pattern::Struct {
            name, fields, rest, ..
        } => {
            let EvalValue::Struct {
                name: sname,
                fields: sfields,
            } = val
            else {
                return false;
            };
            if sname != name || (!rest && fields.len() != sfields.len()) {
                return false;
            }
            let snap = bindings.len();
            for (fname, fpat) in fields {
                let Some(fval) = sfields.get(fname) else {
                    bindings.truncate(snap);
                    return false;
                };
                if !match_pattern(fpat, fval, bindings) {
                    bindings.truncate(snap);
                    return false;
                }
            }
            true
        }
        Pattern::Enum {
            enum_name,
            variant,
            fields,
            ..
        } => {
            let EvalValue::Enum {
                enum_name: ename,
                variant: evar,
                fields: efields,
            } = val
            else {
                return false;
            };
            if evar != variant
                || enum_name.as_ref().is_some_and(|e| e != ename)
                || fields.len() != efields.len()
            {
                return false;
            }
            let snap = bindings.len();
            for (p, v) in fields.iter().zip(efields.iter()) {
                if !match_pattern(p, v, bindings) {
                    bindings.truncate(snap);
                    return false;
                }
            }
            true
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::parse_program;

    #[test]
    fn evaluates_inplace_sieve_with_arrays_regions_and_grade0_erasure() {
        let src = r#"
            fn sieve_inplace(n: Nat) -> unique Array<Bool, n> {
              let mut flags: unique Array<Bool, n> = Array::fill(n, true);
              if n > 0 { flags = flags.set_inplace(0, false); }
              if n > 1 { flags = flags.set_inplace(1, false); }
              let mut p: Nat = 2;
              while p * p < n {
                let is_p_prime: Bool = region r {
                  let view: local Array<Bool, n> = flags.borrow(r);
                  view.get(p)
                };
                if is_p_prime {
                  let mut m: Nat = p * p;
                  while m < n {
                    flags = flags.set_inplace(m, false);
                    m = m + p;
                  }
                }
                obs { #probe(p, flags); }
                p = p + 1;
              }
              return flags;
            }

            fn count_primes_30() -> Int {
              let flags: unique Array<Bool, 31> = sieve_inplace(31);
              let mut count: Int = 0;
              for i in 0..31 {
                if flags[i] { count = count + 1; }
              }
              return count;
            }
        "#;

        let program = parse_program(src).expect("parse sieve");
        let (orig_fns, erased_fns) = build_fn_tables(&program);
        let target = &orig_fns["count_primes_30"];
        let erased = &erased_fns["count_primes_30"];
        let v_orig = eval_zero_arg_in_program(target, &orig_fns).expect("eval original");
        let v_erased = eval_zero_arg_in_program(erased, &erased_fns).expect("eval erased");
        assert_eq!(v_orig, EvalValue::Int(10)); // primes <= 30: 2,3,5,7,11,13,17,19,23,29
        assert_eq!(v_orig, v_erased);
    }
}

