//! Grade-0 Erasure Pass (`⌊ · ⌋_erase`) & Pure Evaluator for `.qme` Functions.
//!
//! Replaces every `obs { ... }` block, `#probe(...)`, `#diagram[...]`, grade-0 `let` binding,
//! `defeq(...)`, and `while ... decreases` clause with unit `()` / erased form prior to MIR
//! lowering, and evaluates pure zero-argument functions to verify operational equivalence.

use crate::codegen_rust::extern_fn_default_bool;
use crate::effects::ControlFlowLinearity;
use crate::lang::ast::{
    BinOp, Block, EffectDecl, EnumDecl, Expr, ExternFnDecl, FnDecl, HandlerOpClause, Item,
    MatchArm, Pattern, Program, Stmt, StructDecl, TypeExpr, TypeKind, UnOp,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

/// Captured closure environment and body for runtime evaluation.
#[derive(Debug, Clone)]
pub struct EvalClosureData {
    pub params: Vec<String>,
    pub body: Expr,
    pub captured_env: BTreeMap<String, EvalValue>,
    pub captured_cells: BTreeMap<String, usize>,
    pub captured_caps: BTreeMap<String, usize>,
}

/// Runtime callable value (local closure or named top-level function).
#[derive(Debug, Clone)]
pub enum EvalCallable {
    Closure(Box<EvalClosureData>),
    NamedFn(String),
}

/// True lazy pull-based stream state for `range` / `filter` / `map` / `take`.
#[derive(Debug, Clone)]
pub enum EvalStream {
    Range {
        cur: i128,
        end: i128,
    },
    Filter {
        inner: Box<EvalStream>,
        pred: Box<EvalCallable>,
    },
    Map {
        inner: Box<EvalStream>,
        func: Box<EvalCallable>,
    },
    Take {
        inner: Box<EvalStream>,
        remaining: usize,
    },
}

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
    Closure(Box<EvalCallable>),
    Lazy(usize),
    Stream(Box<EvalStream>),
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
            (Self::Lazy(a), Self::Lazy(b)) => a == b,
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
            Self::Closure(_) => write!(f, "<closure>"),
            Self::Lazy(id) => write!(f, "<lazy#{id}>"),
            Self::Stream(_) => write!(f, "<stream>"),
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
            Stmt::FieldAssign {
                target,
                field,
                value,
                span,
            } => stmts.push(Stmt::FieldAssign {
                target: target.clone(),
                field: field.clone(),
                value: erase_expr(value),
                span: *span,
            }),
            Stmt::Break { span } => stmts.push(Stmt::Break { span: *span }),
            Stmt::Continue { span } => stmts.push(Stmt::Continue { span: *span }),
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
        Expr::StructLit {
            name,
            fields,
            base,
            span,
        } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), erase_expr(v)))
                .collect(),
            base: base.as_ref().map(|b| Box::new(erase_expr(b))),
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
            clauses,
            body,
            span,
        } => Expr::Provide {
            cap_name: cap_name.clone(),
            effect_name: effect_name.clone(),
            clauses: clauses
                .iter()
                .map(|c| HandlerOpClause {
                    name: c.name.clone(),
                    params: c.params.clone(),
                    ret_ty: c.ret_ty.clone(),
                    body: erase_block(&c.body),
                    span: c.span,
                })
                .collect(),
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
        Expr::Lazy { body, span } => Expr::Lazy {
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
            Stmt::FieldAssign {
                target,
                field,
                value,
                ..
            } => {
                let _ = writeln!(out, "{pad}{target}.{field} = {value};");
            }
            Stmt::Break { .. } => {
                let _ = writeln!(out, "{pad}break;");
            }
            Stmt::Continue { .. } => {
                let _ = writeln!(out, "{pad}continue;");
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
    let mut structs = BTreeMap::new();
    let mut enums = BTreeMap::new();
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
            Item::Struct(st) => {
                structs.insert(st.name.clone(), st.clone());
            }
            Item::Enum(en) => {
                enums.insert(en.name.clone(), en.clone());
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
        structs,
        enums,
        extern_bool_overrides,
        extern_log: Vec::new(),
        handlers: Vec::new(),
        cap_bindings: BTreeMap::new(),
        cells: Vec::new(),
        active_cells: BTreeMap::new(),
        active_resumes: Vec::new(),
        lazies: Vec::new(),
        call_depth: 0,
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
                clauses: Vec::new(),
                captured_cells: BTreeMap::new(),
                replay_prefix: None,
            });
            ctx.cap_bindings.insert(param.name.clone(), hid);
            env.insert(param.name.clone(), EvalValue::Unit);
        } else {
            let val = arg_iter.next().expect("arity checked");
            env.insert(param.name.clone(), val);
        }
    }

    let mut fuel = 5_000_000usize;
    let evaluated = on_eval_stack(|| eval_block(&target_fn.body, &mut env, &mut ctx, &mut fuel));
    let result = match evaluated {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
        Err(EvalErr::Abort(ab)) => Err(ab.abort),
        Err(EvalErr::Break) => return Err("`break` outside loop during eval".to_string()),
        Err(EvalErr::Continue) => return Err("`continue` outside loop during eval".to_string()),
        Err(EvalErr::MultishotSuspend(s)) => {
            return Err(format!("unhandled multishot suspension `{}` during eval", s.op));
        }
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
    match on_eval_stack(|| eval_block(&f.body, &mut env, &mut ctx, &mut fuel)) {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
        Err(EvalErr::Abort(ab)) => Err(format!(
            "unhandled abort from `{}.{}` (code {}) during pure eval",
            ab.abort.effect, ab.abort.op, ab.abort.code
        )),
        Err(EvalErr::Break) => Err("`break` outside loop during pure eval".to_string()),
        Err(EvalErr::Continue) => Err("`continue` outside loop during pure eval".to_string()),
        Err(EvalErr::MultishotSuspend(s)) => {
            Err(format!("unhandled multishot suspension `{}` during pure eval", s.op))
        }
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
    match on_eval_stack(|| eval_expr(expr, &mut local_env, &mut ctx, &mut fuel)) {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
        Err(EvalErr::Abort(ab)) => Err(format!(
            "unhandled abort from `{}.{}` (code {}) during pure eval",
            ab.abort.effect, ab.abort.op, ab.abort.code
        )),
        Err(EvalErr::Break) => Err("`break` outside loop during pure eval".to_string()),
        Err(EvalErr::Continue) => Err("`continue` outside loop during pure eval".to_string()),
        Err(EvalErr::MultishotSuspend(s)) => {
            Err(format!("unhandled multishot suspension `{}` during pure eval", s.op))
        }
        Err(EvalErr::Error(msg)) => Err(msg),
    }
}

#[derive(Clone)]
enum ActiveResume {
    LinearOneShot,
    Multishot {
        handler_id: usize,
        cap_name: String,
        effect_name: String,
        clauses: Vec<HandlerOpClause>,
        body: Block,
        base_env: BTreeMap<String, EvalValue>,
        base_cells: BTreeMap<String, usize>,
        prefix: Vec<EvalValue>,
    },
}

struct EvalHandlerState {
    effect: String,
    cfl: ControlFlowLinearity,
    resumes: i128,
    fair_turn: i128,
    aborts: i128,
    clauses: Vec<HandlerOpClause>,
    captured_cells: BTreeMap<String, usize>,
    replay_prefix: Option<(Vec<EvalValue>, usize)>,
}

#[derive(Debug, Clone)]
enum LazyState {
    Unevaluated {
        body: Expr,
        captured_env: BTreeMap<String, EvalValue>,
        captured_cells: BTreeMap<String, usize>,
        captured_caps: BTreeMap<String, usize>,
    },
    Evaluated(EvalValue),
}

struct EvalCtx<'a> {
    fns: &'a BTreeMap<String, FnDecl>,
    effects: BTreeMap<String, EffectDecl>,
    extern_fns: BTreeMap<String, ExternFnDecl>,
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
    extern_bool_overrides: BTreeMap<String, bool>,
    extern_log: Vec<String>,
    handlers: Vec<EvalHandlerState>,
    cap_bindings: BTreeMap<String, usize>,
    cells: Vec<EvalValue>,
    active_cells: BTreeMap<String, usize>,
    active_resumes: Vec<ActiveResume>,
    lazies: Vec<LazyState>,
    call_depth: usize,
}

/// Deepest chain of nested `.qme` function calls the evaluator follows before reporting an
/// error. The tree-walking interpreter spends native stack per call, so without a bound deep
/// recursion aborts the whole process instead of failing the evaluation.
#[cfg(not(target_arch = "wasm32"))]
pub const MAX_EVAL_CALL_DEPTH: usize = 4096;
/// Wasm has one small fixed stack and no threads to move the evaluation onto.
#[cfg(target_arch = "wasm32")]
pub const MAX_EVAL_CALL_DEPTH: usize = 64;

/// Native stack reserved for one evaluation; sized for `MAX_EVAL_CALL_DEPTH` frames of an
/// unoptimised build. The pages are only committed when touched.
#[cfg(not(target_arch = "wasm32"))]
const EVAL_STACK_BYTES: usize = 1 << 30;

/// Runs one evaluation on a stack large enough for `MAX_EVAL_CALL_DEPTH`.
#[cfg(not(target_arch = "wasm32"))]
fn on_eval_stack<T: Send>(run: impl FnOnce() -> T + Send) -> T {
    thread_local! {
        static ON_EVAL_STACK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    if ON_EVAL_STACK.get() {
        return run();
    }
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .name("qme-eval".to_string())
            .stack_size(EVAL_STACK_BYTES)
            .spawn_scoped(scope, || {
                ON_EVAL_STACK.set(true);
                run()
            })
            .expect("spawn evaluator thread");
        match worker.join() {
            Ok(value) => value,
            Err(panic) => std::panic::resume_unwind(panic),
        }
    })
}

#[cfg(target_arch = "wasm32")]
fn on_eval_stack<T>(run: impl FnOnce() -> T) -> T {
    run()
}

impl<'a> EvalCtx<'a> {
    fn pure_only(fns: &'a BTreeMap<String, FnDecl>) -> Self {
        Self {
            fns,
            effects: BTreeMap::new(),
            extern_fns: BTreeMap::new(),
            structs: BTreeMap::new(),
            enums: BTreeMap::new(),
            extern_bool_overrides: BTreeMap::new(),
            extern_log: Vec::new(),
            handlers: Vec::new(),
            cap_bindings: BTreeMap::new(),
            cells: Vec::new(),
            active_cells: BTreeMap::new(),
            active_resumes: Vec::new(),
            lazies: Vec::new(),
            call_depth: 0,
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

struct EvalAbortErr {
    abort: EvalAbort,
    handler_id: usize,
    args: Vec<EvalValue>,
}

struct EvalSuspendErr {
    handler_id: usize,
    op: String,
    args: Vec<EvalValue>,
}

enum EvalErr {
    Return(EvalValue),
    Break,
    Continue,
    Abort(Box<EvalAbortErr>),
    MultishotSuspend(Box<EvalSuspendErr>),
    Error(String),
}

fn eval_err(msg: impl Into<String>) -> EvalErr {
    EvalErr::Error(msg.into())
}

fn default_value_for_type_in_ctx(ty: &TypeExpr, ctx: &EvalCtx<'_>, depth: usize) -> EvalValue {
    if depth > 8 {
        return EvalValue::Unit;
    }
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
        TypeKind::Refined { base, .. } => default_value_for_type_in_ctx(base, ctx, depth + 1),
        TypeKind::Tuple(elems) => EvalValue::Tuple(
            elems
                .iter()
                .map(|e| default_value_for_type_in_ctx(e, ctx, depth + 1))
                .collect(),
        ),
        TypeKind::Named { name, .. } => {
            if matches!(name.as_str(), "Array" | "Vec" | "Seq") {
                EvalValue::Array(Vec::new())
            } else if let Some(st) = ctx.structs.get(name) {
                let mut fields = BTreeMap::new();
                for f in &st.fields {
                    fields.insert(
                        f.name.clone(),
                        default_value_for_type_in_ctx(&f.ty, ctx, depth + 1),
                    );
                }
                EvalValue::Struct {
                    name: name.clone(),
                    fields,
                }
            } else if let Some(en) = ctx.enums.get(name)
                && let Some(first_v) = en.variants.first()
            {
                let fields = first_v
                    .fields
                    .iter()
                    .map(|ft| default_value_for_type_in_ctx(ft, ctx, depth + 1))
                    .collect();
                EvalValue::Enum {
                    enum_name: name.clone(),
                    variant: first_v.name.clone(),
                    fields,
                }
            } else {
                EvalValue::Int(0)
            }
        }
        TypeKind::Fn { .. } | TypeKind::Lazy(_) | TypeKind::Infer => EvalValue::Unit,
    }
}

fn abort_fallback_for_type(ty: &TypeExpr, code: i128, ctx: &EvalCtx<'_>) -> EvalValue {
    match &ty.kind {
        TypeKind::Unit | TypeKind::View | TypeKind::Cap(_) => EvalValue::Unit,
        TypeKind::Bool => EvalValue::Bool(false),
        TypeKind::Int
        | TypeKind::Nat
        | TypeKind::U8
        | TypeKind::U32
        | TypeKind::U64
        | TypeKind::I64
        | TypeKind::Usize => EvalValue::Int(code),
        TypeKind::Float => EvalValue::Float(code as f64),
        TypeKind::String => EvalValue::Str(String::new()),
        TypeKind::Refined { base, .. } => abort_fallback_for_type(base, code, ctx),
        TypeKind::Tuple(elems) => EvalValue::Tuple(
            elems
                .iter()
                .map(|e| abort_fallback_for_type(e, code, ctx))
                .collect(),
        ),
        _ => default_value_for_type_in_ctx(ty, ctx, 0),
    }
}

fn infer_eval_expr_ty(
    expr: &Expr,
    var_tys: &BTreeMap<String, TypeExpr>,
    ctx: &EvalCtx<'_>,
) -> Option<TypeExpr> {
    match expr {
        Expr::Unit(_) | Expr::ObsProbe { .. } | Expr::ObsDiagram { .. } | Expr::DefEq { .. } => {
            Some(TypeExpr::unit())
        }
        Expr::Int(_, _) => Some(TypeExpr::int()),
        Expr::Float(_, _) => Some(TypeExpr::float()),
        Expr::Bool(_, _) => Some(TypeExpr::bool_ty()),
        Expr::Str(_, _) => Some(TypeExpr::string()),
        Expr::Var(name, _) => {
            if let Some(t) = var_tys.get(name) {
                return Some(t.clone());
            }
            if let Some((enum_name, _)) = name.rsplit_once("::") {
                return Some(TypeExpr::named(enum_name));
            }
            None
        }
        Expr::Unary { op, operand, .. } => match op {
            UnOp::Not => Some(TypeExpr::bool_ty()),
            UnOp::Neg => infer_eval_expr_ty(operand, var_tys, ctx),
        },
        Expr::Binary { op, lhs, .. } => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::Implies => Some(TypeExpr::bool_ty()),
            _ => infer_eval_expr_ty(lhs, var_tys, ctx),
        },
        Expr::Tuple(elems, _) => {
            let ts: Vec<TypeExpr> = elems
                .iter()
                .map(|e| infer_eval_expr_ty(e, var_tys, ctx).unwrap_or_else(TypeExpr::int))
                .collect();
            Some(TypeExpr::tuple(ts))
        }
        Expr::ArrayLit(elems, _) => {
            let et = elems
                .first()
                .and_then(|e| infer_eval_expr_ty(e, var_tys, ctx))
                .unwrap_or_else(TypeExpr::int);
            Some(TypeExpr::array(Some(et)))
        }
        Expr::StructLit { name, .. } => Some(TypeExpr::named(name)),
        Expr::Call { callee, .. } => {
            if let Some(f) = ctx.fns.get(callee) {
                return Some(f.ret_ty.clone());
            }
            if let Some(ef) = ctx.extern_fns.get(callee) {
                return Some(ef.ret_ty.clone());
            }
            if let Some((enum_name, _)) = callee.rsplit_once("::") {
                return Some(TypeExpr::named(enum_name));
            }
            match callee.as_str() {
                "str_len" | "str_byte_at" | "vec_len" | "float_to_int" => Some(TypeExpr::int()),
                "read_file" | "str_slice" | "str_concat" => Some(TypeExpr::string()),
                "write_file" | "str_eq" | "ct_eq" => Some(TypeExpr::bool_ty()),
                "sqrt_f64" | "abs_f64" | "int_to_float" => Some(TypeExpr::float()),
                "vec_new" | "vec_push" | "vec_set" | "Array::fill" | "Array::clone" => {
                    Some(TypeExpr::named_with_args("Vec", vec![TypeExpr::int()]))
                }
                _ => None,
            }
        }
        Expr::Match { arms, .. } => arms
            .iter()
            .find_map(|a| infer_eval_expr_ty(&a.body, var_tys, ctx)),
        Expr::Region { body, .. } | Expr::Provide { body, .. } | Expr::Block(body) => {
            infer_eval_block_ty(body, var_tys, ctx)
        }
        _ => None,
    }
}

fn infer_eval_block_ty(
    block: &Block,
    outer_tys: &BTreeMap<String, TypeExpr>,
    ctx: &EvalCtx<'_>,
) -> Option<TypeExpr> {
    let mut local_tys = outer_tys.clone();
    for stmt in &block.stmts {
        if let Stmt::Let {
            name, ty, value, ..
        } = stmt
            && let Some(t) = ty
                .clone()
                .or_else(|| infer_eval_expr_ty(value, &local_tys, ctx))
        {
            local_tys.insert(name.clone(), t);
        }
    }
    if let Some(tail) = &block.tail_expr {
        return infer_eval_expr_ty(tail, &local_tys, ctx);
    }
    if let Some(Stmt::If {
        then_block,
        else_block: Some(eb),
        ..
    }) = block.stmts.last()
        && then_block.tail_expr.is_some()
        && eb.tail_expr.is_some()
    {
        return infer_eval_block_ty(then_block, &local_tys, ctx)
            .or_else(|| infer_eval_block_ty(eb, &local_tys, ctx));
    }
    Some(TypeExpr::unit())
}

fn eval_env_get(name: &str, env: &BTreeMap<String, EvalValue>, ctx: &EvalCtx<'_>) -> Option<EvalValue> {
    if let Some(&cid) = ctx.active_cells.get(name) {
        return ctx.cells.get(cid).cloned();
    }
    env.get(name).cloned()
}

fn eval_env_set(
    name: &str,
    val: EvalValue,
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
) {
    if let Some(&cid) = ctx.active_cells.get(name)
        && let Some(slot) = ctx.cells.get_mut(cid)
    {
        *slot = val.clone();
    }
    env.insert(name.to_string(), val);
}

fn collect_clause_free_vars(clause: &HandlerOpClause, out: &mut BTreeSet<String>) {
    let mut bound: BTreeSet<String> = clause.params.iter().map(|p| p.name.clone()).collect();
    collect_free_vars_block_eval(&clause.body, &mut bound, out);
}

fn collect_free_vars_block_eval(
    block: &Block,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut inner = bound.clone();
    for s in &block.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_free_vars_expr_eval(value, &inner, out);
                inner.insert(name.clone());
            }
            Stmt::LetTuple {
                bindings, value, ..
            } => {
                collect_free_vars_expr_eval(value, &inner, out);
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
                collect_free_vars_expr_eval(value, &inner, out);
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
                collect_free_vars_expr_eval(index, &inner, out);
                collect_free_vars_expr_eval(value, &inner, out);
            }
            Stmt::FieldAssign { target, value, .. } => {
                if !inner.contains(target) {
                    out.insert(target.clone());
                }
                collect_free_vars_expr_eval(value, &inner, out);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::ProofBlock { .. } => {}
            Stmt::Return { value, .. } | Stmt::Expr { expr: value, .. } => {
                collect_free_vars_expr_eval(value, &inner, out);
            }
            Stmt::Defer {
                binding,
                cleanup,
                body,
                ..
            } => {
                if !inner.contains(binding) {
                    out.insert(binding.clone());
                }
                collect_free_vars_expr_eval(cleanup, &inner, out);
                collect_free_vars_block_eval(body, &mut inner, out);
            }
            Stmt::For {
                var,
                start,
                end,
                body,
                ..
            } => {
                collect_free_vars_expr_eval(start, &inner, out);
                collect_free_vars_expr_eval(end, &inner, out);
                let mut lb = inner.clone();
                lb.insert(var.clone());
                collect_free_vars_block_eval(body, &mut lb, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_free_vars_expr_eval(cond, &inner, out);
                collect_free_vars_block_eval(body, &mut inner, out);
            }
            Stmt::Loop { body, .. } => collect_free_vars_block_eval(body, &mut inner, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_free_vars_expr_eval(cond, &inner, out);
                collect_free_vars_block_eval(then_block, &mut inner, out);
                if let Some(eb) = else_block {
                    collect_free_vars_block_eval(eb, &mut inner, out);
                }
            }
            Stmt::ObsBlock { exprs, .. } => {
                for e in exprs {
                    collect_free_vars_expr_eval(e, &inner, out);
                }
            }
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_free_vars_expr_eval(tail, &inner, out);
    }
}

fn collect_free_vars_expr_eval(
    expr: &Expr,
    bound: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Var(name, _) => {
            if !bound.contains(name) && !name.contains("::") {
                out.insert(name.clone());
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_free_vars_expr_eval(lhs, bound, out);
            collect_free_vars_expr_eval(rhs, bound, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => collect_free_vars_expr_eval(operand, bound, out),
        Expr::Index { base, index, .. } => {
            collect_free_vars_expr_eval(base, bound, out);
            collect_free_vars_expr_eval(index, bound, out);
        }
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::ObsProbe { args, .. }
        | Expr::ObsDiagram { args, .. } => {
            for a in args {
                collect_free_vars_expr_eval(a, bound, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_free_vars_expr_eval(receiver, bound, out);
            for a in args {
                collect_free_vars_expr_eval(a, bound, out);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_free_vars_expr_eval(b, bound, out);
            }
            for (_, v) in fields {
                collect_free_vars_expr_eval(v, bound, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_free_vars_expr_eval(scrutinee, bound, out);
            for arm in arms {
                let mut ab = bound.clone();
                collect_pattern_vars_eval(&arm.pattern, &mut ab);
                if let Some(g) = &arm.guard {
                    collect_free_vars_expr_eval(g, &ab, out);
                }
                collect_free_vars_expr_eval(&arm.body, &ab, out);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            let mut b = bound.clone();
            collect_free_vars_block_eval(body, &mut b, out);
        }
        Expr::Provide {
            cap_name,
            clauses,
            body,
            ..
        } => {
            for c in clauses {
                let mut cb = bound.clone();
                for p in &c.params {
                    cb.insert(p.name.clone());
                }
                collect_free_vars_block_eval(&c.body, &mut cb, out);
            }
            let mut b = bound.clone();
            b.insert(cap_name.clone());
            collect_free_vars_block_eval(body, &mut b, out);
        }
        Expr::Perform { cap, args, .. } => {
            if !bound.contains(cap) {
                out.insert(cap.clone());
            }
            for a in args {
                collect_free_vars_expr_eval(a, bound, out);
            }
        }
        Expr::Closure { params, body, .. } => {
            let mut cb = bound.clone();
            for p in params {
                cb.insert(p.name.clone());
            }
            collect_free_vars_expr_eval(body, &cb, out);
        }
        Expr::Forall { var, body, .. } | Expr::Exists { var, body, .. } => {
            let mut cb = bound.clone();
            cb.insert(var.clone());
            collect_free_vars_expr_eval(body, &cb, out);
        }
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _) => {}
    }
}

fn collect_pattern_vars_eval(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Var(v, _) if v != "_" => {
            out.insert(v.clone());
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_vars_eval(p, out);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_vars_eval(p, out);
            }
        }
        Pattern::Enum { fields, .. } => {
            for p in fields {
                collect_pattern_vars_eval(p, out);
            }
        }
        _ => {}
    }
}

fn eval_block(
    block: &Block,
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
    let stmt_count = block.stmts.len();
    for (stmt_idx, stmt) in block.stmts.iter().enumerate() {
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
                // Local `let` shadows any outer active cell of the same name inside this scope.
                ctx.active_cells.remove(name);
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
                        ctx.active_cells.remove(&b.name);
                        env.insert(b.name.clone(), elem);
                    }
                }
            }
            Stmt::Assign { name, value, .. } => {
                let v = eval_expr(value, env, ctx, fuel)?;
                eval_env_set(name, v, env, ctx);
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
                let mut cur = eval_env_get(target, env, ctx).ok_or_else(|| {
                    eval_err(format!("unbound variable `{target}` in index assignment"))
                })?;
                match &mut cur {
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
                eval_env_set(target, cur, env, ctx);
            }
            Stmt::FieldAssign {
                target,
                field,
                value,
                ..
            } => {
                let val = eval_expr(value, env, ctx, fuel)?;
                let mut cur = eval_env_get(target, env, ctx).ok_or_else(|| {
                    eval_err(format!("unbound variable `{target}` in field assignment"))
                })?;
                match &mut cur {
                    EvalValue::Struct { name, fields } => {
                        if !fields.contains_key(field) {
                            return Err(eval_err(format!(
                                "unknown field `.{field}` on struct `{name}`"
                            )));
                        }
                        fields.insert(field.clone(), val);
                    }
                    other => {
                        return Err(eval_err(format!(
                            "cannot field-assign `{target}.{field}` on value `{other}`"
                        )));
                    }
                }
                eval_env_set(target, cur, env, ctx);
            }
            Stmt::Break { .. } => return Err(EvalErr::Break),
            Stmt::Continue { .. } => return Err(EvalErr::Continue),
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
                let prev_cell = ctx.active_cells.remove(var);
                let mut cur = s;
                let mut loop_res: Result<(), EvalErr> = Ok(());
                while if *inclusive { cur <= e } else { cur < e } {
                    env.insert(var.clone(), EvalValue::Int(cur));
                    match eval_block(body, env, ctx, fuel) {
                        Ok(_) | Err(EvalErr::Continue) => {}
                        Err(EvalErr::Break) => break,
                        Err(err) => {
                            loop_res = Err(err);
                            break;
                        }
                    }
                    match cur.checked_add(1) {
                        Some(next) => cur = next,
                        None => {
                            loop_res = Err(eval_err("integer overflow in `for` loop"));
                            break;
                        }
                    }
                }
                if let Some(cid) = prev_cell {
                    ctx.active_cells.insert(var.clone(), cid);
                }
                match prev {
                    Some(old) => {
                        env.insert(var.clone(), old);
                    }
                    None => {
                        env.remove(var);
                    }
                }
                loop_res?;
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
                    match eval_block(body, env, ctx, fuel) {
                        Ok(_) | Err(EvalErr::Continue) => {}
                        Err(EvalErr::Break) => break,
                        Err(err) => return Err(err),
                    }
                }
            }
            Stmt::Loop { body, .. } => loop {
                if *fuel == 0 {
                    return Err(eval_err("pure evaluator exceeded step fuel in `loop`"));
                }
                *fuel -= 1;
                match eval_block(body, env, ctx, fuel) {
                    Ok(_) | Err(EvalErr::Continue) => {}
                    Err(EvalErr::Break) => break,
                    Err(err) => return Err(err),
                }
            },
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
                let is_tail_if = stmt_idx + 1 == stmt_count
                    && block.tail_expr.is_none()
                    && else_block.is_some();
                if b {
                    let v = eval_block(then_block, env, ctx, fuel)?;
                    if is_tail_if {
                        return Ok(v);
                    }
                } else if let Some(eb) = else_block {
                    let v = eval_block(eb, env, ctx, fuel)?;
                    if is_tail_if {
                        return Ok(v);
                    }
                }
            }
            Stmt::Defer { cleanup, body, .. } => match eval_block(body, env, ctx, fuel) {
                Ok(v) => {
                    // Normal scope completion: abort-only `defer` cleanup MUST NOT run!
                    if stmt_idx + 1 == stmt_count && block.tail_expr.is_none() {
                        return Ok(v);
                    }
                }
                Err(EvalErr::Return(v)) => {
                    // Normal return: abort-only `defer` cleanup MUST NOT run!
                    return Err(EvalErr::Return(v));
                }
                Err(EvalErr::Break) => return Err(EvalErr::Break),
                Err(EvalErr::Continue) => return Err(EvalErr::Continue),
                Err(EvalErr::Abort(ab)) => {
                    // Abnormal abortive exit: run `cleanup` ONCE (LIFO across nested defers) and propagate!
                    let _ = eval_expr(cleanup, env, ctx, fuel)?;
                    return Err(EvalErr::Abort(ab));
                }
                Err(other) => return Err(other),
            },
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
            if let Some(v) = eval_env_get(name, env, ctx) {
                Ok(v)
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
            if callee == "ct_eq" && args.len() == 2 {
                let (a, b) = (eval_expr(&args[0], env, ctx, fuel)?, eval_expr(&args[1], env, ctx, fuel)?);
                return Ok(EvalValue::Bool(a == b));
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
            if matches!(
                callee.as_str(),
                "resume"
                    | "read_file"
                    | "write_file"
                    | "str_len"
                    | "str_byte_at"
                    | "str_slice"
                    | "str_concat"
                    | "str_eq"
                    | "vec_new"
                    | "vec_push"
                    | "vec_pop"
                    | "vec_len"
                    | "vec_get"
                    | "vec_set"
                    | "force"
                    | "range"
                    | "filter"
                    | "map"
                    | "take"
                    | "fold"
                    | "sum"
            ) {
                return eval_extended_builtin(callee, args, env, ctx, fuel);
            }
            if let Some(EvalValue::Closure(callable)) = eval_env_get(callee, env, ctx) {
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(eval_expr(a, env, ctx, fuel)?);
                }
                return eval_apply_callable(&callable, eval_args, ctx, fuel);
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
                if ctx.call_depth >= MAX_EVAL_CALL_DEPTH {
                    return Err(eval_err(format!(
                        "evaluator exceeded call depth {MAX_EVAL_CALL_DEPTH} in `{callee}`"
                    )));
                }
                let saved_caps = std::mem::replace(&mut ctx.cap_bindings, callee_caps);
                let saved_cells = std::mem::take(&mut ctx.active_cells);
                ctx.call_depth += 1;
                let res = eval_block(&target_fn.body, &mut call_env, ctx, fuel);
                ctx.call_depth -= 1;
                ctx.active_cells = saved_cells;
                ctx.cap_bindings = saved_caps;
                return match res {
                    Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
                    Err(other) => Err(other),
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
                    _ => default_value_for_type_in_ctx(&ef.ret_ty, ctx, 0),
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
        Expr::StructLit {
            name, fields, base, ..
        } => {
            let mut map = if let Some(base_expr) = base {
                match eval_expr(base_expr, env, ctx, fuel)? {
                    EvalValue::Struct {
                        name: bname,
                        fields: bfields,
                    } if bname == *name => bfields,
                    other => {
                        return Err(eval_err(format!(
                            "struct update `{name} {{ .. }}` expected `{name}`, got {other}"
                        )));
                    }
                }
            } else {
                BTreeMap::new()
            };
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
            clauses,
            body,
            ..
        } => eval_provide_expr(cap_name, effect_name, clauses, body, env, ctx, fuel),
        Expr::Perform { cap, op, args, .. } => eval_perform_expr(cap, op, args, env, ctx, fuel),
        Expr::Closure { params, body, .. } => eval_closure_expr(params, body, env, ctx),
        Expr::Lazy { body, .. } => eval_lazy_expr(body, env, ctx),
        Expr::Block(body) => eval_block(body, env, ctx, fuel),
        other => Err(eval_err(format!(
            "pure evaluator does not execute `{other}`"
        ))),
    }
}

#[inline(never)]
fn eval_closure_expr(
    params: &[crate::lang::ast::Param],
    body: &Expr,
    env: &BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
) -> Result<EvalValue, EvalErr> {
    let mut bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
    let mut free = BTreeSet::new();
    collect_free_vars_expr_eval(body, &bound, &mut free);
    let mut mutated = BTreeSet::new();
    collect_mutated_vars_expr_eval(body, &mut bound, &mut mutated);
    let mut captured_env = BTreeMap::new();
    let mut captured_cells = BTreeMap::new();
    for v in free {
        if let Some(&cid) = ctx.active_cells.get(&v) {
            captured_cells.insert(v.clone(), cid);
            if let Some(val) = ctx.cells.get(cid).cloned() {
                captured_env.insert(v, val);
            }
        } else if let Some(val) = env.get(&v).cloned() {
            if mutated.contains(&v) {
                let cid = ctx.cells.len();
                ctx.cells.push(val.clone());
                ctx.active_cells.insert(v.clone(), cid);
                captured_cells.insert(v.clone(), cid);
            }
            captured_env.insert(v, val);
        }
    }
    Ok(EvalValue::Closure(Box::new(EvalCallable::Closure(
        Box::new(EvalClosureData {
            params: params.iter().map(|p| p.name.clone()).collect(),
            body: body.clone(),
            captured_env,
            captured_cells,
            captured_caps: ctx.cap_bindings.clone(),
        }),
    ))))
}

#[inline(never)]
fn eval_lazy_expr(
    body: &Expr,
    env: &BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
) -> Result<EvalValue, EvalErr> {
    let mut bound = BTreeSet::new();
    let mut free = BTreeSet::new();
    collect_free_vars_expr_eval(body, &bound, &mut free);
    let mut mutated = BTreeSet::new();
    collect_mutated_vars_expr_eval(body, &mut bound, &mut mutated);
    let mut captured_env = BTreeMap::new();
    let mut captured_cells = BTreeMap::new();
    for v in free {
        if let Some(&cid) = ctx.active_cells.get(&v) {
            captured_cells.insert(v.clone(), cid);
            if let Some(val) = ctx.cells.get(cid).cloned() {
                captured_env.insert(v, val);
            }
        } else if let Some(val) = env.get(&v).cloned() {
            if mutated.contains(&v) {
                let cid = ctx.cells.len();
                ctx.cells.push(val.clone());
                ctx.active_cells.insert(v.clone(), cid);
                captured_cells.insert(v.clone(), cid);
            }
            captured_env.insert(v, val);
        }
    }
    let id = ctx.lazies.len();
    ctx.lazies.push(LazyState::Unevaluated {
        body: body.clone(),
        captured_env,
        captured_cells,
        captured_caps: ctx.cap_bindings.clone(),
    });
    Ok(EvalValue::Lazy(id))
}

#[inline(never)]
fn eval_extended_builtin(
    callee: &str,
    args: &[Expr],
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
    if callee == "resume" {
        let arg_val = if args.is_empty() {
            EvalValue::Unit
        } else if args.len() == 1 {
            eval_expr(&args[0], env, ctx, fuel)?
        } else {
            return Err(eval_err(format!(
                "`resume` expected at most 1 arg, got {}",
                args.len()
            )));
        };
        let Some(active) = ctx.active_resumes.last().cloned() else {
            return Err(eval_err("`resume` called outside a handler clause"));
        };
        return match active {
            ActiveResume::LinearOneShot => Ok(arg_val),
            ActiveResume::Multishot {
                handler_id,
                cap_name,
                effect_name,
                clauses,
                body,
                base_env,
                base_cells,
                mut prefix,
            } => {
                prefix.push(arg_val);
                eval_multishot_provide(
                    handler_id,
                    &cap_name,
                    &effect_name,
                    &clauses,
                    &body,
                    &base_env,
                    &base_cells,
                    prefix,
                    ctx,
                    fuel,
                )
            }
        };
    }
    if callee == "read_file" && args.len() == 1 {
        return match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Str(path) => {
                let content = std::fs::read_to_string(&path).unwrap_or_default();
                Ok(EvalValue::Str(content))
            }
            other => Err(eval_err(format!("read_file expected String, got {other}"))),
        };
    }
    if callee == "write_file" && args.len() == 2 {
        let path = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!(
                    "write_file path expected String, got {other}"
                )));
            }
        };
        let content = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!(
                    "write_file content expected String, got {other}"
                )));
            }
        };
        return Ok(EvalValue::Bool(std::fs::write(&path, &content).is_ok()));
    }
    if callee == "str_len" && args.len() == 1 {
        return match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Str(s) => Ok(EvalValue::Int(s.len() as i128)),
            other => Err(eval_err(format!("str_len expected String, got {other}"))),
        };
    }
    if callee == "str_byte_at" && args.len() == 2 {
        let s = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!(
                    "str_byte_at expected String, got {other}"
                )));
            }
        };
        let idx = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Int(n) => n,
            other => {
                return Err(eval_err(format!(
                    "str_byte_at index expected Int, got {other}"
                )));
            }
        };
        let out = if idx < 0 {
            -1
        } else {
            s.as_bytes()
                .get(idx as usize)
                .map(|&b| i128::from(b))
                .unwrap_or(-1)
        };
        return Ok(EvalValue::Int(out));
    }
    if callee == "str_slice" && args.len() == 3 {
        let s = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!("str_slice expected String, got {other}")));
            }
        };
        let lo = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Int(n) => n.max(0) as usize,
            other => {
                return Err(eval_err(format!("str_slice lo expected Int, got {other}")));
            }
        };
        let hi = match eval_expr(&args[2], env, ctx, fuel)? {
            EvalValue::Int(n) => n.max(0) as usize,
            other => {
                return Err(eval_err(format!("str_slice hi expected Int, got {other}")));
            }
        };
        let len = s.len();
        let lo = lo.min(len);
        let hi = hi.min(len).max(lo);
        return Ok(EvalValue::Str(
            String::from_utf8_lossy(&s.as_bytes()[lo..hi]).into_owned(),
        ));
    }
    if callee == "str_concat" && args.len() == 2 {
        let a = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!(
                    "str_concat arg 1 expected String, got {other}"
                )));
            }
        };
        let b = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!(
                    "str_concat arg 2 expected String, got {other}"
                )));
            }
        };
        return Ok(EvalValue::Str(format!("{a}{b}")));
    }
    if callee == "str_eq" && args.len() == 2 {
        let a = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!(
                    "str_eq arg 1 expected String, got {other}"
                )));
            }
        };
        let b = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Str(s) => s,
            other => {
                return Err(eval_err(format!(
                    "str_eq arg 2 expected String, got {other}"
                )));
            }
        };
        return Ok(EvalValue::Bool(a == b));
    }
    if callee == "vec_new" && args.is_empty() {
        return Ok(EvalValue::Array(Vec::new()));
    }
    if callee == "vec_push" && args.len() == 2 {
        let mut elems = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Array(v) => v,
            other => {
                return Err(eval_err(format!("vec_push expected Vec/Array, got {other}")));
            }
        };
        let val = eval_expr(&args[1], env, ctx, fuel)?;
        elems.push(val);
        return Ok(EvalValue::Array(elems));
    }
    if callee == "vec_pop" && args.len() == 1 {
        let mut elems = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Array(v) => v,
            other => {
                return Err(eval_err(format!("vec_pop expected Vec/Array, got {other}")));
            }
        };
        let popped = elems.pop().unwrap_or(EvalValue::Int(0));
        return Ok(EvalValue::Tuple(vec![EvalValue::Array(elems), popped]));
    }
    if callee == "vec_len" && args.len() == 1 {
        return match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Array(v) => Ok(EvalValue::Int(v.len() as i128)),
            other => Err(eval_err(format!("vec_len expected Vec/Array, got {other}"))),
        };
    }
    if callee == "vec_get" && args.len() == 2 {
        let elems = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Array(v) => v,
            other => {
                return Err(eval_err(format!("vec_get expected Vec/Array, got {other}")));
            }
        };
        let idx = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Int(n) if n >= 0 => n as usize,
            other => {
                return Err(eval_err(format!(
                    "vec_get index expected Int >= 0, got {other}"
                )));
            }
        };
        return elems.get(idx).cloned().ok_or_else(|| {
            eval_err(format!(
                "vec_get index {idx} out of bounds (len {})",
                elems.len()
            ))
        });
    }
    if callee == "vec_set" && args.len() == 3 {
        let mut elems = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Array(v) => v,
            other => {
                return Err(eval_err(format!("vec_set expected Vec/Array, got {other}")));
            }
        };
        let idx = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Int(n) if n >= 0 => n as usize,
            other => {
                return Err(eval_err(format!(
                    "vec_set index expected Int >= 0, got {other}"
                )));
            }
        };
        let val = eval_expr(&args[2], env, ctx, fuel)?;
        let len = elems.len();
        let slot = elems.get_mut(idx).ok_or_else(|| {
            eval_err(format!("vec_set index {idx} out of bounds (len {len})"))
        })?;
        *slot = val;
        return Ok(EvalValue::Array(elems));
    }
    if callee == "force" && args.len() == 1 {
        let id = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Lazy(id) => id,
            other => return Err(eval_err(format!("force expected Lazy<T>, got {other}"))),
        };
        let state = ctx
            .lazies
            .get(id)
            .cloned()
            .ok_or_else(|| eval_err(format!("invalid lazy thunk id #{id}")))?;
        return match state {
            LazyState::Evaluated(v) => Ok(v),
            LazyState::Unevaluated {
                body,
                mut captured_env,
                captured_cells,
                captured_caps,
            } => {
                let mut merged_cells = ctx.active_cells.clone();
                for (k, v) in captured_cells {
                    merged_cells.insert(k, v);
                }
                let saved_cells = std::mem::replace(&mut ctx.active_cells, merged_cells);
                let saved_caps = std::mem::replace(&mut ctx.cap_bindings, captured_caps);
                let res = eval_expr(&body, &mut captured_env, ctx, fuel);
                ctx.active_cells = saved_cells;
                ctx.cap_bindings = saved_caps;
                let val = match res {
                    Ok(v) | Err(EvalErr::Return(v)) => v,
                    Err(other) => return Err(other),
                };
                if let Some(slot) = ctx.lazies.get_mut(id) {
                    *slot = LazyState::Evaluated(val.clone());
                }
                Ok(val)
            }
        };
    }
    if callee == "range" && args.len() == 2 {
        let lo = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Int(n) => n,
            other => return Err(eval_err(format!("range start expected Int, got {other}"))),
        };
        let hi = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Int(n) => n,
            other => return Err(eval_err(format!("range end expected Int, got {other}"))),
        };
        return Ok(EvalValue::Stream(Box::new(EvalStream::Range {
            cur: lo,
            end: hi,
        })));
    }
    if callee == "filter" && args.len() == 2 {
        let inner = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Stream(s) => s,
            other => return Err(eval_err(format!("filter expected Stream, got {other}"))),
        };
        let pred = eval_callable_arg(&args[1], env, ctx, fuel)?;
        return Ok(EvalValue::Stream(Box::new(EvalStream::Filter {
            inner,
            pred: Box::new(pred),
        })));
    }
    if callee == "map" && args.len() == 2 {
        let inner = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Stream(s) => s,
            other => return Err(eval_err(format!("map expected Stream, got {other}"))),
        };
        let func = eval_callable_arg(&args[1], env, ctx, fuel)?;
        return Ok(EvalValue::Stream(Box::new(EvalStream::Map {
            inner,
            func: Box::new(func),
        })));
    }
    if callee == "take" && args.len() == 2 {
        let inner = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Stream(s) => s,
            other => return Err(eval_err(format!("take expected Stream, got {other}"))),
        };
        let n = match eval_expr(&args[1], env, ctx, fuel)? {
            EvalValue::Int(n) => if n <= 0 { 0 } else { n as usize },
            other => return Err(eval_err(format!("take count expected Int, got {other}"))),
        };
        return Ok(EvalValue::Stream(Box::new(EvalStream::Take {
            inner,
            remaining: n,
        })));
    }
    if callee == "fold" && args.len() == 3 {
        let mut stream = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Stream(s) => *s,
            other => return Err(eval_err(format!("fold expected Stream, got {other}"))),
        };
        let mut acc = eval_expr(&args[1], env, ctx, fuel)?;
        let step = eval_callable_arg(&args[2], env, ctx, fuel)?;
        while let Some(item) = stream_next(&mut stream, ctx, fuel)? {
            acc = eval_apply_callable(&step, vec![acc, item], ctx, fuel)?;
        }
        return Ok(acc);
    }
    if callee == "sum" && args.len() == 1 {
        let mut stream = match eval_expr(&args[0], env, ctx, fuel)? {
            EvalValue::Stream(s) => *s,
            other => return Err(eval_err(format!("sum expected Stream, got {other}"))),
        };
        let mut acc_int: i128 = 0;
        let mut acc_float: Option<f64> = None;
        while let Some(item) = stream_next(&mut stream, ctx, fuel)? {
            match item {
                EvalValue::Int(n) => {
                    if let Some(ref mut af) = acc_float {
                        *af += n as f64;
                    } else {
                        acc_int = acc_int
                            .checked_add(n)
                            .ok_or_else(|| eval_err("integer overflow in sum"))?;
                    }
                }
                EvalValue::Float(x) => {
                    let cur = acc_float.unwrap_or(acc_int as f64);
                    acc_float = Some(cur + x);
                }
                other => {
                    return Err(eval_err(format!(
                        "sum expected numeric stream element, got {other}"
                    )));
                }
            }
        }
        return match acc_float {
            Some(f) => Ok(EvalValue::Float(f)),
            None => Ok(EvalValue::Int(acc_int)),
        };
    }
    Err(eval_err(format!("invalid arity for builtin `{callee}`")))
}

fn eval_callable_arg(
    expr: &Expr,
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalCallable, EvalErr> {
    if let Expr::Var(name, _) = expr
        && eval_env_get(name, env, ctx).is_none()
        && ctx.fns.contains_key(name)
    {
        return Ok(EvalCallable::NamedFn(name.clone()));
    }
    match eval_expr(expr, env, ctx, fuel)? {
        EvalValue::Closure(c) => Ok(*c),
        other => Err(eval_err(format!(
            "expected closure or function name, got {other}"
        ))),
    }
}

fn eval_apply_callable(
    callable: &EvalCallable,
    arg_vals: Vec<EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
    if *fuel == 0 {
        return Err(eval_err("fuel exhausted while calling closure"));
    }
    *fuel -= 1;
    match callable {
        EvalCallable::Closure(data) => {
            let EvalClosureData {
                params,
                body,
                captured_env,
                captured_cells,
                captured_caps,
            } = data.as_ref();
            if params.len() != arg_vals.len() {
                return Err(eval_err(format!(
                    "closure expected {} arg(s), got {}",
                    params.len(),
                    arg_vals.len()
                )));
            }
            let mut call_env = captured_env.clone();
            let mut merged_cells = ctx.active_cells.clone();
            for (k, v) in captured_cells {
                merged_cells.insert(k.clone(), *v);
            }
            for (p, v) in params.iter().zip(arg_vals) {
                merged_cells.remove(p);
                call_env.insert(p.clone(), v);
            }
            let saved_cells = std::mem::replace(&mut ctx.active_cells, merged_cells);
            let saved_caps = std::mem::replace(&mut ctx.cap_bindings, captured_caps.clone());
            let res = eval_expr(body, &mut call_env, ctx, fuel);
            ctx.active_cells = saved_cells;
            ctx.cap_bindings = saved_caps;
            match res {
                Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
                Err(other) => Err(other),
            }
        }
        EvalCallable::NamedFn(callee) => {
            let target_fn = ctx
                .fns
                .get(callee)
                .ok_or_else(|| eval_err(format!("unknown function `{callee}`")))?;
            if target_fn.params.len() != arg_vals.len() {
                return Err(eval_err(format!(
                    "function `{callee}` expected {} arg(s), got {}",
                    target_fn.params.len(),
                    arg_vals.len()
                )));
            }
            let mut call_env = BTreeMap::new();
            for (param, val) in target_fn.params.iter().zip(arg_vals) {
                call_env.insert(param.name.clone(), val);
            }
            let saved_caps = std::mem::take(&mut ctx.cap_bindings);
            let saved_cells = std::mem::take(&mut ctx.active_cells);
            let res = eval_block(&target_fn.body, &mut call_env, ctx, fuel);
            ctx.active_cells = saved_cells;
            ctx.cap_bindings = saved_caps;
            match res {
                Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
                Err(other) => Err(other),
            }
        }
    }
}

fn stream_next(
    stream: &mut EvalStream,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<Option<EvalValue>, EvalErr> {
    if *fuel == 0 {
        return Err(eval_err("fuel exhausted while pulling from lazy stream"));
    }
    *fuel -= 1;
    match stream {
        EvalStream::Range { cur, end } => {
            if *cur < *end {
                let v = *cur;
                *cur += 1;
                Ok(Some(EvalValue::Int(v)))
            } else {
                Ok(None)
            }
        }
        EvalStream::Take { inner, remaining } => {
            if *remaining == 0 {
                return Ok(None);
            }
            match stream_next(inner, ctx, fuel)? {
                Some(v) => {
                    *remaining -= 1;
                    Ok(Some(v))
                }
                None => Ok(None),
            }
        }
        EvalStream::Filter { inner, pred } => loop {
            let Some(v) = stream_next(inner, ctx, fuel)? else {
                return Ok(None);
            };
            match eval_apply_callable(pred, vec![v.clone()], ctx, fuel)? {
                EvalValue::Bool(true) => return Ok(Some(v)),
                EvalValue::Bool(false) => continue,
                other => {
                    return Err(eval_err(format!(
                        "filter predicate expected Bool, got {other}"
                    )));
                }
            }
        },
        EvalStream::Map { inner, func } => {
            let Some(v) = stream_next(inner, ctx, fuel)? else {
                return Ok(None);
            };
            let mapped = eval_apply_callable(func, vec![v], ctx, fuel)?;
            Ok(Some(mapped))
        }
    }
}

fn collect_mutated_vars_block_eval(
    block: &Block,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut inner = bound.clone();
    for s in &block.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_mutated_vars_expr_eval(value, &mut inner, out);
                inner.insert(name.clone());
            }
            Stmt::LetTuple {
                bindings, value, ..
            } => {
                collect_mutated_vars_expr_eval(value, &mut inner, out);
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
                collect_mutated_vars_expr_eval(value, &mut inner, out);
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
                collect_mutated_vars_expr_eval(index, &mut inner, out);
                collect_mutated_vars_expr_eval(value, &mut inner, out);
            }
            Stmt::FieldAssign { target, value, .. } => {
                if !inner.contains(target) {
                    out.insert(target.clone());
                }
                collect_mutated_vars_expr_eval(value, &mut inner, out);
            }
            Stmt::Return { value, .. } | Stmt::Expr { expr: value, .. } => {
                collect_mutated_vars_expr_eval(value, &mut inner, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_mutated_vars_expr_eval(cleanup, &mut inner, out);
                collect_mutated_vars_block_eval(body, &mut inner, out);
            }
            Stmt::For {
                var,
                start,
                end,
                body,
                ..
            } => {
                collect_mutated_vars_expr_eval(start, &mut inner, out);
                collect_mutated_vars_expr_eval(end, &mut inner, out);
                let mut fb = inner.clone();
                fb.insert(var.clone());
                collect_mutated_vars_block_eval(body, &mut fb, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_mutated_vars_expr_eval(cond, &mut inner, out);
                collect_mutated_vars_block_eval(body, &mut inner, out);
            }
            Stmt::Loop { body, .. } => collect_mutated_vars_block_eval(body, &mut inner, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_mutated_vars_expr_eval(cond, &mut inner, out);
                collect_mutated_vars_block_eval(then_block, &mut inner, out);
                if let Some(eb) = else_block {
                    collect_mutated_vars_block_eval(eb, &mut inner, out);
                }
            }
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::ObsBlock { .. } => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_mutated_vars_expr_eval(tail, &mut inner, out);
    }
}

fn collect_mutated_vars_expr_eval(
    expr: &Expr,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Block(b) | Expr::Region { body: b, .. } => {
            collect_mutated_vars_block_eval(b, bound, out);
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                let mut cb = bound.clone();
                for p in &c.params {
                    cb.insert(p.name.clone());
                }
                collect_mutated_vars_block_eval(&c.body, &mut cb, out);
            }
            collect_mutated_vars_block_eval(body, bound, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_mutated_vars_expr_eval(lhs, bound, out);
            collect_mutated_vars_expr_eval(rhs, bound, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => {
            collect_mutated_vars_expr_eval(operand, bound, out);
        }
        Expr::Index { base, index, .. } => {
            collect_mutated_vars_expr_eval(base, bound, out);
            collect_mutated_vars_expr_eval(index, bound, out);
        }
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => {
            for a in args {
                collect_mutated_vars_expr_eval(a, bound, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_mutated_vars_expr_eval(receiver, bound, out);
            for a in args {
                collect_mutated_vars_expr_eval(a, bound, out);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_mutated_vars_expr_eval(b, bound, out);
            }
            for (_, v) in fields {
                collect_mutated_vars_expr_eval(v, bound, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_mutated_vars_expr_eval(scrutinee, bound, out);
            for arm in arms {
                let mut ab = bound.clone();
                collect_pattern_vars_eval(&arm.pattern, &mut ab);
                if let Some(g) = &arm.guard {
                    collect_mutated_vars_expr_eval(g, &mut ab, out);
                }
                collect_mutated_vars_expr_eval(&arm.body, &mut ab, out);
            }
        }
        Expr::Closure { params, body, .. } => {
            let mut cb = bound.clone();
            for p in params {
                cb.insert(p.name.clone());
            }
            collect_mutated_vars_expr_eval(body, &mut cb, out);
        }
        _ => {}
    }
}

#[inline(never)]
fn eval_provide_expr(
    cap_name: &str,
    effect_name: &str,
    clauses: &[HandlerOpClause],
    body: &Block,
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
    let cfl = ctx.effect_cfl(effect_name);
    let mut captured_cells = BTreeMap::new();
    let mut saved_outer_cells: Vec<(String, Option<usize>)> = Vec::new();
    if !clauses.is_empty() {
        let mut free_vars = BTreeSet::new();
        for c in clauses {
            collect_clause_free_vars(c, &mut free_vars);
        }
        for v in free_vars {
            if let Some(&existing_cid) = ctx.active_cells.get(&v) {
                captured_cells.insert(v, existing_cid);
            } else if let Some(val) = env.get(&v).cloned() {
                let cid = ctx.cells.len();
                ctx.cells.push(val);
                let prev = ctx.active_cells.insert(v.clone(), cid);
                saved_outer_cells.push((v.clone(), prev));
                captured_cells.insert(v, cid);
            }
        }
    }
    let hid = ctx.handlers.len();
    ctx.handlers.push(EvalHandlerState {
        effect: effect_name.to_string(),
        cfl,
        resumes: 0,
        fair_turn: 0,
        aborts: 0,
        clauses: clauses.to_vec(),
        captured_cells: captured_cells.clone(),
        replay_prefix: None,
    });

    let res = if cfl == ControlFlowLinearity::Multishot && !clauses.is_empty() {
        let base_env = env.clone();
        let base_cells = ctx.active_cells.clone();
        eval_multishot_provide(
            hid,
            cap_name,
            effect_name,
            clauses,
            body,
            &base_env,
            &base_cells,
            Vec::new(),
            ctx,
            fuel,
        )
    } else {
        let prev_cap = ctx.cap_bindings.insert(cap_name.to_string(), hid);
        let prev_env = env.insert(cap_name.to_string(), EvalValue::Unit);
        let prev_cap_cell = ctx.active_cells.remove(cap_name);
        let body_res = eval_block(body, env, ctx, fuel);
        if let Some(cid) = prev_cap_cell {
            ctx.active_cells.insert(cap_name.to_string(), cid);
        }
        match prev_cap {
            Some(old) => {
                ctx.cap_bindings.insert(cap_name.to_string(), old);
            }
            None => {
                ctx.cap_bindings.remove(cap_name);
            }
        }
        match prev_env {
            Some(old) => {
                env.insert(cap_name.to_string(), old);
            }
            None => {
                env.remove(cap_name);
            }
        }
        match body_res {
            Ok(v) => Ok(v),
            Err(EvalErr::Abort(ab_box)) if ab_box.abort.effect == effect_name => {
                let EvalAbortErr {
                    abort: ab,
                    handler_id,
                    args,
                } = *ab_box;
                if handler_id == hid
                    && let Some(clause) = clauses.iter().find(|c| c.name == ab.op)
                {
                    let mut clause_env = env.clone();
                    let saved_cells = ctx.active_cells.clone();
                    for (p, v) in clause.params.iter().zip(args) {
                        ctx.active_cells.remove(&p.name);
                        clause_env.insert(p.name.clone(), v);
                    }
                    let c_res = eval_block(&clause.body, &mut clause_env, ctx, fuel);
                    ctx.active_cells = saved_cells;
                    for (k, v) in clause_env {
                        if env.contains_key(&k) && !clause.params.iter().any(|p| p.name == k) {
                            env.insert(k, v);
                        }
                    }
                    match c_res {
                        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
                        Err(other) => Err(other),
                    }
                } else if body.tail_expr.is_none()
                    && !matches!(
                        body.stmts.last(),
                        Some(Stmt::If {
                            else_block: Some(eb),
                            then_block,
                            ..
                        }) if then_block.tail_expr.is_some() && eb.tail_expr.is_some()
                    )
                {
                    Ok(EvalValue::Unit)
                } else {
                    let inferred = infer_eval_block_ty(body, &BTreeMap::new(), ctx)
                        .unwrap_or_else(TypeExpr::int);
                    Ok(abort_fallback_for_type(&inferred, ab.code, ctx))
                }
            }
            Err(other) => Err(other),
        }
    };

    for (v, cid) in &captured_cells {
        if let Some(val) = ctx.cells.get(*cid).cloned() {
            env.insert(v.clone(), val);
        }
    }
    for (v, prev) in saved_outer_cells.into_iter().rev() {
        match prev {
            Some(old_cid) => {
                ctx.active_cells.insert(v, old_cid);
            }
            None => {
                ctx.active_cells.remove(&v);
            }
        }
    }
    res
}

#[inline(never)]
fn eval_perform_expr(
    cap: &str,
    op: &str,
    args: &[Expr],
    env: &mut BTreeMap<String, EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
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
        return Err(EvalErr::Abort(Box::new(EvalAbortErr {
            abort: EvalAbort {
                effect: eff_name,
                op: op.to_string(),
                code,
            },
            handler_id: hid,
            args: arg_vals,
        })));
    }
    if cfl == ControlFlowLinearity::Multishot
        && let Some((ref prefix, ref mut step)) = ctx.handlers[hid].replay_prefix
    {
        if *step < prefix.len() {
            let val = prefix[*step].clone();
            *step += 1;
            return Ok(val);
        } else {
            return Err(EvalErr::MultishotSuspend(Box::new(EvalSuspendErr {
                handler_id: hid,
                op: op.to_string(),
                args: arg_vals,
            })));
        }
    }
    if let Some(clause) = ctx.handlers[hid]
        .clauses
        .iter()
        .find(|c| c.name == op)
        .cloned()
    {
        ctx.handlers[hid].resumes += 1;
        let captured = ctx.handlers[hid].captured_cells.clone();
        let mut clause_env = BTreeMap::new();
        for (p, v) in clause.params.iter().zip(arg_vals) {
            clause_env.insert(p.name.clone(), v);
        }
        let saved_cells = std::mem::replace(&mut ctx.active_cells, captured);
        for p in &clause.params {
            ctx.active_cells.remove(&p.name);
        }
        ctx.active_resumes.push(ActiveResume::LinearOneShot);
        let c_res = eval_block(&clause.body, &mut clause_env, ctx, fuel);
        ctx.active_resumes.pop();
        ctx.active_cells = saved_cells;
        return match c_res {
            Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
            Err(other) => Err(other),
        };
    }
    ctx.handlers[hid].resumes += 1;
    ctx.handlers[hid].fair_turn ^= 1;
    let resumes = ctx.handlers[hid].resumes;
    let fair_turn = ctx.handlers[hid].fair_turn;
    if let Some(op_decl) = ctx
        .effects
        .get(&eff_name)
        .and_then(|e| e.ops.iter().find(|o| o.name == op))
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
            _ => default_value_for_type_in_ctx(&op_decl.ret_ty, ctx, 0),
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

#[allow(clippy::too_many_arguments)]
fn eval_multishot_provide(
    handler_id: usize,
    cap_name: &str,
    effect_name: &str,
    clauses: &[HandlerOpClause],
    body: &Block,
    base_env: &BTreeMap<String, EvalValue>,
    base_cells: &BTreeMap<String, usize>,
    prefix: Vec<EvalValue>,
    ctx: &mut EvalCtx<'_>,
    fuel: &mut usize,
) -> Result<EvalValue, EvalErr> {
    let saved_prefix = ctx.handlers[handler_id]
        .replay_prefix
        .replace((prefix.clone(), 0));
    let saved_cap = ctx.cap_bindings.insert(cap_name.to_string(), handler_id);
    let saved_cells = std::mem::replace(&mut ctx.active_cells, base_cells.clone());
    ctx.active_cells.remove(cap_name);
    let mut run_env = base_env.clone();
    run_env.insert(cap_name.to_string(), EvalValue::Unit);

    let run_res = eval_block(body, &mut run_env, ctx, fuel);

    ctx.active_cells = saved_cells;
    match saved_cap {
        Some(old) => {
            ctx.cap_bindings.insert(cap_name.to_string(), old);
        }
        None => {
            ctx.cap_bindings.remove(cap_name);
        }
    }
    ctx.handlers[handler_id].replay_prefix = saved_prefix;

    match run_res {
        Ok(v) => Ok(v),
        Err(EvalErr::MultishotSuspend(s_box)) if s_box.handler_id == handler_id => {
            let EvalSuspendErr { op, args, .. } = *s_box;
            let Some(clause) = clauses.iter().find(|c| c.name == op) else {
                return Err(eval_err(format!(
                    "multishot handler for `{effect_name}` missing clause for `op {op}`"
                )));
            };
            ctx.handlers[handler_id].resumes += 1;
            let captured = ctx.handlers[handler_id].captured_cells.clone();
            let mut clause_env = base_env.clone();
            for (p, v) in clause.params.iter().zip(args) {
                clause_env.insert(p.name.clone(), v);
            }
            let prev_cells = std::mem::replace(&mut ctx.active_cells, captured);
            for p in &clause.params {
                ctx.active_cells.remove(&p.name);
            }
            ctx.active_resumes.push(ActiveResume::Multishot {
                handler_id,
                cap_name: cap_name.to_string(),
                effect_name: effect_name.to_string(),
                clauses: clauses.to_vec(),
                body: body.clone(),
                base_env: base_env.clone(),
                base_cells: base_cells.clone(),
                prefix,
            });
            let c_res = eval_block(&clause.body, &mut clause_env, ctx, fuel);
            ctx.active_resumes.pop();
            ctx.active_cells = prev_cells;
            match c_res {
                Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
                Err(other) => Err(other),
            }
        }
        Err(other) => Err(other),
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

