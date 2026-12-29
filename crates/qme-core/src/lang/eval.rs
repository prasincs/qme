//! Grade-0 Erasure Pass (`⌊ · ⌋_erase`) & Pure Evaluator for `.qme` Functions.
//!
//! Replaces every `obs { ... }` block, `#probe(...)`, `#diagram[...]`, grade-0 `let` binding,
//! `defeq(...)`, and `while ... decreases` clause with unit `()` / erased form prior to MIR
//! lowering, and evaluates pure zero-argument functions to verify operational equivalence.

use crate::lang::ast::{BinOp, Block, Expr, FnDecl, Item, MatchArm, Pattern, Program, Stmt, UnOp};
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
    let mut fuel = 5_000_000usize;
    match eval_block(&f.body, &mut env, fns, &mut fuel) {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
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
    let mut fuel = 1_000_000usize;
    match eval_expr(expr, &mut local_env, fns, &mut fuel) {
        Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
        Err(EvalErr::Error(msg)) => Err(msg),
    }
}

enum EvalErr {
    Return(EvalValue),
    Error(String),
}

fn eval_err(msg: impl Into<String>) -> EvalErr {
    EvalErr::Error(msg.into())
}

fn eval_block(
    block: &Block,
    env: &mut BTreeMap<String, EvalValue>,
    fns: &BTreeMap<String, FnDecl>,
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
                let v = eval_expr(value, env, fns, fuel)?;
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
                let v = eval_expr(value, env, fns, fuel)?;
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
                let v = eval_expr(value, env, fns, fuel)?;
                env.insert(name.clone(), v);
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                let idx = match eval_expr(index, env, fns, fuel)? {
                    EvalValue::Int(n) if n >= 0 => n as usize,
                    other => {
                        return Err(eval_err(format!(
                            "index assignment expected Int >= 0, got {other}"
                        )));
                    }
                };
                let val = eval_expr(value, env, fns, fuel)?;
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
                return Err(EvalErr::Return(eval_expr(value, env, fns, fuel)?));
            }
            Stmt::For {
                var,
                start,
                end,
                inclusive,
                body,
                ..
            } => {
                let s = match eval_expr(start, env, fns, fuel)? {
                    EvalValue::Int(n) => n,
                    other => {
                        return Err(eval_err(format!(
                            "`for` range start expected Int, got {other}"
                        )));
                    }
                };
                let e = match eval_expr(end, env, fns, fuel)? {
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
                    eval_block(body, env, fns, fuel)?;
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
                while match eval_expr(cond, env, fns, fuel)? {
                    EvalValue::Bool(b) => b,
                    other => {
                        return Err(eval_err(format!(
                            "`while` condition expected Bool, got {other}"
                        )));
                    }
                } {
                    eval_block(body, env, fns, fuel)?;
                }
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let b = match eval_expr(cond, env, fns, fuel)? {
                    EvalValue::Bool(b) => b,
                    other => {
                        return Err(eval_err(format!(
                            "`if` condition expected Bool, got {other}"
                        )));
                    }
                };
                if b {
                    eval_block(then_block, env, fns, fuel)?;
                } else if let Some(eb) = else_block {
                    eval_block(eb, env, fns, fuel)?;
                }
            }
            Stmt::Defer { body, .. } => {
                eval_block(body, env, fns, fuel)?;
            }
            Stmt::Loop { .. } => {
                return Err(eval_err("cannot pure-eval unbounded `loop`"));
            }
            Stmt::Expr { expr, .. } => {
                let _ = eval_expr(expr, env, fns, fuel)?;
            }
        }
    }
    if let Some(tail) = &block.tail_expr {
        eval_expr(tail, env, fns, fuel)
    } else {
        Ok(EvalValue::Unit)
    }
}

fn eval_expr(
    expr: &Expr,
    env: &mut BTreeMap<String, EvalValue>,
    fns: &BTreeMap<String, FnDecl>,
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
        Expr::Unary { op, operand, .. } => match (op, eval_expr(operand, env, fns, fuel)?) {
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
                let l = match eval_expr(lhs, env, fns, fuel)? {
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
                            match eval_expr(rhs, env, fns, fuel)? {
                                EvalValue::Bool(r) => Ok(EvalValue::Bool(r)),
                                other => Err(eval_err(format!("invalid binary `&&` rhs `{other}`"))),
                            }
                        }
                    }
                    BinOp::Or => {
                        if l {
                            Ok(EvalValue::Bool(true))
                        } else {
                            match eval_expr(rhs, env, fns, fuel)? {
                                EvalValue::Bool(r) => Ok(EvalValue::Bool(r)),
                                other => Err(eval_err(format!("invalid binary `||` rhs `{other}`"))),
                            }
                        }
                    }
                    BinOp::Implies => {
                        if !l {
                            Ok(EvalValue::Bool(true))
                        } else {
                            match eval_expr(rhs, env, fns, fuel)? {
                                EvalValue::Bool(r) => Ok(EvalValue::Bool(r)),
                                other => Err(eval_err(format!("invalid binary `=>` rhs `{other}`"))),
                            }
                        }
                    }
                    _ => unreachable!(),
                };
            }
            let l = eval_expr(lhs, env, fns, fuel)?;
            let r = eval_expr(rhs, env, fns, fuel)?;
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
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Float(x) => Ok(EvalValue::Float(x.sqrt())),
                    other => Err(eval_err(format!("sqrt_f64 expected Float, got {other}"))),
                };
            }
            if callee == "abs_f64" && args.len() == 1 {
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Float(x) => Ok(EvalValue::Float(x.abs())),
                    other => Err(eval_err(format!("abs_f64 expected Float, got {other}"))),
                };
            }
            if callee == "int_to_float" && args.len() == 1 {
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Int(n) => Ok(EvalValue::Float(n as f64)),
                    other => Err(eval_err(format!("int_to_float expected Int, got {other}"))),
                };
            }
            if callee == "float_to_int" && args.len() == 1 {
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Float(x) => Ok(EvalValue::Int(x as i128)),
                    other => Err(eval_err(format!(
                        "float_to_int expected Float, got {other}"
                    ))),
                };
            }
            if callee == "print_float" && args.len() == 1 {
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Float(x) => {
                        println!("{x}");
                        Ok(EvalValue::Unit)
                    }
                    other => Err(eval_err(format!("print_float expected Float, got {other}"))),
                };
            }
            if callee == "Array::fill" && args.len() == 2 {
                let len = match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Int(n) if (0..=100_000).contains(&n) => n as usize,
                    other => {
                        return Err(eval_err(format!(
                            "Array::fill expected non-negative length, got {other}"
                        )));
                    }
                };
                let init = eval_expr(&args[1], env, fns, fuel)?;
                return Ok(EvalValue::Array(vec![init; len]));
            }
            if callee == "Array::clone" && args.len() == 1 {
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Array(elems) => Ok(EvalValue::Array(elems)),
                    other => Err(eval_err(format!("Array::clone expected Array, got {other}"))),
                };
            }
            if callee == "carry_split" && args.len() == 2 {
                let x = match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Int(n) if n >= 0 => n,
                    other => {
                        return Err(eval_err(format!(
                            "carry_split expected non-negative Int, got {other}"
                        )));
                    }
                };
                let width = match eval_expr(&args[1], env, fns, fuel)? {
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
                let x = match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Int(n) => n,
                    other => {
                        return Err(eval_err(format!(
                            "carry_split_signed expected Int, got {other}"
                        )));
                    }
                };
                let width = match eval_expr(&args[1], env, fns, fuel)? {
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
                return eval_expr(&args[0], env, fns, fuel);
            }
            if callee == "print_str" && args.len() == 1 {
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Str(s) => {
                        println!("{s}");
                        Ok(EvalValue::Unit)
                    }
                    other => Err(eval_err(format!("print_str expected String, got {other}"))),
                };
            }
            if callee == "print_int" && args.len() == 1 {
                return match eval_expr(&args[0], env, fns, fuel)? {
                    EvalValue::Int(n) => {
                        println!("{n}");
                        Ok(EvalValue::Unit)
                    }
                    other => Err(eval_err(format!("print_int expected Int, got {other}"))),
                };
            }
            if let Some(target_fn) = fns.get(callee) {
                if target_fn.params.len() != args.len() {
                    return Err(eval_err(format!(
                        "function `{callee}` expected {} arg(s), got {}",
                        target_fn.params.len(),
                        args.len()
                    )));
                }
                let mut call_env = BTreeMap::new();
                for (param, arg_expr) in target_fn.params.iter().zip(args.iter()) {
                    let val = eval_expr(arg_expr, env, fns, fuel)?;
                    call_env.insert(param.name.clone(), val);
                }
                return match eval_block(&target_fn.body, &mut call_env, fns, fuel) {
                    Ok(v) | Err(EvalErr::Return(v)) => Ok(v),
                    Err(EvalErr::Error(msg)) => Err(EvalErr::Error(msg)),
                };
            }
            if let Some((enum_name, variant)) = callee.rsplit_once("::") {
                let mut fields = Vec::with_capacity(args.len());
                for a in args {
                    fields.push(eval_expr(a, env, fns, fuel)?);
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
            let recv = eval_expr(receiver, env, fns, fuel)?;
            match (recv, method.as_str()) {
                (EvalValue::Array(mut elems), "set_inplace") if args.len() == 2 => {
                    let idx = match eval_expr(&args[0], env, fns, fuel)? {
                        EvalValue::Int(n) if n >= 0 => n as usize,
                        other => {
                            return Err(eval_err(format!(
                                "set_inplace expected index, got {other}"
                            )));
                        }
                    };
                    let val = eval_expr(&args[1], env, fns, fuel)?;
                    let len = elems.len();
                    let slot = elems.get_mut(idx).ok_or_else(|| {
                        eval_err(format!("set_inplace index {idx} out of bounds (len {len})"))
                    })?;
                    *slot = val;
                    Ok(EvalValue::Array(elems))
                }
                (EvalValue::Array(elems), "borrow") => Ok(EvalValue::Array(elems)),
                (EvalValue::Array(elems), "get") if args.len() == 1 => {
                    let idx = match eval_expr(&args[0], env, fns, fuel)? {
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
            let b = eval_expr(base, env, fns, fuel)?;
            let idx = match eval_expr(index, env, fns, fuel)? {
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
                vals.push(eval_expr(e, env, fns, fuel)?);
            }
            Ok(EvalValue::Tuple(vals))
        }
        Expr::ArrayLit(elems, _) => {
            let mut vals = Vec::with_capacity(elems.len());
            for e in elems {
                vals.push(eval_expr(e, env, fns, fuel)?);
            }
            Ok(EvalValue::Array(vals))
        }
        Expr::StructLit { name, fields, .. } => {
            let mut map = BTreeMap::new();
            for (k, vexpr) in fields {
                let v = eval_expr(vexpr, env, fns, fuel)?;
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
            let scrut_val = eval_expr(scrutinee, env, fns, fuel)?;
            for arm in arms {
                let mut bindings = Vec::new();
                if match_pattern(&arm.pattern, &scrut_val, &mut bindings) {
                    let mut saved = Vec::with_capacity(bindings.len());
                    for (k, v) in bindings {
                        let prev = env.insert(k.clone(), v);
                        saved.push((k, prev));
                    }
                    let guard_ok = if let Some(guard) = &arm.guard {
                        match eval_expr(guard, env, fns, fuel) {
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
                        let res = eval_expr(&arm.body, env, fns, fuel);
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
            let b = eval_expr(base, env, fns, fuel)?;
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
            let res = eval_block(body, env, fns, fuel);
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
        Expr::Block(body) => eval_block(body, env, fns, fuel),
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

