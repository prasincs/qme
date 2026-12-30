//! Pure `TS` Compile-Time Folding Pass (`ADR-016` Tier 2).
//!
//! Evaluates `comptime fn` calls with compile-time constant arguments into literal AST values
//! while verifying `ADR-016` purity (`ζ = ∅`, zero `Obs_0`, `TS` termination, including
//! transitive callees).

use crate::lang::ast::{
    Block, EnumDecl, EnumVariant, Expr, FnDecl, HandlerOpClause, Item, MatchArm, Param, Program,
    ProofStmt, Span, SpecDecl, SpecOp, SpecPredicate, Stmt, StructDecl, StructField, TypeExpr,
    TypeKind, WitnessDecl, ZoomDecl,
};
use crate::lang::checker::Diagnostic;
use crate::lang::debug_zoom::infer_debug_zoom;
use crate::lang::eval::{EvalValue, build_fn_tables, eval_expr_in_env, eval_fn_call_in_program};
use std::collections::{BTreeMap, BTreeSet};

/// Record of a single `comptime fn` call folded into a literal AST value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FoldedCall {
    pub callee: String,
    pub value: EvalValue,
    pub span: Span,
}

/// Output of [`fold_comptime_program`].
#[derive(Debug, Clone)]
pub struct ComptimeFoldReport {
    pub program: Program,
    pub folded_calls: Vec<FoldedCall>,
    pub diagnostics: Vec<Diagnostic>,
}

impl ComptimeFoldReport {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// Verifies `ADR-016` purity on every `comptime fn` in `program` and folds all eligible
/// `comptime fn` calls with constant arguments into literal AST expressions.
pub fn fold_comptime_program(program: &Program) -> ComptimeFoldReport {
    let (orig_fns, _) = build_fn_tables(program);
    let mut diagnostics = Vec::new();
    let mut verified_comptime_fns = BTreeSet::new();

    // Pass 1: verify ADR-016 purity (ζ = ∅, zero Obs_0, TS termination, transitive purity)
    for item in &program.items {
        if let Item::Fn(func) = item
            && func.is_comptime
        {
            let before = diagnostics.len();
            verify_comptime_fn_purity(func, &orig_fns, &mut diagnostics);
            if diagnostics.len() == before {
                verified_comptime_fns.insert(func.name.clone());
            }
        }
    }

    // Pass 2: fold constant `comptime fn` calls across all items in the program
    let mut folder = ComptimeFolder {
        fns: orig_fns,
        verified_comptime_fns,
        folded_calls: Vec::new(),
        diagnostics,
    };

    let folded_items = program
        .items
        .iter()
        .map(|item| folder.fold_item(item))
        .collect();

    ComptimeFoldReport {
        program: Program {
            items: folded_items,
            expected_errors: program.expected_errors.clone(),
        },
        folded_calls: folder.folded_calls,
        diagnostics: folder.diagnostics,
    }
}

fn verify_comptime_fn_purity(
    func: &FnDecl,
    fns: &BTreeMap<String, FnDecl>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let mut visited = BTreeSet::new();
    verify_fn_purity_recursive(func, &func.name, func.span, fns, &mut visited, diagnostics);
}

fn verify_fn_purity_recursive(
    func: &FnDecl,
    root_name: &str,
    root_span: Span,
    fns: &BTreeMap<String, FnDecl>,
    visited: &mut BTreeSet<String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if !visited.insert(func.name.clone()) {
        return;
    }

    if !func.effects.is_empty() || block_has_effect_ops(&func.body) {
        diagnostics.push(Diagnostic {
            code: "E-Comptime-Pure".to_string(),
            message: format!(
                "`comptime fn {root_name}` must be pure (effect row ζ = ∅); `{}` uses effects",
                func.name
            ),
            span: root_span,
        });
    }

    let dz = infer_debug_zoom(func);
    let has_obs_param = func.params.iter().any(|p| p.ty.is_view());
    if dz.obs_probe_count > 0 || func.ret_ty.is_view() || has_obs_param {
        diagnostics.push(Diagnostic {
            code: "E-Comptime-Pure".to_string(),
            message: format!(
                "`comptime fn {root_name}` cannot contain, accept, or return `Obs_0` views/probes (Fire Triangle isolation)"
            ),
            span: root_span,
        });
    }

    if dz.unbounded_loop_count > 0 {
        diagnostics.push(Diagnostic {
            code: "E-Comptime-Termination".to_string(),
            message: format!(
                "`comptime fn {root_name}` must satisfy `TS` termination ({} unbounded loop(s) in `{}`)",
                dz.unbounded_loop_count, func.name
            ),
            span: root_span,
        });
    }

    // Check transitive callees inside the module
    let mut callees = BTreeSet::new();
    collect_block_callees(&func.body, &mut callees);
    for callee in callees {
        if let Some(target) = fns.get(&callee) {
            verify_fn_purity_recursive(target, root_name, root_span, fns, visited, diagnostics);
        }
    }
}

fn block_has_effect_ops(block: &Block) -> bool {
    for stmt in &block.stmts {
        let found = match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. } => expr_has_effect_ops(value),
            Stmt::Break { .. } | Stmt::Continue { .. } => false,
            Stmt::IndexAssign { index, value, .. } => {
                expr_has_effect_ops(index) || expr_has_effect_ops(value)
            }
            Stmt::Defer { cleanup, body, .. } => {
                expr_has_effect_ops(cleanup) || block_has_effect_ops(body)
            }
            Stmt::For {
                start, end, body, ..
            } => {
                expr_has_effect_ops(start)
                    || expr_has_effect_ops(end)
                    || block_has_effect_ops(body)
            }
            Stmt::While { cond, body, .. } => {
                expr_has_effect_ops(cond) || block_has_effect_ops(body)
            }
            Stmt::Loop { body, .. } => block_has_effect_ops(body),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                expr_has_effect_ops(cond)
                    || block_has_effect_ops(then_block)
                    || else_block.as_ref().is_some_and(block_has_effect_ops)
            }
            Stmt::ProofBlock { .. } | Stmt::ObsBlock { .. } => false,
            Stmt::Expr { expr, .. } => expr_has_effect_ops(expr),
        };
        if found {
            return true;
        }
    }
    block
        .tail_expr
        .as_deref()
        .is_some_and(expr_has_effect_ops)
}

fn expr_has_effect_ops(expr: &Expr) -> bool {
    match expr {
        Expr::Perform { .. } | Expr::Provide { .. } => true,
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. } => false,
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            expr_has_effect_ops(lhs) || expr_has_effect_ops(rhs)
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. }
        | Expr::Forall { body: operand, .. }
        | Expr::Exists { body: operand, .. } => expr_has_effect_ops(operand),
        Expr::Call { callee, args, .. } => {
            matches!(callee.as_str(), "read_file" | "write_file")
                || args.iter().any(expr_has_effect_ops)
        }
        Expr::Tuple(args, _) | Expr::ArrayLit(args, _) => args.iter().any(expr_has_effect_ops),
        Expr::StructLit { fields, base, .. } => {
            base.as_deref().is_some_and(expr_has_effect_ops)
                || fields.iter().any(|(_, v)| expr_has_effect_ops(v))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_has_effect_ops(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_has_effect_ops)
                        || expr_has_effect_ops(&a.body)
                })
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_has_effect_ops(receiver) || args.iter().any(expr_has_effect_ops)
        }
        Expr::Index { base, index, .. } => {
            expr_has_effect_ops(base) || expr_has_effect_ops(index)
        }
        Expr::Region { body, .. } | Expr::Block(body) => block_has_effect_ops(body),
    }
}

fn collect_block_callees(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. } => collect_expr_callees(value, out),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                collect_expr_callees(index, out);
                collect_expr_callees(value, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_expr_callees(cleanup, out);
                collect_block_callees(body, out);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_expr_callees(start, out);
                collect_expr_callees(end, out);
                collect_block_callees(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_callees(cond, out);
                collect_block_callees(body, out);
            }
            Stmt::Loop { body, .. } => collect_block_callees(body, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_expr_callees(cond, out);
                collect_block_callees(then_block, out);
                if let Some(eb) = else_block {
                    collect_block_callees(eb, out);
                }
            }
            Stmt::ProofBlock { .. } | Stmt::ObsBlock { .. } => {}
            Stmt::Expr { expr, .. } => collect_expr_callees(expr, out),
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_expr_callees(tail, out);
    }
}

fn collect_expr_callees(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            out.insert(callee.clone());
            for a in args {
                collect_expr_callees(a, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_expr_callees(lhs, out);
            collect_expr_callees(rhs, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. }
        | Expr::Forall { body: operand, .. }
        | Expr::Exists { body: operand, .. } => collect_expr_callees(operand, out),
        Expr::Tuple(args, _) | Expr::ArrayLit(args, _) | Expr::Perform { args, .. } => {
            for a in args {
                collect_expr_callees(a, out);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_expr_callees(b, out);
            }
            for (_, v) in fields {
                collect_expr_callees(v, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_expr_callees(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_expr_callees(g, out);
                }
                collect_expr_callees(&a.body, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_callees(receiver, out);
            for a in args {
                collect_expr_callees(a, out);
            }
        }
        Expr::Index { base, index, .. } => {
            collect_expr_callees(base, out);
            collect_expr_callees(index, out);
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            collect_block_callees(body, out);
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                collect_block_callees(&c.body, out);
            }
            collect_block_callees(body, out);
        }
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. } => {}
    }
}

struct ComptimeFolder {
    fns: BTreeMap<String, FnDecl>,
    verified_comptime_fns: BTreeSet<String>,
    folded_calls: Vec<FoldedCall>,
    diagnostics: Vec<Diagnostic>,
}

impl ComptimeFolder {
    fn fold_item(&mut self, item: &Item) -> Item {
        let empty = BTreeMap::new();
        match item {
            Item::Effect(e) => Item::Effect(e.clone()),
            Item::ExternFn(e) => Item::ExternFn(e.clone()),
            Item::ZoomChain(zc) => Item::ZoomChain(zc.clone()),
            Item::Struct(st) => Item::Struct(StructDecl {
                name: st.name.clone(),
                type_params: st.type_params.clone(),
                fields: st
                    .fields
                    .iter()
                    .map(|f| StructField {
                        name: f.name.clone(),
                        ty: self.fold_type(&f.ty, &empty),
                        span: f.span,
                    })
                    .collect(),
                span: st.span,
            }),
            Item::Enum(en) => Item::Enum(EnumDecl {
                name: en.name.clone(),
                type_params: en.type_params.clone(),
                variants: en
                    .variants
                    .iter()
                    .map(|v| EnumVariant {
                        name: v.name.clone(),
                        fields: v.fields.iter().map(|t| self.fold_type(t, &empty)).collect(),
                        refinement: v.refinement.as_ref().map(|r| self.fold_expr(r, &empty)),
                        span: v.span,
                    })
                    .collect(),
                span: en.span,
            }),
            Item::Spec(sp) => Item::Spec(SpecDecl {
                name: sp.name.clone(),
                predicates: sp
                    .predicates
                    .iter()
                    .map(|p| SpecPredicate {
                        name: p.name.clone(),
                        params: p.params.iter().map(|x| self.fold_param(x, &empty)).collect(),
                        body: self.fold_expr(&p.body, &empty),
                        span: p.span,
                    })
                    .collect(),
                invariants: sp
                    .invariants
                    .iter()
                    .map(|e| self.fold_expr(e, &empty))
                    .collect(),
                ops: sp
                    .ops
                    .iter()
                    .map(|o| SpecOp {
                        name: o.name.clone(),
                        params: o.params.iter().map(|x| self.fold_param(x, &empty)).collect(),
                        ret_ty: self.fold_type(&o.ret_ty, &empty),
                        ensures: o.ensures.as_ref().map(|e| self.fold_expr(e, &empty)),
                        span: o.span,
                    })
                    .collect(),
                span: sp.span,
            }),
            Item::Zoom(z) => Item::Zoom(ZoomDecl {
                name: z.name.clone(),
                source_layer: z.source_layer.clone(),
                target_layer: z.target_layer.clone(),
                proven_badge: z.proven_badge,
                claimed_badge: z.claimed_badge,
                sequential_bounded: z.sequential_bounded,
                invariants: z
                    .invariants
                    .iter()
                    .map(|e| self.fold_expr(e, &empty))
                    .collect(),
                witnesses: z
                    .witnesses
                    .iter()
                    .map(|w| WitnessDecl {
                        name: w.name.clone(),
                        expr: self.fold_expr(&w.expr, &empty),
                        span: w.span,
                    })
                    .collect(),
                mode_rules: z.mode_rules.clone(),
                effect_rules: z.effect_rules.clone(),
                span: z.span,
            }),
            Item::Fn(func) => {
                let mut const_env = BTreeMap::new();
                let params = func
                    .params
                    .iter()
                    .map(|p| self.fold_param(p, &const_env))
                    .collect();
                let ret_ty = self.fold_type(&func.ret_ty, &const_env);
                let body = self.fold_block(&func.body, &mut const_env);
                Item::Fn(FnDecl {
                    is_comptime: func.is_comptime,
                    name: func.name.clone(),
                    type_params: func.type_params.clone(),
                    params,
                    ret_ty,
                    effects: func.effects.clone(),
                    body,
                    span: func.span,
                })
            }
        }
    }

    fn fold_param(&mut self, param: &Param, const_env: &BTreeMap<String, EvalValue>) -> Param {
        Param {
            name: param.name.clone(),
            grade: param.grade,
            mode: param.mode,
            is_secret: param.is_secret,
            ty: self.fold_type(&param.ty, const_env),
            span: param.span,
        }
    }

    fn fold_type(&mut self, ty: &TypeExpr, const_env: &BTreeMap<String, EvalValue>) -> TypeExpr {
        let kind = match &ty.kind {
            TypeKind::Named {
                name,
                type_args,
                value_indices,
            } => TypeKind::Named {
                name: name.clone(),
                type_args: type_args
                    .iter()
                    .map(|t| self.fold_type(t, const_env))
                    .collect(),
                value_indices: value_indices
                    .iter()
                    .map(|e| self.fold_expr(e, const_env))
                    .collect(),
            },
            TypeKind::Refined { var, base, pred } => TypeKind::Refined {
                var: var.clone(),
                base: Box::new(self.fold_type(base, const_env)),
                pred: Box::new(self.fold_expr(pred, const_env)),
            },
            TypeKind::Tuple(elems) => {
                TypeKind::Tuple(elems.iter().map(|t| self.fold_type(t, const_env)).collect())
            }
            TypeKind::Fn {
                closure_mode,
                params,
                ret,
                effects,
            } => TypeKind::Fn {
                closure_mode: *closure_mode,
                params: params.iter().map(|t| self.fold_type(t, const_env)).collect(),
                ret: Box::new(self.fold_type(ret, const_env)),
                effects: effects.clone(),
            },
            TypeKind::Lazy(inner) => TypeKind::Lazy(Box::new(self.fold_type(inner, const_env))),
            other => other.clone(),
        };
        TypeExpr {
            grade: ty.grade,
            mode: ty.mode,
            is_secret: ty.is_secret,
            kind,
        }
    }

    fn fold_block(&mut self, block: &Block, const_env: &mut BTreeMap<String, EvalValue>) -> Block {
        let mut inner_env = const_env.clone();
        let mut stmts = Vec::with_capacity(block.stmts.len());
        for stmt in &block.stmts {
            let folded = match stmt {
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
                    let f_ty = ty.as_ref().map(|t| self.fold_type(t, &inner_env));
                    let f_val = self.fold_expr(value, &inner_env);
                    if !*mutable || *is_comptime {
                        if let Some(cval) = self.try_const_eval(&f_val, &inner_env) {
                            inner_env.insert(name.clone(), cval);
                        } else {
                            inner_env.remove(name);
                        }
                    } else {
                        inner_env.remove(name);
                    }
                    Stmt::Let {
                        name: name.clone(),
                        mutable: *mutable,
                        grade: *grade,
                        mode: *mode,
                        is_secret: *is_secret,
                        is_comptime: *is_comptime,
                        ty: f_ty,
                        value: f_val,
                        span: *span,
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
                    let f_ty = ty.as_ref().map(|t| self.fold_type(t, &inner_env));
                    let f_val = self.fold_expr(value, &inner_env);
                    if let Some(EvalValue::Tuple(elems)) = self.try_const_eval(&f_val, &inner_env)
                        && elems.len() == bindings.len()
                    {
                        for (b, v) in bindings.iter().zip(elems) {
                            if b.name != "_" && (!b.mutable || *is_comptime) {
                                inner_env.insert(b.name.clone(), v);
                            } else {
                                inner_env.remove(&b.name);
                            }
                        }
                    } else {
                        for b in bindings {
                            inner_env.remove(&b.name);
                        }
                    }
                    Stmt::LetTuple {
                        bindings: bindings.clone(),
                        grade: *grade,
                        mode: *mode,
                        is_secret: *is_secret,
                        is_comptime: *is_comptime,
                        ty: f_ty,
                        value: f_val,
                        span: *span,
                    }
                }
                Stmt::Assign { name, value, span } => {
                    let f_val = self.fold_expr(value, &inner_env);
                    inner_env.remove(name);
                    Stmt::Assign {
                        name: name.clone(),
                        value: f_val,
                        span: *span,
                    }
                }
                Stmt::IndexAssign {
                    target,
                    index,
                    value,
                    span,
                } => {
                    let f_idx = self.fold_expr(index, &inner_env);
                    let f_val = self.fold_expr(value, &inner_env);
                    inner_env.remove(target);
                    Stmt::IndexAssign {
                        target: target.clone(),
                        index: f_idx,
                        value: f_val,
                        span: *span,
                    }
                }
                Stmt::FieldAssign {
                    target,
                    field,
                    value,
                    span,
                } => {
                    let f_val = self.fold_expr(value, &inner_env);
                    inner_env.remove(target);
                    Stmt::FieldAssign {
                        target: target.clone(),
                        field: field.clone(),
                        value: f_val,
                        span: *span,
                    }
                }
                Stmt::Break { span } => Stmt::Break { span: *span },
                Stmt::Continue { span } => Stmt::Continue { span: *span },
                Stmt::Return { value, span } => Stmt::Return {
                    value: self.fold_expr(value, &inner_env),
                    span: *span,
                },
                Stmt::Defer {
                    binding,
                    cleanup,
                    body,
                    span,
                } => {
                    let f_cleanup = self.fold_expr(cleanup, &inner_env);
                    let mut body_env = inner_env.clone();
                    let f_body = self.fold_block(body, &mut body_env);
                    Stmt::Defer {
                        binding: binding.clone(),
                        cleanup: f_cleanup,
                        body: f_body,
                        span: *span,
                    }
                }
                Stmt::For {
                    var,
                    start,
                    end,
                    inclusive,
                    body,
                    span,
                } => {
                    let f_start = self.fold_expr(start, &inner_env);
                    let f_end = self.fold_expr(end, &inner_env);
                    let mut loop_env = inner_env.clone();
                    loop_env.remove(var);
                    let f_body = self.fold_block(body, &mut loop_env);
                    Stmt::For {
                        var: var.clone(),
                        start: f_start,
                        end: f_end,
                        inclusive: *inclusive,
                        body: f_body,
                        span: *span,
                    }
                }
                Stmt::While { cond, body, span } => {
                    let f_cond = self.fold_expr(cond, &inner_env);
                    let mut body_env = inner_env.clone();
                    let f_body = self.fold_block(body, &mut body_env);
                    Stmt::While {
                        cond: f_cond,
                        body: f_body,
                        span: *span,
                    }
                }
                Stmt::Loop { body, span } => {
                    let mut body_env = inner_env.clone();
                    let f_body = self.fold_block(body, &mut body_env);
                    Stmt::Loop {
                        body: f_body,
                        span: *span,
                    }
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_block,
                    span,
                } => {
                    let f_cond = self.fold_expr(cond, &inner_env);
                    let mut then_env = inner_env.clone();
                    let f_then = self.fold_block(then_block, &mut then_env);
                    let f_else = else_block.as_ref().map(|eb| {
                        let mut else_env = inner_env.clone();
                        self.fold_block(eb, &mut else_env)
                    });
                    Stmt::If {
                        cond: f_cond,
                        then_block: f_then,
                        else_block: f_else,
                        span: *span,
                    }
                }
                Stmt::ProofBlock { stmts: pstmts, span } => Stmt::ProofBlock {
                    stmts: pstmts
                        .iter()
                        .map(|ps| match ps {
                            ProofStmt::Decreases(e, s) => {
                                ProofStmt::Decreases(self.fold_expr(e, &inner_env), *s)
                            }
                            ProofStmt::Assert(e, s) => {
                                ProofStmt::Assert(self.fold_expr(e, &inner_env), *s)
                            }
                            ProofStmt::DefEq { lhs, rhs, span } => ProofStmt::DefEq {
                                lhs: self.fold_expr(lhs, &inner_env),
                                rhs: self.fold_expr(rhs, &inner_env),
                                span: *span,
                            },
                        })
                        .collect(),
                    span: *span,
                },
                Stmt::ObsBlock { exprs, span } => Stmt::ObsBlock {
                    exprs: exprs
                        .iter()
                        .map(|e| self.fold_expr(e, &inner_env))
                        .collect(),
                    span: *span,
                },
                Stmt::Expr { expr, span } => Stmt::Expr {
                    expr: self.fold_expr(expr, &inner_env),
                    span: *span,
                },
            };
            stmts.push(folded);
        }
        let tail_expr = block
            .tail_expr
            .as_ref()
            .map(|e| Box::new(self.fold_expr(e, &inner_env)));
        Block {
            stmts,
            tail_expr,
            span: block.span,
        }
    }

    fn fold_expr(&mut self, expr: &Expr, const_env: &BTreeMap<String, EvalValue>) -> Expr {
        match expr {
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::Float(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::Var(_, _) => expr.clone(),
            Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
                op: *op,
                lhs: Box::new(self.fold_expr(lhs, const_env)),
                rhs: Box::new(self.fold_expr(rhs, const_env)),
                span: *span,
            },
            Expr::Unary { op, operand, span } => Expr::Unary {
                op: *op,
                operand: Box::new(self.fold_expr(operand, const_env)),
                span: *span,
            },
            Expr::Call { callee, args, span } => {
                let folded_args: Vec<Expr> = args
                    .iter()
                    .map(|a| self.fold_expr(a, const_env))
                    .collect();
                if self.verified_comptime_fns.contains(callee) {
                    let mut const_args = Vec::with_capacity(folded_args.len());
                    let mut all_const = true;
                    for a in &folded_args {
                        if let Some(v) = self.try_const_eval(a, const_env) {
                            const_args.push(v);
                        } else {
                            all_const = false;
                            break;
                        }
                    }
                    if all_const {
                        match eval_fn_call_in_program(callee, const_args, &self.fns) {
                            Ok(val) => {
                                let lit = eval_value_to_expr(&val, *span);
                                self.folded_calls.push(FoldedCall {
                                    callee: callee.clone(),
                                    value: val,
                                    span: *span,
                                });
                                return lit;
                            }
                            Err(err) => {
                                self.diagnostics.push(Diagnostic {
                                    code: "E-Comptime-Eval".to_string(),
                                    message: format!(
                                        "failed to evaluate `comptime fn {callee}` at compile time: {err}"
                                    ),
                                    span: *span,
                                });
                            }
                        }
                    }
                }
                Expr::Call {
                    callee: callee.clone(),
                    args: folded_args,
                    span: *span,
                }
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                span,
            } => Expr::MethodCall {
                receiver: Box::new(self.fold_expr(receiver, const_env)),
                method: method.clone(),
                args: args.iter().map(|a| self.fold_expr(a, const_env)).collect(),
                span: *span,
            },
            Expr::Field { base, field, span } => Expr::Field {
                base: Box::new(self.fold_expr(base, const_env)),
                field: field.clone(),
                span: *span,
            },
            Expr::Index { base, index, span } => Expr::Index {
                base: Box::new(self.fold_expr(base, const_env)),
                index: Box::new(self.fold_expr(index, const_env)),
                span: *span,
            },
            Expr::Tuple(elems, span) => Expr::Tuple(
                elems.iter().map(|e| self.fold_expr(e, const_env)).collect(),
                *span,
            ),
            Expr::ArrayLit(elems, span) => Expr::ArrayLit(
                elems.iter().map(|e| self.fold_expr(e, const_env)).collect(),
                *span,
            ),
            Expr::StructLit {
                name,
                fields,
                base,
                span,
            } => Expr::StructLit {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), self.fold_expr(v, const_env)))
                    .collect(),
                base: base
                    .as_ref()
                    .map(|b| Box::new(self.fold_expr(b, const_env))),
                span: *span,
            },
            Expr::Match {
                scrutinee,
                arms,
                span,
            } => Expr::Match {
                scrutinee: Box::new(self.fold_expr(scrutinee, const_env)),
                arms: arms
                    .iter()
                    .map(|arm| MatchArm {
                        pattern: arm.pattern.clone(),
                        guard: arm.guard.as_ref().map(|g| self.fold_expr(g, const_env)),
                        body: self.fold_expr(&arm.body, const_env),
                        span: arm.span,
                    })
                    .collect(),
                span: *span,
            },
            Expr::Region { name, body, span } => {
                let mut b_env = const_env.clone();
                Expr::Region {
                    name: name.clone(),
                    body: self.fold_block(body, &mut b_env),
                    span: *span,
                }
            }
            Expr::Provide {
                cap_name,
                effect_name,
                clauses,
                body,
                span,
            } => {
                let folded_clauses = clauses
                    .iter()
                    .map(|c| {
                        let mut c_env = const_env.clone();
                        for p in &c.params {
                            c_env.remove(&p.name);
                        }
                        HandlerOpClause {
                            name: c.name.clone(),
                            params: c
                                .params
                                .iter()
                                .map(|p| self.fold_param(p, const_env))
                                .collect(),
                            ret_ty: c.ret_ty.as_ref().map(|t| self.fold_type(t, const_env)),
                            body: self.fold_block(&c.body, &mut c_env),
                            span: c.span,
                        }
                    })
                    .collect();
                let mut b_env = const_env.clone();
                Expr::Provide {
                    cap_name: cap_name.clone(),
                    effect_name: effect_name.clone(),
                    clauses: folded_clauses,
                    body: self.fold_block(body, &mut b_env),
                    span: *span,
                }
            }
            Expr::Perform {
                cap,
                op,
                args,
                span,
            } => Expr::Perform {
                cap: cap.clone(),
                op: op.clone(),
                args: args.iter().map(|a| self.fold_expr(a, const_env)).collect(),
                span: *span,
            },
            Expr::Closure {
                mode,
                params,
                body,
                span,
            } => {
                let mut inner_env = const_env.clone();
                for p in params {
                    inner_env.remove(&p.name);
                }
                Expr::Closure {
                    mode: *mode,
                    params: params
                        .iter()
                        .map(|p| self.fold_param(p, const_env))
                        .collect(),
                    body: Box::new(self.fold_expr(body, &inner_env)),
                    span: *span,
                }
            }
            Expr::Thunk { body, span } => Expr::Thunk {
                body: Box::new(self.fold_expr(body, const_env)),
                span: *span,
            },
            Expr::Lazy { body, span } => Expr::Lazy {
                body: Box::new(self.fold_expr(body, const_env)),
                span: *span,
            },
            Expr::ObsProbe { args, span } => Expr::ObsProbe {
                args: args.iter().map(|a| self.fold_expr(a, const_env)).collect(),
                span: *span,
            },
            Expr::ObsDiagram { label, args, span } => Expr::ObsDiagram {
                label: label.clone(),
                args: args.iter().map(|a| self.fold_expr(a, const_env)).collect(),
                span: *span,
            },
            Expr::DefEq { lhs, rhs, span } => Expr::DefEq {
                lhs: Box::new(self.fold_expr(lhs, const_env)),
                rhs: Box::new(self.fold_expr(rhs, const_env)),
                span: *span,
            },
            Expr::Forall {
                var,
                ty,
                body,
                span,
            } => {
                let mut inner_env = const_env.clone();
                inner_env.remove(var);
                Expr::Forall {
                    var: var.clone(),
                    ty: ty.clone(),
                    body: Box::new(self.fold_expr(body, &inner_env)),
                    span: *span,
                }
            }
            Expr::Exists {
                var,
                ty,
                body,
                span,
            } => {
                let mut inner_env = const_env.clone();
                inner_env.remove(var);
                Expr::Exists {
                    var: var.clone(),
                    ty: ty.clone(),
                    body: Box::new(self.fold_expr(body, &inner_env)),
                    span: *span,
                }
            }
            Expr::Block(b) => {
                let mut b_env = const_env.clone();
                Expr::Block(self.fold_block(b, &mut b_env))
            }
        }
    }

    /// Evaluates `expr` at compile time iff it consists strictly of pure constant literals,
    /// known constant bindings, pure operators, and verified `comptime` / enum constructors.
    fn try_const_eval(
        &self,
        expr: &Expr,
        const_env: &BTreeMap<String, EvalValue>,
    ) -> Option<EvalValue> {
        if !self.is_const_expr(expr, const_env) {
            return None;
        }
        eval_expr_in_env(expr, const_env, &self.fns).ok()
    }

    fn is_const_expr(&self, expr: &Expr, const_env: &BTreeMap<String, EvalValue>) -> bool {
        match expr {
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::Float(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _) => true,
            Expr::Var(name, _) => const_env.contains_key(name) || name.contains("::"),
            Expr::Unary { operand, .. } => self.is_const_expr(operand, const_env),
            Expr::Binary { lhs, rhs, .. } => {
                self.is_const_expr(lhs, const_env) && self.is_const_expr(rhs, const_env)
            }
            Expr::Tuple(elems, _) | Expr::ArrayLit(elems, _) => {
                elems.iter().all(|e| self.is_const_expr(e, const_env))
            }
            Expr::StructLit { fields, base, .. } => {
                base.as_deref()
                    .is_none_or(|b| self.is_const_expr(b, const_env))
                    && fields
                        .iter()
                        .all(|(_, v)| self.is_const_expr(v, const_env))
            }
            Expr::Field { base, .. } => self.is_const_expr(base, const_env),
            Expr::Index { base, index, .. } => {
                self.is_const_expr(base, const_env) && self.is_const_expr(index, const_env)
            }
            Expr::Call { callee, args, .. } => {
                let allowed_callee = self.verified_comptime_fns.contains(callee)
                    || callee.contains("::")
                    || matches!(
                        callee.as_str(),
                        "carry_split"
                            | "carry_split_signed"
                            | "sqrt_f64"
                            | "abs_f64"
                            | "int_to_float"
                            | "float_to_int"
                    );
                allowed_callee && args.iter().all(|a| self.is_const_expr(a, const_env))
            }
            _ => false,
        }
    }
}

/// Converts a compile-time [`EvalValue`] into a literal AST [`Expr`].
pub fn eval_value_to_expr(val: &EvalValue, span: Span) -> Expr {
    match val {
        EvalValue::Unit => Expr::Unit(span),
        EvalValue::Int(n) => Expr::Int(*n, span),
        EvalValue::Float(x) => Expr::Float(format!("{x:?}"), span),
        EvalValue::Bool(b) => Expr::Bool(*b, span),
        EvalValue::Str(s) => Expr::Str(s.clone(), span),
        EvalValue::Tuple(elems) => Expr::Tuple(
            elems.iter().map(|e| eval_value_to_expr(e, span)).collect(),
            span,
        ),
        EvalValue::Array(elems) => Expr::ArrayLit(
            elems.iter().map(|e| eval_value_to_expr(e, span)).collect(),
            span,
        ),
        EvalValue::Struct { name, fields } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), eval_value_to_expr(v, span)))
                .collect(),
            base: None,
            span,
        },
        EvalValue::Enum {
            enum_name,
            variant,
            fields,
        } => {
            let full = format!("{enum_name}::{variant}");
            if fields.is_empty() {
                Expr::Var(full, span)
            } else {
                Expr::Call {
                    callee: full,
                    args: fields.iter().map(|e| eval_value_to_expr(e, span)).collect(),
                    span,
                }
            }
        }
        EvalValue::Closure(_) | EvalValue::Lazy(_) | EvalValue::Stream(_) => Expr::Unit(span),
    }
}
