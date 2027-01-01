//! Span-independent canonicalization, dependency extraction, and `Obs_0` probe
//! collection for parsed Core-QME `.qme` AST items.
//!
//! Stripping source `Span`s before hashing guarantees that comment-only edits,
//! whitespace reformats, or line-number shifts caused by editing unrelated
//! definitions above a function NEVER invalidate its content hash or trigger
//! spurious Salsa recomputations (`specs/core_qme_calculus.md` §6.2).

use crate::DefinitionHash;
use crate::infotree::{DefKind, ObsProbeKind, ObsProbeMarker};
use qme_core::cbpv::Universe;
use qme_core::lang::ast::{
    Block, EffectDecl, EffectOp, EnumDecl, EnumVariant, Expr, ExternFnDecl, FnDecl,
    HandlerOpClause, Item, MatchArm, Param, Pattern, ProofStmt, Span, SpecDecl, SpecOp,
    SpecPredicate, Stmt, StructDecl, StructField, TupleBinding, TypeExpr, TypeKind, WitnessDecl,
    ZoomChainDecl, ZoomDecl, ZoomEffectRule, ZoomModeRule,
};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

const ZERO_SPAN: Span = Span { line: 0, col: 0 };

/// Returns the primary top-level identifier name of a parsed `.qme` [`Item`].
pub fn item_name(item: &Item) -> &str {
    match item {
        Item::Effect(d) => &d.name,
        Item::Spec(d) => &d.name,
        Item::Struct(d) => &d.name,
        Item::Enum(d) => &d.name,
        Item::ExternFn(d) => &d.name,
        Item::Fn(d) => &d.name,
        Item::Zoom(d) => &d.name,
        Item::ZoomChain(d) => &d.name,
    }
}

/// Returns the [`DefKind`] classification of a parsed `.qme` [`Item`].
pub fn item_kind(item: &Item) -> DefKind {
    match item {
        Item::Effect(_) => DefKind::Effect,
        Item::Spec(_) => DefKind::Spec,
        Item::Struct(_) => DefKind::Struct,
        Item::Enum(_) => DefKind::Enum,
        Item::ExternFn(_) => DefKind::ExternFn,
        Item::Fn(_) => DefKind::Fn,
        Item::Zoom(_) => DefKind::Zoom,
        Item::ZoomChain(_) => DefKind::ZoomChain,
    }
}

/// Returns the 1-indexed source [`Span`] where the top-level [`Item`] begins.
pub fn item_span(item: &Item) -> Span {
    match item {
        Item::Effect(d) => d.span,
        Item::Spec(d) => d.span,
        Item::Struct(d) => d.span,
        Item::Enum(d) => d.span,
        Item::ExternFn(d) => d.span,
        Item::Fn(d) => d.span,
        Item::Zoom(d) => d.span,
        Item::ZoomChain(d) => d.span,
    }
}

/// Computes a collision-resistant, domain-separated SHA-256 [`DefinitionHash`] over
/// `(module_path, def_kind, def_name, canonical_item_json)`.
///
/// Distinct definition names with identical bodies ALWAYS hash to distinct digests,
/// and identical definitions across different module paths also stay domain-separated.
pub fn hash_canonical_item(
    module_path: &str,
    def_kind: DefKind,
    def_name: &str,
    canonical_item: &Item,
) -> DefinitionHash {
    let canonical_json =
        serde_json::to_string(canonical_item).unwrap_or_else(|_| format!("{canonical_item:?}"));
    let mut hasher = Sha256::new();
    hasher.update(b"core-qme:def-hash:v2\0");
    hasher.update((module_path.len() as u64).to_le_bytes());
    hasher.update(module_path.as_bytes());
    hasher.update(b"\0");
    let kind_str = def_kind.as_str();
    hasher.update((kind_str.len() as u64).to_le_bytes());
    hasher.update(kind_str.as_bytes());
    hasher.update(b"\0");
    hasher.update((def_name.len() as u64).to_le_bytes());
    hasher.update(def_name.as_bytes());
    hasher.update(b"\0");
    hasher.update((canonical_json.len() as u64).to_le_bytes());
    hasher.update(canonical_json.as_bytes());
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{byte:02x}");
    }
    DefinitionHash::from_raw_hex(hex)
}

/// Produces a clone of `item` with all source [`Span`] positions zeroed out so
/// structural equality and content hashing are invariant under comment/whitespace
/// and line-shift edits.
pub fn strip_spans_item(item: &Item) -> Item {
    match item {
        Item::Effect(d) => Item::Effect(EffectDecl {
            name: d.name.clone(),
            cfl: d.cfl,
            ops: d.ops.iter().map(strip_spans_effect_op).collect(),
            span: ZERO_SPAN,
        }),
        Item::Spec(d) => Item::Spec(SpecDecl {
            name: d.name.clone(),
            predicates: d
                .predicates
                .iter()
                .map(strip_spans_spec_predicate)
                .collect(),
            invariants: d.invariants.iter().map(strip_spans_expr).collect(),
            ops: d.ops.iter().map(strip_spans_spec_op).collect(),
            span: ZERO_SPAN,
        }),
        Item::Struct(d) => Item::Struct(StructDecl {
            name: d.name.clone(),
            type_params: d.type_params.clone(),
            fields: d
                .fields
                .iter()
                .map(|f| StructField {
                    name: f.name.clone(),
                    ty: strip_spans_type(&f.ty),
                    span: ZERO_SPAN,
                })
                .collect(),
            span: ZERO_SPAN,
        }),
        Item::Enum(d) => Item::Enum(EnumDecl {
            name: d.name.clone(),
            type_params: d.type_params.clone(),
            variants: d
                .variants
                .iter()
                .map(|v| EnumVariant {
                    name: v.name.clone(),
                    fields: v.fields.iter().map(strip_spans_type).collect(),
                    refinement: v.refinement.as_ref().map(strip_spans_expr),
                    span: ZERO_SPAN,
                })
                .collect(),
            span: ZERO_SPAN,
        }),
        Item::ExternFn(d) => Item::ExternFn(ExternFnDecl {
            name: d.name.clone(),
            params: d.params.iter().map(strip_spans_param).collect(),
            ret_ty: strip_spans_type(&d.ret_ty),
            effects: d.effects.clone(),
            span: ZERO_SPAN,
        }),
        Item::Fn(d) => Item::Fn(FnDecl {
            is_comptime: d.is_comptime,
            name: d.name.clone(),
            type_params: d.type_params.clone(),
            params: d.params.iter().map(strip_spans_param).collect(),
            ret_ty: strip_spans_type(&d.ret_ty),
            effects: d.effects.clone(),
            body: strip_spans_block(&d.body),
            span: ZERO_SPAN,
        }),
        Item::Zoom(d) => Item::Zoom(ZoomDecl {
            name: d.name.clone(),
            source_layer: d.source_layer.clone(),
            target_layer: d.target_layer.clone(),
            proven_badge: d.proven_badge,
            claimed_badge: d.claimed_badge,
            sequential_bounded: d.sequential_bounded,
            invariants: d.invariants.iter().map(strip_spans_expr).collect(),
            witnesses: d.witnesses.iter().map(strip_spans_witness).collect(),
            mode_rules: d.mode_rules.iter().map(strip_spans_zoom_mode).collect(),
            effect_rules: d.effect_rules.iter().map(strip_spans_zoom_effect).collect(),
            span: ZERO_SPAN,
        }),
        Item::ZoomChain(d) => Item::ZoomChain(ZoomChainDecl {
            name: d.name.clone(),
            edges: d.edges.clone(),
            claimed_badge: d.claimed_badge,
            allow_ts_lift: d.allow_ts_lift,
            span: ZERO_SPAN,
        }),
    }
}

fn strip_spans_effect_op(op: &EffectOp) -> EffectOp {
    EffectOp {
        name: op.name.clone(),
        params: op.params.iter().map(strip_spans_param).collect(),
        ret_ty: strip_spans_type(&op.ret_ty),
        span: ZERO_SPAN,
    }
}

fn strip_spans_spec_predicate(pred: &SpecPredicate) -> SpecPredicate {
    SpecPredicate {
        name: pred.name.clone(),
        params: pred.params.iter().map(strip_spans_param).collect(),
        body: strip_spans_expr(&pred.body),
        span: ZERO_SPAN,
    }
}

fn strip_spans_spec_op(op: &SpecOp) -> SpecOp {
    SpecOp {
        name: op.name.clone(),
        params: op.params.iter().map(strip_spans_param).collect(),
        ret_ty: strip_spans_type(&op.ret_ty),
        ensures: op.ensures.as_ref().map(strip_spans_expr),
        span: ZERO_SPAN,
    }
}

fn strip_spans_param(p: &Param) -> Param {
    Param {
        name: p.name.clone(),
        grade: p.grade,
        mode: p.mode,
        is_secret: p.is_secret,
        ty: strip_spans_type(&p.ty),
        span: ZERO_SPAN,
    }
}

fn strip_spans_type(ty: &TypeExpr) -> TypeExpr {
    let kind = match &ty.kind {
        TypeKind::Unit => TypeKind::Unit,
        TypeKind::Bool => TypeKind::Bool,
        TypeKind::Nat => TypeKind::Nat,
        TypeKind::Int => TypeKind::Int,
        TypeKind::Float => TypeKind::Float,
        TypeKind::U8 => TypeKind::U8,
        TypeKind::U32 => TypeKind::U32,
        TypeKind::U64 => TypeKind::U64,
        TypeKind::I64 => TypeKind::I64,
        TypeKind::Usize => TypeKind::Usize,
        TypeKind::String => TypeKind::String,
        TypeKind::View => TypeKind::View,
        TypeKind::Cap(eff) => TypeKind::Cap(eff.clone()),
        TypeKind::Named {
            name,
            type_args,
            value_indices,
        } => TypeKind::Named {
            name: name.clone(),
            type_args: type_args.iter().map(strip_spans_type).collect(),
            value_indices: value_indices.iter().map(strip_spans_expr).collect(),
        },
        TypeKind::Refined { var, base, pred } => TypeKind::Refined {
            var: var.clone(),
            base: Box::new(strip_spans_type(base)),
            pred: Box::new(strip_spans_expr(pred)),
        },
        TypeKind::Tuple(elems) => TypeKind::Tuple(elems.iter().map(strip_spans_type).collect()),
        TypeKind::Fn {
            closure_mode,
            params,
            ret,
            effects,
        } => TypeKind::Fn {
            closure_mode: *closure_mode,
            params: params.iter().map(strip_spans_type).collect(),
            ret: Box::new(strip_spans_type(ret)),
            effects: effects.clone(),
        },
        TypeKind::Lazy(inner) => TypeKind::Lazy(Box::new(strip_spans_type(inner))),
        TypeKind::Infer => TypeKind::Infer,
    };
    TypeExpr {
        grade: ty.grade,
        mode: ty.mode,
        is_secret: ty.is_secret,
        kind,
    }
}

fn strip_spans_witness(w: &WitnessDecl) -> WitnessDecl {
    WitnessDecl {
        name: w.name.clone(),
        expr: strip_spans_expr(&w.expr),
        span: ZERO_SPAN,
    }
}

fn strip_spans_zoom_mode(m: &ZoomModeRule) -> ZoomModeRule {
    ZoomModeRule {
        binding: m.binding.clone(),
        low_mode: m.low_mode,
        high_mode: m.high_mode,
        lexical_discharge_proved: m.lexical_discharge_proved,
        span: ZERO_SPAN,
    }
}

fn strip_spans_zoom_effect(e: &ZoomEffectRule) -> ZoomEffectRule {
    ZoomEffectRule {
        effect: e.effect.clone(),
        is_private_provide: e.is_private_provide,
        outer_context_cannot_intercept: e.outer_context_cannot_intercept,
        retained_in_high: e.retained_in_high,
        span: ZERO_SPAN,
    }
}

fn strip_spans_block(block: &Block) -> Block {
    Block {
        stmts: block.stmts.iter().map(strip_spans_stmt).collect(),
        tail_expr: block
            .tail_expr
            .as_ref()
            .map(|e| Box::new(strip_spans_expr(e))),
        span: ZERO_SPAN,
    }
}

fn strip_spans_proof_stmt(stmt: &ProofStmt) -> ProofStmt {
    match stmt {
        ProofStmt::Decreases(e, _) => ProofStmt::Decreases(strip_spans_expr(e), ZERO_SPAN),
        ProofStmt::Assert(e, _) => ProofStmt::Assert(strip_spans_expr(e), ZERO_SPAN),
        ProofStmt::DefEq { lhs, rhs, .. } => ProofStmt::DefEq {
            lhs: strip_spans_expr(lhs),
            rhs: strip_spans_expr(rhs),
            span: ZERO_SPAN,
        },
    }
}

fn strip_spans_stmt(stmt: &Stmt) -> Stmt {
    match stmt {
        Stmt::Let {
            name,
            mutable,
            grade,
            mode,
            is_secret,
            is_comptime,
            ty,
            value,
            ..
        } => Stmt::Let {
            name: name.clone(),
            mutable: *mutable,
            grade: *grade,
            mode: *mode,
            is_secret: *is_secret,
            is_comptime: *is_comptime,
            ty: ty.as_ref().map(strip_spans_type),
            value: strip_spans_expr(value),
            span: ZERO_SPAN,
        },
        Stmt::LetTuple {
            bindings,
            grade,
            mode,
            is_secret,
            is_comptime,
            ty,
            value,
            ..
        } => Stmt::LetTuple {
            bindings: bindings
                .iter()
                .map(|b| TupleBinding {
                    name: b.name.clone(),
                    mutable: b.mutable,
                    span: ZERO_SPAN,
                })
                .collect(),
            grade: *grade,
            mode: *mode,
            is_secret: *is_secret,
            is_comptime: *is_comptime,
            ty: ty.as_ref().map(strip_spans_type),
            value: strip_spans_expr(value),
            span: ZERO_SPAN,
        },
        Stmt::Assign { name, value, .. } => Stmt::Assign {
            name: name.clone(),
            value: strip_spans_expr(value),
            span: ZERO_SPAN,
        },
        Stmt::IndexAssign {
            target,
            index,
            value,
            ..
        } => Stmt::IndexAssign {
            target: target.clone(),
            index: strip_spans_expr(index),
            value: strip_spans_expr(value),
            span: ZERO_SPAN,
        },
        Stmt::FieldAssign {
            target,
            field,
            value,
            ..
        } => Stmt::FieldAssign {
            target: target.clone(),
            field: field.clone(),
            value: strip_spans_expr(value),
            span: ZERO_SPAN,
        },
        Stmt::Break { .. } => Stmt::Break { span: ZERO_SPAN },
        Stmt::Continue { .. } => Stmt::Continue { span: ZERO_SPAN },
        Stmt::Return { value, .. } => Stmt::Return {
            value: strip_spans_expr(value),
            span: ZERO_SPAN,
        },
        Stmt::Defer {
            binding,
            cleanup,
            body,
            ..
        } => Stmt::Defer {
            binding: binding.clone(),
            cleanup: strip_spans_expr(cleanup),
            body: strip_spans_block(body),
            span: ZERO_SPAN,
        },
        Stmt::For {
            var,
            start,
            end,
            inclusive,
            body,
            ..
        } => Stmt::For {
            var: var.clone(),
            start: strip_spans_expr(start),
            end: strip_spans_expr(end),
            inclusive: *inclusive,
            body: strip_spans_block(body),
            span: ZERO_SPAN,
        },
        Stmt::While { cond, body, .. } => Stmt::While {
            cond: strip_spans_expr(cond),
            body: strip_spans_block(body),
            span: ZERO_SPAN,
        },
        Stmt::Loop { body, .. } => Stmt::Loop {
            body: strip_spans_block(body),
            span: ZERO_SPAN,
        },
        Stmt::If {
            cond,
            then_block,
            else_block,
            ..
        } => Stmt::If {
            cond: strip_spans_expr(cond),
            then_block: strip_spans_block(then_block),
            else_block: else_block.as_ref().map(strip_spans_block),
            span: ZERO_SPAN,
        },
        Stmt::ProofBlock { stmts, .. } => Stmt::ProofBlock {
            stmts: stmts.iter().map(strip_spans_proof_stmt).collect(),
            span: ZERO_SPAN,
        },
        Stmt::ObsBlock { exprs, .. } => Stmt::ObsBlock {
            exprs: exprs.iter().map(strip_spans_expr).collect(),
            span: ZERO_SPAN,
        },
        Stmt::Expr { expr, .. } => Stmt::Expr {
            expr: strip_spans_expr(expr),
            span: ZERO_SPAN,
        },
    }
}

fn strip_spans_pattern(pat: &Pattern) -> Pattern {
    match pat {
        Pattern::Wildcard(_) => Pattern::Wildcard(ZERO_SPAN),
        Pattern::Unit(_) => Pattern::Unit(ZERO_SPAN),
        Pattern::Int(n, _) => Pattern::Int(*n, ZERO_SPAN),
        Pattern::Bool(b, _) => Pattern::Bool(*b, ZERO_SPAN),
        Pattern::Var(v, _) => Pattern::Var(v.clone(), ZERO_SPAN),
        Pattern::Tuple(pats, _) => {
            Pattern::Tuple(pats.iter().map(strip_spans_pattern).collect(), ZERO_SPAN)
        }
        Pattern::Struct {
            name, fields, rest, ..
        } => Pattern::Struct {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, p)| (k.clone(), strip_spans_pattern(p)))
                .collect(),
            rest: *rest,
            span: ZERO_SPAN,
        },
        Pattern::Enum {
            enum_name,
            variant,
            fields,
            ..
        } => Pattern::Enum {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: fields.iter().map(strip_spans_pattern).collect(),
            span: ZERO_SPAN,
        },
    }
}

fn strip_spans_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::Unit(_) => Expr::Unit(ZERO_SPAN),
        Expr::Int(v, _) => Expr::Int(*v, ZERO_SPAN),
        Expr::Float(s, _) => Expr::Float(s.clone(), ZERO_SPAN),
        Expr::Bool(b, _) => Expr::Bool(*b, ZERO_SPAN),
        Expr::Str(s, _) => Expr::Str(s.clone(), ZERO_SPAN),
        Expr::Var(s, _) => Expr::Var(s.clone(), ZERO_SPAN),
        Expr::Binary { op, lhs, rhs, .. } => Expr::Binary {
            op: *op,
            lhs: Box::new(strip_spans_expr(lhs)),
            rhs: Box::new(strip_spans_expr(rhs)),
            span: ZERO_SPAN,
        },
        Expr::Unary { op, operand, .. } => Expr::Unary {
            op: *op,
            operand: Box::new(strip_spans_expr(operand)),
            span: ZERO_SPAN,
        },
        Expr::Call { callee, args, .. } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(strip_spans_expr).collect(),
            span: ZERO_SPAN,
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
            ..
        } => Expr::MethodCall {
            receiver: Box::new(strip_spans_expr(receiver)),
            method: method.clone(),
            args: args.iter().map(strip_spans_expr).collect(),
            span: ZERO_SPAN,
        },
        Expr::Field { base, field, .. } => Expr::Field {
            base: Box::new(strip_spans_expr(base)),
            field: field.clone(),
            span: ZERO_SPAN,
        },
        Expr::Index { base, index, .. } => Expr::Index {
            base: Box::new(strip_spans_expr(base)),
            index: Box::new(strip_spans_expr(index)),
            span: ZERO_SPAN,
        },
        Expr::Tuple(elems, _) => {
            Expr::Tuple(elems.iter().map(strip_spans_expr).collect(), ZERO_SPAN)
        }
        Expr::ArrayLit(elems, _) => {
            Expr::ArrayLit(elems.iter().map(strip_spans_expr).collect(), ZERO_SPAN)
        }
        Expr::StructLit {
            name, fields, base, ..
        } => Expr::StructLit {
            name: name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), strip_spans_expr(v)))
                .collect(),
            base: base.as_ref().map(|b| Box::new(strip_spans_expr(b))),
            span: ZERO_SPAN,
        },
        Expr::Match {
            scrutinee, arms, ..
        } => Expr::Match {
            scrutinee: Box::new(strip_spans_expr(scrutinee)),
            arms: arms
                .iter()
                .map(|arm| MatchArm {
                    pattern: strip_spans_pattern(&arm.pattern),
                    guard: arm.guard.as_ref().map(strip_spans_expr),
                    body: strip_spans_expr(&arm.body),
                    span: ZERO_SPAN,
                })
                .collect(),
            span: ZERO_SPAN,
        },
        Expr::Region { name, body, .. } => Expr::Region {
            name: name.clone(),
            body: strip_spans_block(body),
            span: ZERO_SPAN,
        },
        Expr::Provide {
            cap_name,
            effect_name,
            clauses,
            body,
            ..
        } => Expr::Provide {
            cap_name: cap_name.clone(),
            effect_name: effect_name.clone(),
            clauses: clauses
                .iter()
                .map(|c| HandlerOpClause {
                    name: c.name.clone(),
                    params: c.params.iter().map(strip_spans_param).collect(),
                    ret_ty: c.ret_ty.as_ref().map(strip_spans_type),
                    body: strip_spans_block(&c.body),
                    span: ZERO_SPAN,
                })
                .collect(),
            body: strip_spans_block(body),
            span: ZERO_SPAN,
        },
        Expr::Perform { cap, op, args, .. } => Expr::Perform {
            cap: cap.clone(),
            op: op.clone(),
            args: args.iter().map(strip_spans_expr).collect(),
            span: ZERO_SPAN,
        },
        Expr::Closure {
            mode, params, body, ..
        } => Expr::Closure {
            mode: *mode,
            params: params.iter().map(strip_spans_param).collect(),
            body: Box::new(strip_spans_expr(body)),
            span: ZERO_SPAN,
        },
        Expr::Thunk { body, .. } => Expr::Thunk {
            body: Box::new(strip_spans_expr(body)),
            span: ZERO_SPAN,
        },
        Expr::Lazy { body, .. } => Expr::Lazy {
            body: Box::new(strip_spans_expr(body)),
            span: ZERO_SPAN,
        },
        Expr::ObsProbe { args, .. } => Expr::ObsProbe {
            args: args.iter().map(strip_spans_expr).collect(),
            span: ZERO_SPAN,
        },
        Expr::ObsDiagram { label, args, .. } => Expr::ObsDiagram {
            label: label.clone(),
            args: args.iter().map(strip_spans_expr).collect(),
            span: ZERO_SPAN,
        },
        Expr::DefEq { lhs, rhs, .. } => Expr::DefEq {
            lhs: Box::new(strip_spans_expr(lhs)),
            rhs: Box::new(strip_spans_expr(rhs)),
            span: ZERO_SPAN,
        },
        Expr::Forall { var, ty, body, .. } => Expr::Forall {
            var: var.clone(),
            ty: ty.clone(),
            body: Box::new(strip_spans_expr(body)),
            span: ZERO_SPAN,
        },
        Expr::Exists { var, ty, body, .. } => Expr::Exists {
            var: var.clone(),
            ty: ty.clone(),
            body: Box::new(strip_spans_expr(body)),
            span: ZERO_SPAN,
        },
        Expr::Block(b) => Expr::Block(strip_spans_block(b)),
    }
}

/// Extracts sorted, deduplicated candidate intra-module dependency names
/// referenced by `item` (excluding self-references).
pub fn extract_direct_deps(item: &Item) -> Vec<String> {
    let mut deps = BTreeSet::new();
    let self_name = item_name(item);

    match item {
        Item::Effect(d) => {
            for op in &d.ops {
                for p in &op.params {
                    collect_deps_type(&p.ty, &mut deps);
                }
                collect_deps_type(&op.ret_ty, &mut deps);
            }
        }
        Item::Spec(d) => {
            for inv in &d.invariants {
                collect_deps_expr(inv, &mut deps);
            }
            for pred in &d.predicates {
                for p in &pred.params {
                    collect_deps_type(&p.ty, &mut deps);
                }
                collect_deps_expr(&pred.body, &mut deps);
            }
            for op in &d.ops {
                for p in &op.params {
                    collect_deps_type(&p.ty, &mut deps);
                }
                collect_deps_type(&op.ret_ty, &mut deps);
                if let Some(ens) = &op.ensures {
                    collect_deps_expr(ens, &mut deps);
                }
            }
        }
        Item::Struct(d) => {
            for f in &d.fields {
                collect_deps_type(&f.ty, &mut deps);
            }
            for tp in &d.type_params {
                deps.remove(tp);
            }
        }
        Item::Enum(d) => {
            for v in &d.variants {
                for fty in &v.fields {
                    collect_deps_type(fty, &mut deps);
                }
                if let Some(ref_expr) = &v.refinement {
                    collect_deps_expr(ref_expr, &mut deps);
                }
            }
            for tp in &d.type_params {
                deps.remove(tp);
            }
        }
        Item::ExternFn(d) => {
            for eff in &d.effects {
                deps.insert(eff.clone());
            }
            for p in &d.params {
                collect_deps_type(&p.ty, &mut deps);
            }
            collect_deps_type(&d.ret_ty, &mut deps);
        }
        Item::Fn(d) => {
            for eff in &d.effects {
                deps.insert(eff.clone());
            }
            for p in &d.params {
                collect_deps_type(&p.ty, &mut deps);
            }
            collect_deps_type(&d.ret_ty, &mut deps);
            collect_deps_block(&d.body, &mut deps);
            for tp in &d.type_params {
                deps.remove(tp);
            }
        }
        Item::Zoom(d) => {
            deps.insert(d.source_layer.clone());
            deps.insert(d.target_layer.clone());
            for er in &d.effect_rules {
                deps.insert(er.effect.clone());
            }
            for inv in &d.invariants {
                collect_deps_expr(inv, &mut deps);
            }
            for w in &d.witnesses {
                collect_deps_expr(&w.expr, &mut deps);
            }
        }
        Item::ZoomChain(d) => {
            for edge in &d.edges {
                deps.insert(edge.clone());
            }
        }
    }

    deps.remove(self_name);
    deps.into_iter().collect()
}

fn collect_deps_type(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match &ty.kind {
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Nat
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::U8
        | TypeKind::U32
        | TypeKind::U64
        | TypeKind::I64
        | TypeKind::Usize
        | TypeKind::String
        | TypeKind::View => {}
        TypeKind::Cap(eff) => {
            out.insert(eff.clone());
        }
        TypeKind::Named {
            name,
            type_args,
            value_indices,
        } => {
            out.insert(name.clone());
            for ta in type_args {
                collect_deps_type(ta, out);
            }
            for idx in value_indices {
                collect_deps_expr(idx, out);
            }
        }
        TypeKind::Refined { base, pred, .. } => {
            collect_deps_type(base, out);
            collect_deps_expr(pred, out);
        }
        TypeKind::Tuple(elems) => {
            for e in elems {
                collect_deps_type(e, out);
            }
        }
        TypeKind::Fn {
            params,
            ret,
            effects,
            ..
        } => {
            for p in params {
                collect_deps_type(p, out);
            }
            collect_deps_type(ret, out);
            for eff in effects {
                out.insert(eff.clone());
            }
        }
        TypeKind::Lazy(inner) => collect_deps_type(inner, out),
        TypeKind::Infer => {}
    }
}

fn collect_deps_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Wildcard(_)
        | Pattern::Unit(_)
        | Pattern::Int(_, _)
        | Pattern::Bool(_, _)
        | Pattern::Var(_, _) => {}
        Pattern::Tuple(pats, _) => {
            for p in pats {
                collect_deps_pattern(p, out);
            }
        }
        Pattern::Struct { name, fields, .. } => {
            out.insert(name.clone());
            for (_, p) in fields {
                collect_deps_pattern(p, out);
            }
        }
        Pattern::Enum {
            enum_name, fields, ..
        } => {
            if let Some(en) = enum_name {
                out.insert(en.clone());
            }
            for p in fields {
                collect_deps_pattern(p, out);
            }
        }
    }
}

fn collect_deps_block(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { ty, value, .. } | Stmt::LetTuple { ty, value, .. } => {
                if let Some(t) = ty {
                    collect_deps_type(t, out);
                }
                collect_deps_expr(value, out);
            }
            Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. } => {
                collect_deps_expr(value, out);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                collect_deps_expr(index, out);
                collect_deps_expr(value, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_deps_expr(cleanup, out);
                collect_deps_block(body, out);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_deps_expr(start, out);
                collect_deps_expr(end, out);
                collect_deps_block(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_deps_expr(cond, out);
                collect_deps_block(body, out);
            }
            Stmt::Loop { body, .. } => collect_deps_block(body, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_deps_expr(cond, out);
                collect_deps_block(then_block, out);
                if let Some(eb) = else_block {
                    collect_deps_block(eb, out);
                }
            }
            Stmt::ProofBlock { stmts, .. } => {
                for ps in stmts {
                    match ps {
                        ProofStmt::Decreases(e, _) | ProofStmt::Assert(e, _) => {
                            collect_deps_expr(e, out);
                        }
                        ProofStmt::DefEq { lhs, rhs, .. } => {
                            collect_deps_expr(lhs, out);
                            collect_deps_expr(rhs, out);
                        }
                    }
                }
            }
            Stmt::ObsBlock { exprs, .. } => {
                for e in exprs {
                    collect_deps_expr(e, out);
                }
            }
            Stmt::Expr { expr, .. } => collect_deps_expr(expr, out),
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_deps_expr(tail, out);
    }
}

fn collect_deps_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _) => {}
        Expr::Var(name, _) => {
            // `E::V` depends on the enum `E`; a plain name may be a function used as a value.
            // Names of locals resolve to nothing and are filtered out by the engine.
            let def = name.split_once("::").map_or(name.as_str(), |(head, _)| head);
            out.insert(def.to_string());
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_deps_expr(lhs, out);
            collect_deps_expr(rhs, out);
        }
        Expr::Unary { operand, .. } => collect_deps_expr(operand, out),
        Expr::Call { callee, args, .. } => {
            out.insert(callee.clone());
            if let Some((prefix, _)) = callee.split_once("::") {
                out.insert(prefix.to_string());
            }
            for a in args {
                collect_deps_expr(a, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_deps_expr(receiver, out);
            for a in args {
                collect_deps_expr(a, out);
            }
        }
        Expr::Field { base, .. } => collect_deps_expr(base, out),
        Expr::Index { base, index, .. } => {
            collect_deps_expr(base, out);
            collect_deps_expr(index, out);
        }
        Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::ObsProbe { args, .. }
        | Expr::ObsDiagram { args, .. }
        | Expr::Perform { args, .. } => {
            for a in args {
                collect_deps_expr(a, out);
            }
        }
        Expr::StructLit {
            name, fields, base, ..
        } => {
            out.insert(name.clone());
            if let Some(b) = base {
                collect_deps_expr(b, out);
            }
            for (_, v) in fields {
                collect_deps_expr(v, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_deps_expr(scrutinee, out);
            for arm in arms {
                collect_deps_pattern(&arm.pattern, out);
                if let Some(g) = &arm.guard {
                    collect_deps_expr(g, out);
                }
                collect_deps_expr(&arm.body, out);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => collect_deps_block(body, out),
        Expr::Provide {
            effect_name,
            clauses,
            body,
            ..
        } => {
            out.insert(effect_name.clone());
            for c in clauses {
                for p in &c.params {
                    collect_deps_type(&p.ty, out);
                }
                if let Some(rt) = &c.ret_ty {
                    collect_deps_type(rt, out);
                }
                collect_deps_block(&c.body, out);
            }
            collect_deps_block(body, out);
        }
        Expr::Closure { params, body, .. } => {
            for p in params {
                collect_deps_type(&p.ty, out);
            }
            collect_deps_expr(body, out);
        }
        Expr::Thunk { body, .. }
        | Expr::Lazy { body, .. }
        | Expr::Forall { body, .. }
        | Expr::Exists { body, .. } => {
            collect_deps_expr(body, out);
        }
    }
}

/// Collects all Grade-0 observational (`Obs_0`) probe and diagram markers inside `item`.
///
/// Every emitted [`ObsProbeMarker`] is tagged with [`Universe::Obs0`] and
/// `erased_before_mir = true`, reflecting strict `Exec <= Prop_0 < Obs_0` isolation.
pub fn collect_obs_probes(item: &Item) -> Vec<ObsProbeMarker> {
    let mut markers = Vec::new();
    if let Item::Fn(func) = item {
        collect_obs_block(&func.body, &mut markers);
    }
    markers
}

fn collect_obs_block(block: &Block, out: &mut Vec<ObsProbeMarker>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => collect_obs_expr(value, out),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                collect_obs_expr(index, out);
                collect_obs_expr(value, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_obs_expr(cleanup, out);
                collect_obs_block(body, out);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_obs_expr(start, out);
                collect_obs_expr(end, out);
                collect_obs_block(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_obs_expr(cond, out);
                collect_obs_block(body, out);
            }
            Stmt::Loop { body, .. } => collect_obs_block(body, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_obs_expr(cond, out);
                collect_obs_block(then_block, out);
                if let Some(eb) = else_block {
                    collect_obs_block(eb, out);
                }
            }
            Stmt::ProofBlock { .. } => {}
            Stmt::ObsBlock { exprs, .. } => {
                if exprs.is_empty() {
                    out.push(ObsProbeMarker {
                        universe: Universe::Obs0,
                        kind: ObsProbeKind::ObsBlock,
                        label: None,
                        args: Vec::new(),
                        erased_before_mir: true,
                    });
                } else {
                    for expr in exprs {
                        let before = out.len();
                        collect_obs_expr(expr, out);
                        if out.len() == before {
                            out.push(ObsProbeMarker {
                                universe: Universe::Obs0,
                                kind: ObsProbeKind::ObsBlock,
                                label: None,
                                args: vec![expr.to_string()],
                                erased_before_mir: true,
                            });
                        }
                    }
                }
            }
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_obs_expr(tail, out);
    }
}

fn collect_obs_expr(expr: &Expr, out: &mut Vec<ObsProbeMarker>) {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _) => {}
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_obs_expr(lhs, out);
            collect_obs_expr(rhs, out);
        }
        Expr::Unary { operand, .. } => collect_obs_expr(operand, out),
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => {
            for a in args {
                collect_obs_expr(a, out);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_obs_expr(b, out);
            }
            for (_, v) in fields {
                collect_obs_expr(v, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_obs_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_obs_expr(g, out);
                }
                collect_obs_expr(&arm.body, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_obs_expr(receiver, out);
            for a in args {
                collect_obs_expr(a, out);
            }
        }
        Expr::Field { base, .. } => collect_obs_expr(base, out),
        Expr::Index { base, index, .. } => {
            collect_obs_expr(base, out);
            collect_obs_expr(index, out);
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            collect_obs_block(body, out);
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                collect_obs_block(&c.body, out);
            }
            collect_obs_block(body, out);
        }
        Expr::Closure { body, .. }
        | Expr::Thunk { body, .. }
        | Expr::Lazy { body, .. }
        | Expr::Forall { body, .. }
        | Expr::Exists { body, .. } => collect_obs_expr(body, out),
        Expr::ObsProbe { args, .. } => {
            out.push(ObsProbeMarker {
                universe: Universe::Obs0,
                kind: ObsProbeKind::Probe,
                label: None,
                args: args.iter().map(ToString::to_string).collect(),
                erased_before_mir: true,
            });
        }
        Expr::ObsDiagram { label, args, .. } => {
            out.push(ObsProbeMarker {
                universe: Universe::Obs0,
                kind: ObsProbeKind::Diagram,
                label: Some(label.clone()),
                args: args.iter().map(ToString::to_string).collect(),
                erased_before_mir: true,
            });
        }
    }
}
