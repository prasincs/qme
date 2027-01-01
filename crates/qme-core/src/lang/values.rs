//! Value restriction: types and operands refer only to immutable values (ADR-041).
//!
//! A type that mentions a `let mut` changes meaning when the variable does, and an operand read
//! before a later operand assigns it is no longer equal to the variable. This pass runs after
//! [`binders`](super::binders), when a name means one variable, and names the value instead:
//!
//! ```text
//! let i: { v: Int | v >= m } = 1;   =>   let m' = m; let i: { v: Int | v >= m' } = 1;
//! g(n, { n = 5; 1 })                =>   { let n' = n; g(n', { n = 5; 1 }) }
//! ```

use crate::lang::ast::{Block, Expr, Param, Span, Stmt, TypeExpr, TypeKind};
use crate::lang::binders::{display, snapshot};
use crate::lang::checker::{collect_assigned_vars_expr, collect_free_vars};
use crate::modes::Mode;
use crate::qtt::Grade;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Values {
    /// Variables assigned anywhere in the function.
    pub(crate) mutated: BTreeSet<String>,
    /// Those assigned in a handler clause or closure, so any call may change them.
    pub(crate) mutated_by_calls: BTreeSet<String>,
    pub(crate) next_id: usize,
}

fn bind_value(name: String, grade: Grade, value: Expr, span: Span) -> Stmt {
    Stmt::Let {
        name,
        mutable: false,
        grade,
        mode: Mode::global_shared(),
        is_secret: false,
        is_comptime: false,
        ty: None,
        value,
        span,
    }
}

/// Runs `stmts` before `expr`, in a block only if there are any.
pub(crate) fn prepend(stmts: Vec<Stmt>, expr: &mut Expr) {
    if !stmts.is_empty() {
        let span = expr.span();
        let tail = std::mem::replace(expr, Expr::Unit(span));
        *expr = Expr::Block(Block { stmts, tail_expr: Some(Box::new(tail)), span });
    }
}

/// Whether evaluating `expr` can run a handler clause or closure body.
pub(crate) fn may_call(expr: &Expr) -> bool {
    match expr {
        Expr::Unit(_) | Expr::Int(..) | Expr::Float(..) | Expr::Bool(..) | Expr::Str(..) => false,
        Expr::Var(..) | Expr::Closure { .. } | Expr::Thunk { .. } | Expr::Lazy { .. } => false,
        Expr::Binary { lhs, rhs, .. } => may_call(lhs) || may_call(rhs),
        Expr::Unary { operand: e, .. } | Expr::Field { base: e, .. } => may_call(e),
        Expr::Index { base, index, .. } => may_call(base) || may_call(index),
        Expr::Tuple(items, _) | Expr::ArrayLit(items, _) => items.iter().any(may_call),
        _ => true,
    }
}

impl Values {
    fn snapshot_of(&mut self, text: &str) -> String {
        let name = snapshot(&display(text), self.next_id);
        self.next_id += 1;
        name
    }

    fn assigned_by(&self, expr: &Expr) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        collect_assigned_vars_expr(expr, &mut out);
        if may_call(expr) {
            out.extend(self.mutated_by_calls.iter().cloned());
        }
        out
    }

    /// Names the value of each operand that a later one may change, keeping evaluation order.
    fn operands(&mut self, mut operands: Vec<&mut Expr>) -> Vec<Stmt> {
        let mut assigned_later = BTreeSet::new();
        let mut count = 0;
        for (i, operand) in operands.iter().enumerate().rev() {
            let mut reads = BTreeSet::new();
            if !assigned_later.is_empty() {
                collect_free_vars(operand, &mut BTreeSet::new(), &mut reads);
            }
            if !reads.is_disjoint(&assigned_later) {
                count = i + 1;
                break;
            }
            assigned_later.extend(self.assigned_by(operand));
        }
        let mut stmts = Vec::new();
        for operand in operands.iter_mut().take(count) {
            let is_value = match &**operand {
                Expr::Var(name, _) => !self.mutated.contains(name),
                Expr::Unit(_) | Expr::Int(..) | Expr::Float(..) | Expr::Bool(..) => true,
                Expr::Str(..) => true,
                Expr::Closure { .. } | Expr::Thunk { .. } | Expr::Lazy { .. } => true,
                _ => false,
            };
            if !is_value {
                let span = operand.span();
                let name = self.snapshot_of(&operand.to_string());
                let value = std::mem::replace(&mut **operand, Expr::Var(name.clone(), span));
                stmts.push(bind_value(name, Grade::Omega, value, span));
            }
        }
        stmts
    }

    /// Makes the types refer to the current value of each mutable variable they mention.
    fn types<'t>(&mut self, types: impl Iterator<Item = &'t mut TypeExpr>, span: Span) -> Vec<Stmt> {
        let mut names = BTreeMap::new();
        for ty in types {
            self.ty(ty, &mut names);
        }
        names
            .into_iter()
            .map(|(var, name)| bind_value(name, Grade::Zero, Expr::Var(var, span), span))
            .collect()
    }

    fn ty(&mut self, ty: &mut TypeExpr, names: &mut BTreeMap<String, String>) {
        match &mut ty.kind {
            TypeKind::Named { type_args, value_indices, .. } => {
                for t in type_args {
                    self.ty(t, names);
                }
                for e in value_indices {
                    self.index(e, None, names);
                }
            }
            TypeKind::Refined { var, base, pred } => {
                self.ty(base, names);
                self.index(pred, Some(var), names);
            }
            TypeKind::Tuple(items) => {
                for t in items {
                    self.ty(t, names);
                }
            }
            TypeKind::Fn { params, ret, .. } => {
                for t in params {
                    self.ty(t, names);
                }
                self.ty(ret, names);
            }
            TypeKind::Lazy(inner) => self.ty(inner, names),
            _ => {}
        }
    }

    fn index(&mut self, expr: &mut Expr, bound: Option<&str>, names: &mut BTreeMap<String, String>) {
        match expr {
            Expr::Var(name, _) if bound != Some(name) && self.mutated.contains(name) => {
                let value = match names.get(name) {
                    Some(value) => value.clone(),
                    None => {
                        let value = self.snapshot_of(name);
                        names.insert(name.clone(), value.clone());
                        value
                    }
                };
                *name = value;
            }
            _ => for_each_child(expr, &mut |e| self.index(e, bound, names)),
        }
    }

    pub(crate) fn block(&mut self, block: &mut Block) {
        for mut stmt in std::mem::take(&mut block.stmts) {
            let before = self.stmt(&mut stmt);
            block.stmts.extend(before);
            block.stmts.push(stmt);
        }
        if let Some(tail) = &mut block.tail_expr {
            self.expr(tail);
        }
    }

    /// Rewrites `stmt` and returns what must run before it.
    fn stmt(&mut self, stmt: &mut Stmt) -> Vec<Stmt> {
        match stmt {
            Stmt::Let { ty, value, span, .. } | Stmt::LetTuple { ty, value, span, .. } => {
                self.expr(value);
                return self.types(ty.iter_mut(), *span);
            }
            Stmt::IndexAssign { index, value, .. } => {
                self.expr(index);
                self.expr(value);
                return self.operands(vec![index, value]);
            }
            Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => self.expr(value),
            Stmt::Defer { cleanup, body, .. } => {
                self.expr(cleanup);
                self.block(body);
            }
            Stmt::For { start, end, body, .. } => {
                self.expr(start);
                self.expr(end);
                self.block(body);
                return self.operands(vec![start, end]);
            }
            Stmt::While { cond, body, .. } => {
                self.expr(cond);
                self.block(body);
            }
            Stmt::Loop { body, .. } => self.block(body),
            Stmt::If { cond, then_block, else_block, .. } => {
                self.expr(cond);
                self.block(then_block);
                if let Some(else_block) = else_block {
                    self.block(else_block);
                }
            }
            // Pure, so nothing in them can change a variable.
            Stmt::ProofBlock { .. } | Stmt::ObsBlock { .. } => {}
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
        Vec::new()
    }

    fn params(&mut self, params: &mut [Param], span: Span) -> Vec<Stmt> {
        self.types(params.iter_mut().map(|p| &mut p.ty), span)
    }

    fn expr(&mut self, expr: &mut Expr) {
        for_each_child(expr, &mut |e| self.expr(e));
        let before = match expr {
            Expr::Binary { lhs, rhs, .. } => self.operands(vec![lhs, rhs]),
            Expr::Index { base, index, .. } => self.operands(vec![base, index]),
            Expr::Call { args, .. } | Expr::Perform { args, .. } => {
                self.operands(args.iter_mut().collect())
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.operands(std::iter::once(&mut **receiver).chain(args).collect())
            }
            Expr::Tuple(items, _) | Expr::ArrayLit(items, _) => {
                self.operands(items.iter_mut().collect())
            }
            Expr::StructLit { fields, base, .. } => {
                let fields = fields.iter_mut().map(|(_, value)| value);
                self.operands(base.as_deref_mut().into_iter().chain(fields).collect())
            }
            Expr::Match { arms, .. } => {
                for guard in arms.iter_mut().filter_map(|arm| arm.guard.as_mut()) {
                    self.expr(guard);
                }
                Vec::new()
            }
            Expr::Region { body, .. } | Expr::Block(body) => {
                self.block(body);
                Vec::new()
            }
            Expr::Provide { clauses, body, span, .. } => {
                self.block(body);
                let mut before = Vec::new();
                for clause in clauses {
                    self.block(&mut clause.body);
                    before.extend(self.params(&mut clause.params, *span));
                    before.extend(self.types(clause.ret_ty.iter_mut(), *span));
                }
                before
            }
            Expr::Closure { params, span, .. } => self.params(params, *span),
            _ => Vec::new(),
        };
        prepend(before, expr);
    }
}

/// Visits the direct subexpressions of `expr`. Blocks and match guards are left to the caller.
fn for_each_child(expr: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    match expr {
        Expr::Unit(_) | Expr::Int(..) | Expr::Float(..) | Expr::Bool(..) | Expr::Str(..) => {}
        Expr::Var(..) | Expr::Region { .. } | Expr::Block(_) | Expr::Provide { .. } => {}
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            f(lhs);
            f(rhs);
        }
        Expr::Index { base, index, .. } => {
            f(base);
            f(index);
        }
        Expr::Unary { operand: e, .. }
        | Expr::Field { base: e, .. }
        | Expr::Closure { body: e, .. }
        | Expr::Thunk { body: e, .. }
        | Expr::Lazy { body: e, .. }
        | Expr::Forall { body: e, .. }
        | Expr::Exists { body: e, .. } => f(e),
        Expr::Call { args, .. }
        | Expr::Perform { args, .. }
        | Expr::ObsProbe { args, .. }
        | Expr::ObsDiagram { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _) => args.iter_mut().for_each(f),
        Expr::MethodCall { receiver, args, .. } => {
            f(receiver);
            args.iter_mut().for_each(f);
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(base) = base {
                f(base);
            }
            for (_, value) in fields {
                f(value);
            }
        }
        Expr::Match { scrutinee, arms, .. } => {
            f(scrutinee);
            for arm in arms {
                f(&mut arm.body);
            }
        }
    }
}
