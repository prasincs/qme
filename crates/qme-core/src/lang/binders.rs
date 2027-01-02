//! Binder identity: no two binders in a function share a name (ADR-040).
//!
//! The checker's types, solver facts and environment refer to variables by name. That is sound
//! only if a name means one variable, so this pass runs before checking and renames any local
//! binder that reuses a name already seen in the function. Names are restored for display.

use crate::lang::ast::{Block, Expr, FnDecl, Param, Pattern, ProofStmt, Stmt, TypeExpr, TypeKind};
use crate::lang::checker::{
    collect_assigned_vars_block, collect_assigned_vars_expr, collect_free_vars,
};
use crate::lang::values::{Values, prepend};
use qme_smt::CounterexampleModel;
use std::collections::BTreeSet;

/// Separates a source name from its identity. The lexer rejects it, so no program can spell it.
const MARK: char = '\u{E000}';

/// Follows `MARK` in the name of a value.
const SNAPSHOT: char = '\u{E001}';

/// Calls to these always reach the builtin, even when a local variable has the same name.
pub(crate) const BUILTIN_FNS: &[&str] = &[
    "carry_split",
    "carry_split_signed",
    "ct_eq",
    "declassify_ct",
    "filter",
    "float_to_int",
    "fold",
    "force",
    "int_to_float",
    "map",
    "print_float",
    "print_int",
    "print_str",
    "range",
    "read_file",
    "resume",
    "str_byte_at",
    "str_concat",
    "str_eq",
    "str_len",
    "str_slice",
    "sum",
    "take",
    "vec_get",
    "vec_len",
    "vec_new",
    "vec_pop",
    "vec_push",
    "vec_set",
    "write_file",
];

/// A name that displays as `name` but equals no source variable.
pub(crate) fn marked(name: &str, id: usize) -> String {
    format!("{name}{MARK}{id}")
}

/// A name for the value of `text`, which the value restriction introduced (ADR-041).
pub(crate) fn snapshot(text: &str, id: usize) -> String {
    format!("{text}{MARK}{SNAPSHOT}{id}")
}

/// A name for the value `name` had before an assignment. No [`snapshot`] has the inner mark.
pub(crate) fn old_version(name: &str, id: u64) -> String {
    format!("{name}{MARK}{MARK}{SNAPSHOT}{id}")
}

/// Whether the checker introduced `name`, so that reports should leave it out.
pub(crate) fn is_snapshot(name: &str) -> bool {
    name.contains(SNAPSHOT)
}

/// Removes every identity from `text`, leaving the names the programmer wrote.
pub(crate) fn display(text: &str) -> String {
    let mut parts = text.split(MARK);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        out.push_str(part.trim_start_matches(|c: char| c == SNAPSHOT || c.is_ascii_digit()));
    }
    out
}

/// Displays a solver model (`x=1, y=2`), ordered by what the user sees.
pub(crate) fn display_model(model: &CounterexampleModel) -> String {
    let shown = display(&model.to_string());
    let mut entries: Vec<&str> = shown.split(", ").collect();
    entries.sort_unstable();
    entries.join(", ")
}

/// Returns `func` in the form the checker reasons about: every local binder is distinct, and types
/// and operands mention only immutable values. Parameters keep their names.
pub(crate) fn elaborate(func: &FnDecl, is_global_fn: impl Fn(&str) -> bool) -> FnDecl {
    let mut renamer = Renamer::new(&is_global_fn, false);
    let mut func = renamer.function(func);
    if !renamer.mutated.is_empty() {
        let mut values = Values {
            mutated: renamer.mutated,
            mutated_by_calls: renamer.mutated_by_calls,
            next_id: renamer.next_id,
        };
        values.block(&mut func.body);
    }
    func
}

struct Renamer<'a> {
    is_global_fn: &'a dyn Fn(&str) -> bool,
    /// Rename every local binder, not only repeated names.
    rename_all: bool,
    /// Names already taken, including names that are free in the function.
    used: BTreeSet<String>,
    next_id: usize,
    /// Binders in scope, innermost last: source name and unique name.
    scope: Vec<(String, String)>,
    /// Variables assigned anywhere, and those assigned in a handler clause or closure.
    mutated: BTreeSet<String>,
    mutated_by_calls: BTreeSet<String>,
    /// How many handler clauses and closures enclose the current position.
    deferred_depth: usize,
}

impl<'a> Renamer<'a> {
    fn new(is_global_fn: &'a dyn Fn(&str) -> bool, rename_all: bool) -> Self {
        Self {
            is_global_fn,
            rename_all,
            used: BTreeSet::new(),
            next_id: 1,
            scope: Vec::new(),
            mutated: BTreeSet::new(),
            mutated_by_calls: BTreeSet::new(),
            deferred_depth: 0,
        }
    }

    fn function(&mut self, func: &FnDecl) -> FnDecl {
        let mut func = func.clone();
        for p in &func.params {
            self.used.insert(p.name.clone());
            self.scope.push((p.name.clone(), p.name.clone()));
        }
        for p in &mut func.params {
            self.ty(&mut p.ty);
        }
        self.ty(&mut func.ret_ty);
        let assigned = collect_assigned_vars_block(&func.body);
        let copies = self.copy_params(&func.params, Some(&func.ret_ty), &assigned);
        self.block(&mut func.body);
        func.body.stmts.splice(0..0, copies);
        func
    }

    /// A signature refers to the values its parameters had on entry. If the body assigns one that
    /// a type mentions, the body gets a copy to assign.
    fn copy_params(
        &mut self,
        params: &[Param],
        ret_ty: Option<&TypeExpr>,
        assigned: &BTreeSet<String>,
    ) -> Vec<Stmt> {
        let mut mentioned = BTreeSet::new();
        for ty in params.iter().map(|p| &p.ty).chain(ret_ty) {
            collect_type_free_vars(ty, &mut mentioned);
        }
        let mut copies = Vec::new();
        for p in params.iter().filter(|p| mentioned.contains(&p.name)) {
            let source = match self.scope.iter().rev().find(|(_, unique)| *unique == p.name) {
                Some((source, _)) if assigned.contains(source) && !self.rename_all => source.clone(),
                _ => continue,
            };
            let name = snapshot(&source, self.next_id);
            self.next_id += 1;
            self.scope.push((source, name.clone()));
            copies.push(Stmt::Let {
                name,
                mutable: true,
                grade: p.grade,
                mode: p.mode,
                is_secret: p.is_secret,
                is_comptime: false,
                ty: Some(p.ty.clone()),
                value: Expr::Var(p.name.clone(), p.span),
                span: p.span,
            });
        }
        copies
    }

    /// Runs `f` on code that executes when something else calls it.
    fn deferred(&mut self, f: impl FnOnce(&mut Self)) {
        self.deferred_depth += 1;
        self.scoped(f);
        self.deferred_depth -= 1;
    }

    fn bind(&mut self, name: &mut String) {
        if name == "_" {
            return;
        }
        let source = name.clone();
        if !self.used.insert(source.clone()) || self.rename_all {
            *name = marked(&source, self.next_id);
            self.next_id += 1;
        }
        self.scope.push((source, name.clone()));
    }

    fn resolve(&mut self, name: &mut String) {
        match self.scope.iter().rev().find(|(source, _)| source == name) {
            Some((_, unique)) => name.clone_from(unique),
            // Free here, so a later binder with this name must not capture it.
            None => {
                self.used.insert(name.clone());
            }
        }
    }

    /// Runs `f`, then forgets the binders it added.
    fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        let depth = self.scope.len();
        f(self);
        self.scope.truncate(depth);
    }

    fn params(&mut self, params: &mut [Param]) {
        for p in params {
            self.ty(&mut p.ty);
            self.bind(&mut p.name);
        }
    }

    fn block(&mut self, block: &mut Block) {
        self.scoped(|r| {
            for stmt in &mut block.stmts {
                r.stmt(stmt);
            }
            if let Some(tail) = &mut block.tail_expr {
                r.expr(tail);
            }
        });
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        match stmt {
            Stmt::Let {
                name, ty, value, ..
            } => {
                if let Some(ty) = ty {
                    self.ty(ty);
                }
                self.expr(value);
                self.bind(name);
            }
            Stmt::LetTuple {
                bindings,
                ty,
                value,
                ..
            } => {
                if let Some(ty) = ty {
                    self.ty(ty);
                }
                self.expr(value);
                for b in bindings {
                    self.bind(&mut b.name);
                }
            }
            Stmt::Assign { name, value, .. } => {
                self.resolve(name);
                self.mutated.insert(name.clone());
                if self.deferred_depth > 0 {
                    self.mutated_by_calls.insert(name.clone());
                }
                self.expr(value);
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                self.resolve(target);
                self.expr(index);
                self.expr(value);
            }
            Stmt::FieldAssign { target, value, .. } => {
                self.resolve(target);
                self.expr(value);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::Return { value, .. } => self.expr(value),
            Stmt::Defer {
                binding,
                cleanup,
                body,
                ..
            } => {
                self.resolve(binding);
                self.expr(cleanup);
                self.block(body);
            }
            Stmt::For {
                var,
                start,
                end,
                body,
                ..
            } => {
                self.expr(start);
                self.expr(end);
                self.scoped(|r| {
                    r.bind(var);
                    r.block(body);
                });
            }
            Stmt::While { cond, body, .. } => {
                self.expr(cond);
                self.block(body);
            }
            Stmt::Loop { body, .. } => self.block(body),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                self.expr(cond);
                self.block(then_block);
                if let Some(else_block) = else_block {
                    self.block(else_block);
                }
            }
            Stmt::ProofBlock { stmts, .. } => {
                for s in stmts {
                    match s {
                        ProofStmt::Decreases(e, _) | ProofStmt::Assert(e, _) => self.expr(e),
                        ProofStmt::DefEq { lhs, rhs, .. } => {
                            self.expr(lhs);
                            self.expr(rhs);
                        }
                    }
                }
            }
            Stmt::ObsBlock { exprs, .. } => self.exprs(exprs),
            Stmt::Expr { expr, .. } => self.expr(expr),
        }
    }

    fn exprs(&mut self, exprs: &mut [Expr]) {
        for e in exprs {
            self.expr(e);
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Unit(_) | Expr::Int(..) | Expr::Float(..) | Expr::Bool(..) | Expr::Str(..) => {}
            Expr::Var(name, _) => self.resolve(name),
            Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::Unary { operand, .. } => self.expr(operand),
            Expr::Call { callee, args, .. } => {
                if !BUILTIN_FNS.contains(&callee.as_str()) && !(self.is_global_fn)(callee) {
                    self.resolve(callee);
                }
                self.exprs(args);
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                self.exprs(args);
            }
            Expr::Field { base, .. } => self.expr(base),
            Expr::Index { base, index, .. } => {
                self.expr(base);
                self.expr(index);
            }
            Expr::Tuple(items, _) | Expr::ArrayLit(items, _) => self.exprs(items),
            Expr::StructLit { fields, base, .. } => {
                if let Some(base) = base {
                    self.expr(base);
                }
                for (_, value) in fields {
                    self.expr(value);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.scoped(|r| {
                        r.pattern(&mut arm.pattern);
                        if let Some(guard) = &mut arm.guard {
                            r.expr(guard);
                        }
                        r.expr(&mut arm.body);
                    });
                }
            }
            Expr::Region { body, .. } | Expr::Block(body) => self.block(body),
            Expr::Provide {
                cap_name,
                clauses,
                body,
                ..
            } => {
                // The capability is in scope in the body, not in its own handler clauses.
                for clause in clauses {
                    self.deferred(|r| {
                        r.params(&mut clause.params);
                        if let Some(ret_ty) = &mut clause.ret_ty {
                            r.ty(ret_ty);
                        }
                        let assigned = collect_assigned_vars_block(&clause.body);
                        let copies =
                            r.copy_params(&clause.params, clause.ret_ty.as_ref(), &assigned);
                        r.block(&mut clause.body);
                        clause.body.stmts.splice(0..0, copies);
                    });
                }
                self.scoped(|r| {
                    r.bind(cap_name);
                    r.block(body);
                });
            }
            Expr::Perform { cap, args, .. } => {
                self.resolve(cap);
                self.exprs(args);
            }
            Expr::Closure { params, body, .. } => self.deferred(|r| {
                r.params(params);
                let mut assigned = BTreeSet::new();
                collect_assigned_vars_expr(body, &mut assigned);
                let copies = r.copy_params(params, None, &assigned);
                r.expr(body);
                prepend(copies, body);
            }),
            Expr::Thunk { body, .. } | Expr::Lazy { body, .. } => self.deferred(|r| r.expr(body)),
            Expr::ObsProbe { args, .. } | Expr::ObsDiagram { args, .. } => self.exprs(args),
            Expr::Forall { var, body, .. } | Expr::Exists { var, body, .. } => self.scoped(|r| {
                r.bind(var);
                r.expr(body);
            }),
        }
    }

    fn pattern(&mut self, pattern: &mut Pattern) {
        match pattern {
            Pattern::Wildcard(_) | Pattern::Unit(_) | Pattern::Int(..) | Pattern::Bool(..) => {}
            Pattern::Var(name, _) => self.bind(name),
            Pattern::Tuple(items, _) | Pattern::Enum { fields: items, .. } => {
                for p in items {
                    self.pattern(p);
                }
            }
            Pattern::Struct { fields, .. } => {
                for (_, p) in fields {
                    self.pattern(p);
                }
            }
        }
    }

    fn ty(&mut self, ty: &mut TypeExpr) {
        match &mut ty.kind {
            TypeKind::Named {
                type_args,
                value_indices,
                ..
            } => {
                for t in type_args {
                    self.ty(t);
                }
                self.exprs(value_indices);
            }
            TypeKind::Refined { var, base, pred } => {
                self.ty(base);
                // The binder is substituted away wherever the type is used, so it keeps its name.
                self.scoped(|r| {
                    r.scope.push((var.clone(), var.clone()));
                    r.expr(pred);
                });
            }
            TypeKind::Tuple(items) => {
                for t in items {
                    self.ty(t);
                }
            }
            TypeKind::Fn { params, ret, .. } => {
                for t in params {
                    self.ty(t);
                }
                self.ty(ret);
            }
            TypeKind::Lazy(inner) => self.ty(inner),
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
            | TypeKind::View
            | TypeKind::Cap(_)
            | TypeKind::Infer => {}
        }
    }
}

fn collect_type_free_vars(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match &ty.kind {
        TypeKind::Named { type_args, value_indices, .. } => {
            for t in type_args {
                collect_type_free_vars(t, out);
            }
            for e in value_indices {
                collect_free_vars(e, &mut BTreeSet::new(), out);
            }
        }
        TypeKind::Refined { var, base, pred } => {
            collect_type_free_vars(base, out);
            collect_free_vars(pred, &mut BTreeSet::from([var.clone()]), out);
        }
        TypeKind::Tuple(items) => {
            for t in items {
                collect_type_free_vars(t, out);
            }
        }
        TypeKind::Fn { params, ret, .. } => {
            for t in params {
                collect_type_free_vars(t, out);
            }
            collect_type_free_vars(ret, out);
        }
        TypeKind::Lazy(inner) => collect_type_free_vars(inner, out),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::ast::{Item, Program};
    use crate::lang::checker::{CheckReport, check_program};
    use crate::lang::parser::parse_program;
    use std::path::Path;

    /// Everything the checker reports, as the user sees it.
    fn verdict(program: &Program) -> String {
        let CheckReport {
            diagnostics,
            functions,
            smt_discharged,
            proven_no_overflow,
            ..
        } = check_program(program);
        format!("{diagnostics:#?}\n{functions:#?}\n{smt_discharged}\n{proven_no_overflow:#?}")
    }

    fn rename_every_local(program: &Program) -> Program {
        let mut program = program.clone();
        let fns: BTreeSet<String> = program
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Fn(f) => Some(f.name.clone()),
                Item::ExternFn(f) => Some(f.name.clone()),
                _ => None,
            })
            .collect();
        for item in &mut program.items {
            if let Item::Fn(f) = item {
                *f = Renamer::new(&|name| fns.contains(name), true).function(f);
            }
        }
        program
    }

    /// Alpha-equivalence over the whole corpus: what a local is called never matters.
    #[test]
    fn renaming_locals_never_changes_the_verdict() {
        let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let mut checked = 0;
        let mut failures = Vec::new();
        for dir in [examples.clone(), examples.join("adversarial")] {
            for entry in std::fs::read_dir(dir).expect("examples") {
                let path = entry.expect("entry").path();
                if path.extension().is_none_or(|ext| ext != "qme") {
                    continue;
                }
                let source = std::fs::read_to_string(&path).expect("read");
                let program = parse_program(&source).expect("parse");
                let renamed = rename_every_local(&program);
                let (before, after) = (verdict(&program), verdict(&renamed));
                let changed = before.lines().zip(after.lines()).find(|(a, b)| a != b);
                if before != after {
                    failures.push(format!("{}: {changed:?}", path.display()));
                }
                checked += 1;
            }
        }
        assert!(failures.is_empty(), "{failures:#?}");
        assert!(checked >= 88, "only {checked} programs found");
    }

    #[test]
    fn display_restores_source_names() {
        let (a, b) = (marked("n", 7), marked("x1", 23));
        assert_eq!(display(&format!("`{a} + 1 < {b}`, n2")), "`n + 1 < x1`, n2");
    }

    #[test]
    fn marked_names_cannot_be_written() {
        let source = format!(
            "fn f() -> Int {{ let {}: Int = 1; return 0; }}",
            marked("n", 1)
        );
        assert!(parse_program(&source).is_err());
    }
}
