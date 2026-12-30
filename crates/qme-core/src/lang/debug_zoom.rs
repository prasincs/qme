//! Tier-1 Inferred `Obs_0` Debug Zoom Engine (`ADR-012`).
//!
//! Synthesizes a 3-level observational comprehension projection (Full Impl -> Ownership & Effect
//! Skeleton -> Caller Summary) for ANY checked `.qme` function with zero manual `zoom` blocks.
//! Strictly lives in `Obs_0` (`AUTO / UNPROVEN — NOT A KERNEL PROOF`).

use crate::lang::ast::{Block, Expr, FnDecl, Stmt};
use crate::modes::{Linearity, Locality, Uniqueness};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

/// Honest inferred status badge for `Obs_0` Debug Zoom projections (`ADR-012`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AutoBadge {
    /// Straight-line code or every loop carries a `decreases` termination measure (heuristic, unproven).
    AutoTs,
    /// Contains an unbounded `loop`/`while`, sits on a recursive call cycle, or calls a
    /// function that does.
    AutoTiUnproven,
}

impl fmt::Display for AutoBadge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AutoTs => write!(f, "AUTO [TS — debug projection, unproven]"),
            Self::AutoTiUnproven => write!(f, "AUTO [TI — WARNING: unbounded loop or recursion (here or in a callee), unproven]"),
        }
    }
}

/// Automatically inferred 3-level `Obs_0` Debug Zoom summary for a `.qme` function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InferredDebugZoom {
    pub fn_name: String,
    pub auto_badge: AutoBadge,
    pub statement_count: usize,
    pub loop_count: usize,
    pub unbounded_loop_count: usize,
    pub unique_resources: Vec<String>,
    pub once_handles: Vec<String>,
    pub local_regions: Vec<String>,
    pub effect_ops: Vec<String>,
    pub defer_discharges: Vec<String>,
    pub private_provides: Vec<String>,
    pub obs_probe_count: usize,
    pub surviving_public_effects: Vec<String>,
    pub collapsed_internal_summary: Vec<String>,
    pub caller_obligations: Vec<String>,
    /// Names called from the body (call-graph edges for recursion detection).
    #[serde(default)]
    pub calls: Vec<String>,
    /// Whether the function body carries a top-level `proof { decreases ...; }` measure.
    /// Syntactic presence only: it is not verified and does not lift a recursive `TI` badge.
    #[serde(default)]
    pub has_decreases: bool,
}

/// Propagates [`AutoBadge::AutoTiUnproven`] across the call graph to a fixed point.
///
/// 1. Every function on a call cycle (self or mutual) is `TI`: `fn spin(n) { spin(n) }` has no
///    loop but does not terminate. A `proof { decreases ...; }` does NOT lift this, because
///    recursive descent is not yet checked (`has_decreases` is syntactic presence only).
/// 2. Every function that calls a `TI` function is `TI`: it cannot be promised to terminate
///    if its callee cannot.
pub fn propagate_auto_ti(zooms: &mut [InferredDebugZoom]) {
    use std::collections::BTreeMap;
    let graph: BTreeMap<String, Vec<String>> =
        zooms.iter().map(|z| (z.fn_name.clone(), z.calls.clone())).collect();
    let callees = |f: &str| graph.get(f).into_iter().flatten().map(String::as_str);
    let on_cycle = |start: &str| {
        let mut seen = BTreeSet::new();
        let mut stack: Vec<&str> = callees(start).collect();
        while let Some(f) = stack.pop() {
            if f == start {
                return true;
            }
            if seen.insert(f) {
                stack.extend(callees(f));
            }
        }
        false
    };
    let mut ti: BTreeSet<String> = zooms
        .iter()
        .filter(|z| z.auto_badge == AutoBadge::AutoTiUnproven || on_cycle(&z.fn_name))
        .map(|z| z.fn_name.clone())
        .collect();
    loop {
        let grown: Vec<String> = graph
            .keys()
            .filter(|f| !ti.contains(*f) && callees(f).any(|c| ti.contains(c)))
            .cloned()
            .collect();
        if grown.is_empty() {
            break;
        }
        ti.extend(grown);
    }
    for z in zooms.iter_mut().filter(|z| ti.contains(&z.fn_name)) {
        z.auto_badge = AutoBadge::AutoTiUnproven;
    }
}

/// Infers a 3-level `Obs_0` Debug Zoom projection directly from a `.qme` [`FnDecl`].
pub fn infer_debug_zoom(f: &FnDecl) -> InferredDebugZoom {
    let mut collector = DebugZoomCollector::default();

    for p in &f.params {
        if p.mode.uniqueness == Uniqueness::Unique {
            collector
                .unique_set
                .insert(format!("param `{}` ({}, {})", p.name, p.grade, p.mode));
        }
        if p.mode.linearity == Linearity::Once {
            collector.once_set.insert(p.name.clone());
        }
        if p.mode.locality == Locality::Local {
            collector
                .local_regions
                .insert(format!("local param `{}`", p.name));
        }
    }

    collector.walk_block(&f.body);

    let has_decreases = has_proof_decreases(&f.body);
    // Recursive descent is not SMT-checked yet, so a `decreases` clause cannot earn `TS` here.
    let self_recursive = collector.calls.contains(&f.name);
    let auto_badge = if collector.unbounded_loops > 0 || self_recursive {
        AutoBadge::AutoTiUnproven
    } else {
        AutoBadge::AutoTs
    };

    let mut collapsed = Vec::new();
    for u in &collector.internal_unique {
        collapsed.push(format!("internal `unique` `{u}` -> collapses to pure value"));
    }
    for prov in &collector.private_provides {
        collapsed.push(format!("private `provide {prov}` -> hidden from callers"));
    }
    if collector.obs_probes > 0 {
        collapsed.push(format!(
            "{} `Obs_0` probe/diagram node(s) -> erased to `()` before MIR",
            collector.obs_probes
        ));
    }

    let mut caller_obligations = Vec::new();
    for h in &collector.once_set {
        let prefix = format!("{h} =>");
        if collector
            .defer_discharges
            .iter()
            .any(|d| d.starts_with(&prefix))
        {
            caller_obligations.push(format!("`once` handle `{h}` (protected by lexical `defer`)"));
        } else {
            caller_obligations.push(format!("`once` handle `{h}` (must be consumed linearly)"));
        }
    }
    if f.ret_ty.mode.linearity == Linearity::Once {
        caller_obligations
            .push("returns `once` handle -> caller must linearly discharge".to_string());
    }

    InferredDebugZoom {
        fn_name: f.name.clone(),
        auto_badge,
        statement_count: collector.stmts,
        loop_count: collector.loops,
        unbounded_loop_count: collector.unbounded_loops,
        unique_resources: collector.unique_set.into_iter().collect(),
        once_handles: collector.once_set.into_iter().collect(),
        local_regions: collector.local_regions.into_iter().collect(),
        effect_ops: collector.effect_ops.into_iter().collect(),
        defer_discharges: collector.defer_discharges.into_iter().collect(),
        private_provides: collector.private_provides.into_iter().collect(),
        obs_probe_count: collector.obs_probes,
        surviving_public_effects: f.effects.clone(),
        collapsed_internal_summary: collapsed,
        caller_obligations,
        calls: collector.calls.into_iter().collect(),
        has_decreases,
    }
}

#[derive(Default)]
struct DebugZoomCollector {
    stmts: usize,
    loops: usize,
    unbounded_loops: usize,
    calls: BTreeSet<String>,
    obs_probes: usize,
    unique_set: BTreeSet<String>,
    internal_unique: BTreeSet<String>,
    once_set: BTreeSet<String>,
    local_regions: BTreeSet<String>,
    effect_ops: BTreeSet<String>,
    defer_discharges: BTreeSet<String>,
    private_provides: BTreeSet<String>,
}

impl DebugZoomCollector {
    fn walk_block(&mut self, block: &Block) {
        for stmt in &block.stmts {
            self.stmts += 1;
            match stmt {
                Stmt::Let {
                    name,
                    grade,
                    mode,
                    value,
                    ..
                } => {
                    if mode.uniqueness == Uniqueness::Unique {
                        self.unique_set
                            .insert(format!("local `{name}` ({grade}, {mode})"));
                        if mode.linearity == Linearity::Many {
                            self.internal_unique.insert(name.clone());
                        }
                    }
                    if mode.linearity == Linearity::Once {
                        self.once_set.insert(name.clone());
                    }
                    self.walk_expr(value);
                }
                Stmt::LetTuple {
                    bindings,
                    grade,
                    mode,
                    value,
                    ..
                } => {
                    for b in bindings {
                        if b.name == "_" {
                            continue;
                        }
                        if mode.uniqueness == Uniqueness::Unique {
                            self.unique_set
                                .insert(format!("local `{}` ({grade}, {mode})", b.name));
                            if mode.linearity == Linearity::Many {
                                self.internal_unique.insert(b.name.clone());
                            }
                        }
                        if mode.linearity == Linearity::Once {
                            self.once_set.insert(b.name.clone());
                        }
                    }
                    self.walk_expr(value);
                }
                Stmt::Assign { value, .. } | Stmt::Return { value, .. } => {
                    self.walk_expr(value);
                }
                Stmt::IndexAssign { index, value, .. } => {
                    self.walk_expr(index);
                    self.walk_expr(value);
                }
                Stmt::FieldAssign { value, .. } => {
                    self.walk_expr(value);
                }
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
                Stmt::Defer {
                    binding,
                    cleanup,
                    body,
                    ..
                } => {
                    self.defer_discharges
                        .insert(format!("{binding} => {cleanup}"));
                    self.walk_expr(cleanup);
                    self.walk_block(body);
                }
                Stmt::For {
                    start, end, body, ..
                } => {
                    self.loops += 1;
                    // Bounded range `for x in a..b` / `a..=b` terminates by construction
                    self.walk_expr(start);
                    self.walk_expr(end);
                    self.walk_block(body);
                }
                Stmt::While { cond, body, .. } => {
                    self.loops += 1;
                    if !has_proof_decreases(body) && !is_auto_monotone_while(cond, body) {
                        self.unbounded_loops += 1;
                    }
                    self.walk_expr(cond);
                    self.walk_block(body);
                }
                Stmt::Loop { body, .. } => {
                    self.loops += 1;
                    if !has_proof_decreases(body) {
                        self.unbounded_loops += 1;
                    }
                    self.walk_block(body);
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_block,
                    ..
                } => {
                    self.walk_expr(cond);
                    self.walk_block(then_block);
                    if let Some(eb) = else_block {
                        self.walk_block(eb);
                    }
                }
                Stmt::ProofBlock { .. } => {}
                Stmt::ObsBlock { exprs, .. } => {
                    self.obs_probes += exprs.len().max(1);
                }
                Stmt::Expr { expr, .. } => {
                    self.walk_expr(expr);
                }
            }
        }
        if let Some(tail) = &block.tail_expr {
            self.walk_expr(tail);
        }
    }

    fn walk_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::Float(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::Var(_, _) => {}
            Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
                self.walk_expr(lhs);
                self.walk_expr(rhs);
            }
            Expr::Unary { operand, .. } => {
                self.walk_expr(operand);
            }
            Expr::Call { callee, args, .. } => {
                self.calls.insert(callee.clone());
                for a in args {
                    self.walk_expr(a);
                }
            }
            Expr::Tuple(args, _) | Expr::ArrayLit(args, _) => {
                for a in args {
                    self.walk_expr(a);
                }
            }
            Expr::StructLit { fields, base, .. } => {
                if let Some(b) = base {
                    self.walk_expr(b);
                }
                for (_, v) in fields {
                    self.walk_expr(v);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.walk_expr(scrutinee);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.walk_expr(g);
                    }
                    self.walk_expr(&arm.body);
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.walk_expr(receiver);
                for a in args {
                    self.walk_expr(a);
                }
            }
            Expr::Field { base, .. } => {
                self.walk_expr(base);
            }
            Expr::Index { base, index, .. } => {
                self.walk_expr(base);
                self.walk_expr(index);
            }
            Expr::Region { name, body, .. } => {
                self.local_regions.insert(format!("region `{name}`"));
                self.walk_block(body);
            }
            Expr::Provide {
                cap_name,
                effect_name,
                clauses,
                body,
                ..
            } => {
                self.private_provides
                    .insert(format!("{cap_name}: Cap<{effect_name}>"));
                for clause in clauses {
                    self.walk_block(&clause.body);
                }
                self.walk_block(body);
            }
            Expr::Perform { cap, op, args, .. } => {
                self.effect_ops.insert(format!("perform {cap}.{op}(...)"));
                for a in args {
                    self.walk_expr(a);
                }
            }
            Expr::Closure { body, .. }
            | Expr::Thunk { body, .. }
            | Expr::Lazy { body, .. }
            | Expr::Forall { body, .. }
            | Expr::Exists { body, .. } => {
                self.walk_expr(body);
            }
            Expr::ObsProbe { .. } | Expr::ObsDiagram { .. } => {
                self.obs_probes += 1;
            }
            Expr::Block(b) => {
                self.walk_block(b);
            }
        }
    }
}

/// Returns `true` iff the loop body contains a `proof { decreases ...; }` statement.
fn has_proof_decreases(block: &Block) -> bool {
    block.stmts.iter().any(|s| {
        matches!(s, Stmt::ProofBlock { stmts, .. } if stmts.iter().any(|p| matches!(p, crate::lang::ast::ProofStmt::Decreases(_, _))))
    })
}

/// Auto-infers monotone termination for simple counting `while` loops (zero boilerplate!):
/// - `while v < bound` / `while v <= bound` / `while v * v < bound` / `while v * v <= bound`
///   with top-level `v = v + step` (positive literal or non-zero variable step)
/// - `while v > bound` / `while v >= bound` with top-level `v = v - step`
fn is_auto_monotone_while(cond: &Expr, body: &Block) -> bool {
    use crate::lang::ast::BinOp;
    let Expr::Binary { op, lhs, .. } = cond else {
        return false;
    };
    let (var_name, growing) = match op {
        BinOp::Lt | BinOp::Le => match lhs.as_ref() {
            Expr::Var(v, _) => (v.as_str(), true),
            Expr::Binary {
                op: BinOp::Mul,
                lhs: l2,
                rhs: r2,
                ..
            } => match (l2.as_ref(), r2.as_ref()) {
                (Expr::Var(v1, _), Expr::Var(v2, _)) if v1 == v2 => (v1.as_str(), true),
                _ => return false,
            },
            _ => return false,
        },
        BinOp::Gt | BinOp::Ge => match lhs.as_ref() {
            Expr::Var(v, _) => (v.as_str(), false),
            _ => return false,
        },
        _ => return false,
    };

    body.stmts.iter().any(|s| {
        let Stmt::Assign { name, value, .. } = s else {
            return false;
        };
        if name != var_name {
            return false;
        }
        let Expr::Binary {
            op: step_op,
            lhs: step_lhs,
            rhs: step_rhs,
            ..
        } = value
        else {
            return false;
        };
        let matches_dir = if growing {
            *step_op == BinOp::Add
        } else {
            *step_op == BinOp::Sub
        };
        let matches_var = matches!(step_lhs.as_ref(), Expr::Var(v, _) if v == var_name);
        let positive_step = match step_rhs.as_ref() {
            Expr::Int(k, _) => *k > 0,
            Expr::Var(_, _) => true,
            _ => false,
        };
        matches_dir && matches_var && positive_step
    })
}
