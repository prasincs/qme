//! CBPV Fire Triangle Safety, `Exec <= Prop_0 < Obs_0` Isolation, & Grade-0 Erasure.
//!
//! Implements `specs/core_qme_calculus.md` §§1.1, 5, and 6:
//! - Dependent types and proofs index strictly over pure terminating CBPV values (`Val`),
//!   never over effectful computations (`Comp`) or observational views (`Obs_0`).
//! - Universe ordering `Exec <= Prop_0 < Obs_0` guarantees `Obs_0` never leaks into
//!   runtime control flow (`Exec`) or kernel proofs (`Prop_0`).
//! - `erase_grade0` replaces all `Obs_0` and `Prop_0` constructs with `()` prior to MIR lowering,
//!   preserving operational equivalence.

use crate::qtt::Grade;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;
use thiserror::Error;

/// Core-QME universe hierarchy (`Exec <= Prop_0 < Obs_0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Universe {
    /// Runtime executable universe.
    Exec,
    /// Grade-0 compile-time types, refinements, and kernel proofs.
    Prop0,
    /// Grade-0 observational visualizations (`View : Obs_0`).
    Obs0,
}

impl Universe {
    const fn rank(self) -> u8 {
        match self {
            Self::Exec => 0,
            Self::Prop0 => 1,
            Self::Obs0 => 2,
        }
    }
}

impl fmt::Display for Universe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exec => write!(f, "Exec"),
            Self::Prop0 => write!(f, "Prop_0"),
            Self::Obs0 => write!(f, "Obs_0"),
        }
    }
}

/// CBPV syntactic category of a term.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TermKind {
    /// Pure terminating CBPV value (`Val`).
    PureValue,
    /// Potentially effectful / diverging CBPV computation (`Comp`).
    EffectfulComp,
    /// Grade-0 observational view (`Obs_0`).
    ObsView,
}

/// Violations of CBPV Fire Triangle safety or Grade-0 universe isolation.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum FireTriangleError {
    #[error("Fire Triangle violation (T-DependentIndex-Pure): effectful computation `{expr}` cannot index a dependent type or proof")]
    EffectfulDependentIndex { expr: String },
    #[error("Fire Triangle violation (T-DefEq-Pure): effectful thunk/closure `{expr}` (non-empty effect row) cannot enter dependent indices or definitional equality")]
    EffectfulThunkInProp0 { expr: String },
    #[error("Obs_0 isolation violation: observational term `{expr}` cannot appear in a dependent type index or kernel proof")]
    ObsInDependentIndex { expr: String },
    #[error("Obs_0 isolation violation (T-DefEq-Pure): term `{expr}` contains nested `Obs_0` subterms and cannot enter `Prop_0` or definitional equality")]
    ObsSubtermInProp0 { expr: String },
    #[error("Universe isolation violation (`Exec <= Prop_0 < Obs_0`): forbidden flow {from} -> {to} ({detail})")]
    ForbiddenUniverseFlow {
        from: Universe,
        to: Universe,
        detail: String,
    },
}

/// Verifies `T-DependentIndex-Pure`: dependent type indices must be pure CBPV values in `Exec` or `Prop_0`.
pub fn check_dependent_index(
    expr: &str,
    term_kind: TermKind,
    universe: Universe,
) -> Result<(), FireTriangleError> {
    check_prop0_value(expr, term_kind, universe, false, false)
}

/// Verifies `T-DependentIndex-Pure` and `T-DefEq-Pure` (`ADR-013` Gap 2):
/// rejects effectful computations, effectful `thunk(M)`/`fn(x) => M` bodies (`has_nonempty_effects`),
/// and any term in `Obs_0` or containing nested `Obs_0` subterms (`contains_obs0_subterm`).
pub fn check_prop0_value(
    expr: &str,
    term_kind: TermKind,
    universe: Universe,
    has_nonempty_effects: bool,
    contains_obs0_subterm: bool,
) -> Result<(), FireTriangleError> {
    if matches!(term_kind, TermKind::ObsView) || matches!(universe, Universe::Obs0) {
        return Err(FireTriangleError::ObsInDependentIndex {
            expr: expr.to_string(),
        });
    }
    if contains_obs0_subterm {
        return Err(FireTriangleError::ObsSubtermInProp0 {
            expr: expr.to_string(),
        });
    }
    if matches!(term_kind, TermKind::EffectfulComp) {
        return Err(FireTriangleError::EffectfulDependentIndex {
            expr: expr.to_string(),
        });
    }
    if has_nonempty_effects {
        return Err(FireTriangleError::EffectfulThunkInProp0 {
            expr: expr.to_string(),
        });
    }
    Ok(())
}

/// Enforces unidirectional universe information flow `Exec <= Prop_0 < Obs_0`.
///
/// - `Exec` values may flow into `Exec`, `Prop_0`, or `Obs_0`.
/// - `Prop_0` proofs may flow into `Prop_0` or `Obs_0`, never into `Exec`.
/// - `Obs_0` views may flow ONLY into `Obs_0`, never into `Prop_0` or `Exec`.
pub fn check_universe_flow(
    source: Universe,
    target: Universe,
    detail: &str,
) -> Result<(), FireTriangleError> {
    if source.rank() <= target.rank() {
        Ok(())
    } else {
        Err(FireTriangleError::ForbiddenUniverseFlow {
            from: source,
            to: target,
            detail: detail.to_string(),
        })
    }
}

/// Minimal executable Core-QME expression AST demonstrating Grade-0 erasure commutation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CoreExpr {
    Unit,
    Int(i64),
    Bool(bool),
    Var(String),
    Add(Box<CoreExpr>, Box<CoreExpr>),
    Let {
        name: String,
        grade: Grade,
        universe: Universe,
        rhs: Box<CoreExpr>,
        body: Box<CoreExpr>,
    },
    Seq(Box<CoreExpr>, Box<CoreExpr>),
    /// Grade-0 `Obs_0` visualization / `#probe` node.
    ObsView {
        label: String,
        inspected: Box<CoreExpr>,
    },
    /// Grade-0 `Prop_0` proof witness node.
    PropWitness {
        prop: String,
    },
}

/// Runtime value produced by evaluating a pure `CoreExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RuntimeVal {
    Unit,
    Int(i64),
    Bool(bool),
}

/// Grade-0 erasure pass (`⌊ · ⌋_erase`) replacing all `Obs_0`, `Prop_0`, and `Grade::Zero`
/// bindings with `CoreExpr::Unit` (`()`) prior to MIR lowering.
pub fn erase_grade0(expr: &CoreExpr) -> CoreExpr {
    match expr {
        CoreExpr::Unit => CoreExpr::Unit,
        CoreExpr::Int(n) => CoreExpr::Int(*n),
        CoreExpr::Bool(b) => CoreExpr::Bool(*b),
        CoreExpr::Var(v) => CoreExpr::Var(v.clone()),
        CoreExpr::Add(a, b) => CoreExpr::Add(Box::new(erase_grade0(a)), Box::new(erase_grade0(b))),
        CoreExpr::ObsView { .. } | CoreExpr::PropWitness { .. } => CoreExpr::Unit,
        CoreExpr::Let {
            name,
            grade,
            universe,
            rhs,
            body,
        } => {
            if grade.is_erased() || *universe != Universe::Exec {
                CoreExpr::Seq(Box::new(CoreExpr::Unit), Box::new(erase_grade0(body)))
            } else {
                CoreExpr::Let {
                    name: name.clone(),
                    grade: *grade,
                    universe: *universe,
                    rhs: Box::new(erase_grade0(rhs)),
                    body: Box::new(erase_grade0(body)),
                }
            }
        }
        CoreExpr::Seq(first, second) => {
            let e1 = erase_grade0(first);
            let e2 = erase_grade0(second);
            if matches!(e1, CoreExpr::Unit) {
                e2
            } else {
                CoreExpr::Seq(Box::new(e1), Box::new(e2))
            }
        }
    }
}

/// Returns `true` iff any `ObsView`, `PropWitness`, or erased `Let` remains in `expr`.
pub fn contains_grade0_nodes(expr: &CoreExpr) -> bool {
    match expr {
        CoreExpr::Unit | CoreExpr::Int(_) | CoreExpr::Bool(_) | CoreExpr::Var(_) => false,
        CoreExpr::ObsView { .. } | CoreExpr::PropWitness { .. } => true,
        CoreExpr::Add(a, b) | CoreExpr::Seq(a, b) => {
            contains_grade0_nodes(a) || contains_grade0_nodes(b)
        }
        CoreExpr::Let {
            grade,
            universe,
            rhs,
            body,
            ..
        } => {
            grade.is_erased()
                || *universe != Universe::Exec
                || contains_grade0_nodes(rhs)
                || contains_grade0_nodes(body)
        }
    }
}

/// Evaluates a well-typed `CoreExpr` to a runtime value (treating `Obs_0` / `Prop_0` as side-effect-free `()`).
pub fn eval_pure(expr: &CoreExpr) -> Result<RuntimeVal, String> {
    let mut env = BTreeMap::new();
    eval_in_env(expr, &mut env)
}

fn eval_in_env(expr: &CoreExpr, env: &mut BTreeMap<String, RuntimeVal>) -> Result<RuntimeVal, String> {
    match expr {
        CoreExpr::Unit | CoreExpr::ObsView { .. } | CoreExpr::PropWitness { .. } => {
            Ok(RuntimeVal::Unit)
        }
        CoreExpr::Int(n) => Ok(RuntimeVal::Int(*n)),
        CoreExpr::Bool(b) => Ok(RuntimeVal::Bool(*b)),
        CoreExpr::Var(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound runtime variable `{name}`")),
        CoreExpr::Add(a, b) => match (eval_in_env(a, env)?, eval_in_env(b, env)?) {
            (RuntimeVal::Int(x), RuntimeVal::Int(y)) => x
                .checked_add(y)
                .map(RuntimeVal::Int)
                .ok_or_else(|| "integer overflow in Add".to_string()),
            (lhs, rhs) => Err(format!("type mismatch in Add: {lhs:?} + {rhs:?}")),
        },
        CoreExpr::Let {
            name,
            grade,
            universe,
            rhs,
            body,
        } => {
            if grade.is_erased() || *universe != Universe::Exec {
                eval_in_env(body, env)
            } else {
                let val = eval_in_env(rhs, env)?;
                let prev = env.insert(name.clone(), val);
                let result = eval_in_env(body, env);
                match prev {
                    Some(old) => {
                        env.insert(name.clone(), old);
                    }
                    None => {
                        env.remove(name);
                    }
                }
                result
            }
        }
        CoreExpr::Seq(first, second) => {
            let _ = eval_in_env(first, env)?;
            eval_in_env(second, env)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fire_triangle_rejects_effectful_and_obs_dependent_indices() {
        assert!(check_dependent_index("n", TermKind::PureValue, Universe::Exec).is_ok());
        assert!(check_dependent_index("cap_proof", TermKind::PureValue, Universe::Prop0).is_ok());

        assert!(matches!(
            check_dependent_index(
                "perform choice.flip()",
                TermKind::EffectfulComp,
                Universe::Exec
            ),
            Err(FireTriangleError::EffectfulDependentIndex { .. })
        ));
        assert!(matches!(
            check_dependent_index("#probe(buf)", TermKind::ObsView, Universe::Obs0),
            Err(FireTriangleError::ObsInDependentIndex { .. })
        ));
        assert!(matches!(
            check_dependent_index("view_val", TermKind::PureValue, Universe::Obs0),
            Err(FireTriangleError::ObsInDependentIndex { .. })
        ));
        assert!(matches!(
            check_prop0_value("thunk(perform ch.flip())", TermKind::PureValue, Universe::Exec, true, false),
            Err(FireTriangleError::EffectfulThunkInProp0 { .. })
        ));
        assert!(matches!(
            check_prop0_value("thunk(#probe(x))", TermKind::PureValue, Universe::Exec, false, true),
            Err(FireTriangleError::ObsSubtermInProp0 { .. })
        ));
    }

    #[test]
    fn universe_flow_enforces_exec_le_prop0_lt_obs0() {
        // Permitted flows
        assert!(check_universe_flow(Universe::Exec, Universe::Exec, "runtime").is_ok());
        assert!(check_universe_flow(Universe::Exec, Universe::Prop0, "type index").is_ok());
        assert!(check_universe_flow(Universe::Exec, Universe::Obs0, "live probe").is_ok());
        assert!(check_universe_flow(Universe::Prop0, Universe::Prop0, "lemma").is_ok());
        assert!(check_universe_flow(Universe::Prop0, Universe::Obs0, "proof inspector").is_ok());
        assert!(check_universe_flow(Universe::Obs0, Universe::Obs0, "diagram").is_ok());

        // Forbidden flows
        assert!(check_universe_flow(Universe::Prop0, Universe::Exec, "proof -> branch").is_err());
        assert!(check_universe_flow(Universe::Obs0, Universe::Prop0, "widget -> kernel").is_err());
        assert!(check_universe_flow(Universe::Obs0, Universe::Exec, "probe -> control").is_err());
    }

    #[test]
    fn grade0_erasure_removes_obs_and_preserves_runtime_semantics() {
        let program = CoreExpr::Let {
            name: "x".to_string(),
            grade: Grade::One,
            universe: Universe::Exec,
            rhs: Box::new(CoreExpr::Int(20)),
            body: Box::new(CoreExpr::Let {
                name: "diag".to_string(),
                grade: Grade::Zero,
                universe: Universe::Obs0,
                rhs: Box::new(CoreExpr::ObsView {
                    label: "mode_graph".to_string(),
                    inspected: Box::new(CoreExpr::Var("x".to_string())),
                }),
                body: Box::new(CoreExpr::Seq(
                    Box::new(CoreExpr::PropWitness {
                        prop: "x == 20".to_string(),
                    }),
                    Box::new(CoreExpr::Add(
                        Box::new(CoreExpr::Var("x".to_string())),
                        Box::new(CoreExpr::Int(22)),
                    )),
                )),
            }),
        };

        assert!(contains_grade0_nodes(&program));
        let erased = erase_grade0(&program);
        assert!(!contains_grade0_nodes(&erased));
        assert_eq!(eval_pure(&program).unwrap(), RuntimeVal::Int(42));
        assert_eq!(eval_pure(&erased).unwrap(), RuntimeVal::Int(42));
    }

    #[test]
    fn eval_pure_returns_err_on_integer_overflow() {
        let pos_overflow = CoreExpr::Add(Box::new(CoreExpr::Int(i64::MAX)), Box::new(CoreExpr::Int(1)));
        assert!(eval_pure(&pos_overflow).is_err());

        let neg_overflow = CoreExpr::Add(Box::new(CoreExpr::Int(i64::MIN)), Box::new(CoreExpr::Int(-1)));
        assert!(eval_pure(&neg_overflow).is_err());
    }
}
