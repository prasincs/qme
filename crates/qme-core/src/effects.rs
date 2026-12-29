//! Unified Monoidal Effect Rows & Control-Flow Linearity (`F°_eff`).
//!
//! Implements `specs/core_qme_calculus.md` §4:
//! - Morris & McKinna monoidal row composition (`ζ₁ ⊙ ζ₂ ~ ζ₃`) with label disjointness.
//! - Three-way Control-Flow Linearity (`LinearOneShot`, `AbortiveOneShot`, `Multishot`).

use crate::modes::{Linearity, Mode, Uniqueness};
use crate::qtt::Grade;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;
use thiserror::Error;

/// Three-way Control-Flow Linearity classification (`F°_eff`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ControlFlowLinearity {
    /// Resumed strictly once (e.g., cooperative `Yield`, colorless async I/O).
    LinearOneShot,
    /// Resumed 0 or 1 times (e.g., `Fail`, cancellation); requires lexical `defer` for live `once` handles.
    AbortiveOneShot,
    /// Resumed 0, 1, or >=2 times (e.g., `Choice`, backtracking); unconditionally forbids live `once` or `unique`.
    Multishot,
}

impl fmt::Display for ControlFlowLinearity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LinearOneShot => write!(f, "LinearOneShot"),
            Self::AbortiveOneShot => write!(f, "AbortiveOneShot"),
            Self::Multishot => write!(f, "Multishot"),
        }
    }
}

/// An individual effect capability label inside a monoidal effect row.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct EffectLabel {
    pub name: String,
    pub cfl: ControlFlowLinearity,
    pub modal_absolute: bool,
}

impl EffectLabel {
    pub fn new(name: impl Into<String>, cfl: ControlFlowLinearity, modal_absolute: bool) -> Self {
        Self {
            name: name.into(),
            cfl,
            modal_absolute,
        }
    }
}

/// Monoidal effect row `ζ`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct EffectRow {
    pub effects: Vec<EffectLabel>,
}

impl EffectRow {
    pub fn empty() -> Self {
        Self {
            effects: Vec::new(),
        }
    }

    pub fn singleton(label: EffectLabel) -> Self {
        Self {
            effects: vec![label],
        }
    }

    pub fn is_empty(&self) -> bool {
        self.effects.is_empty()
    }

    pub fn contains(&self, name: &str) -> bool {
        self.effects.iter().any(|e| e.name == name)
    }

    /// Monoidal row composition `self ⊙ other ~ combined`, enforcing label disjointness.
    pub fn split_compose(&self, other: &Self) -> Result<Self, ModeEffectError> {
        let mut seen = BTreeSet::new();
        let mut combined = Vec::with_capacity(self.effects.len() + other.effects.len());
        for eff in self.effects.iter().chain(other.effects.iter()) {
            if !seen.insert(eff.name.clone()) {
                return Err(ModeEffectError::DuplicateEffectLabel {
                    label: eff.name.clone(),
                });
            }
            combined.push(eff.clone());
        }
        combined.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(Self { effects: combined })
    }
}

/// A binding remaining live in the delimited continuation `Δ_live` at a `perform` site.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LiveBinding {
    pub name: String,
    pub mode: Mode,
    pub grade: Grade,
    pub has_lexical_defer: bool,
}

impl LiveBinding {
    pub fn new(
        name: impl Into<String>,
        mode: Mode,
        grade: Grade,
        has_lexical_defer: bool,
    ) -> Self {
        Self {
            name: name.into(),
            mode,
            grade,
            has_lexical_defer,
        }
    }
}

/// Static errors from monoidal row splitting and Control-Flow Linearity checks.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ModeEffectError {
    #[error("monoidal row split failed: duplicate effect capability label `{label}`")]
    DuplicateEffectLabel { label: String },
    #[error("E-CFL-Violation: multishot effect cannot capture live `once` binding `{binding}`")]
    MultishotCapturesOnce { binding: String },
    #[error("E-CFL-Violation: multishot effect cannot capture live `unique` binding `{binding}`")]
    MultishotCapturesUnique { binding: String },
    #[error("E-CFL-Violation: multishot effect cannot capture non-omega QTT binding `{binding}` (grade {grade}; multishot requires grade 0 or omega)")]
    MultishotCapturesNonOmegaGrade { binding: String, grade: Grade },
    #[error("E-CFL-Violation: abortive effect captures live `once` handle `{binding}` without verified lexical `defer` discharge")]
    AbortiveUndischargedOnce { binding: String },
    #[error("E-CFL-Violation: abortive effect captures live linear/relevant binding `{binding}` (grade {grade}) without verified per-binding lexical `defer` discharge")]
    AbortiveUndischargedLinearGrade { binding: String, grade: Grade },
    #[error("E-CFL-Violation: `defer` cleanup for `{binding}` performs forbidden `{cfl}` effect `{effect}` (cleanup must be pure or LinearOneShot)")]
    UnsafeDeferCleanupEffect {
        binding: String,
        effect: String,
        cfl: ControlFlowLinearity,
    },
}

/// Statically verifies `E-CFL-Violation` rules for capturing `live_bindings` across an effect operation.
///
/// Enforces strict per-binding lexical `defer` discharge (`ADR-013` Gap 3): every live `once`
/// handle or linear/relevant (`1`, `Rel`) binding must individually have `has_lexical_defer == true`
/// when an `AbortiveOneShot` operation executes.
pub fn check_continuation_capture(
    cfl: ControlFlowLinearity,
    live_bindings: &[LiveBinding],
) -> Result<(), ModeEffectError> {
    for binding in live_bindings {
        if binding.grade.is_erased() {
            continue;
        }
        match cfl {
            ControlFlowLinearity::LinearOneShot => {
                // Linear 1-shot continuations resume strictly once, preserving `unique`, `once`, and `local`.
            }
            ControlFlowLinearity::AbortiveOneShot => {
                let discharged = binding.has_lexical_defer;
                if binding.mode.linearity == Linearity::Once && !discharged {
                    return Err(ModeEffectError::AbortiveUndischargedOnce {
                        binding: binding.name.clone(),
                    });
                }
                if matches!(binding.grade, Grade::One | Grade::Rel) && !discharged {
                    return Err(ModeEffectError::AbortiveUndischargedLinearGrade {
                        binding: binding.name.clone(),
                        grade: binding.grade,
                    });
                }
            }
            ControlFlowLinearity::Multishot => {
                if binding.mode.linearity == Linearity::Once {
                    return Err(ModeEffectError::MultishotCapturesOnce {
                        binding: binding.name.clone(),
                    });
                }
                if binding.mode.uniqueness == Uniqueness::Unique {
                    return Err(ModeEffectError::MultishotCapturesUnique {
                        binding: binding.name.clone(),
                    });
                }
                if binding.grade != Grade::Omega {
                    return Err(ModeEffectError::MultishotCapturesNonOmegaGrade {
                        binding: binding.name.clone(),
                        grade: binding.grade,
                    });
                }
            }
        }
    }
    Ok(())
}

/// Verifies that a `defer` cleanup body for `binding` performs ONLY pure (`∅`) or `LinearOneShot`
/// effects (`ADR-013` Gap 3), statically rejecting `AbortiveOneShot` and `Multishot` effects inside cleanup.
pub fn check_defer_cleanup_effects(
    binding: &str,
    cleanup_effects: &[EffectLabel],
) -> Result<(), ModeEffectError> {
    for eff in cleanup_effects {
        if !matches!(eff.cfl, ControlFlowLinearity::LinearOneShot) {
            return Err(ModeEffectError::UnsafeDeferCleanupEffect {
                binding: binding.to_string(),
                effect: eff.name.clone(),
                cfl: eff.cfl,
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::modes::Locality;

    #[test]
    fn monoidal_row_split_enforces_disjointness_and_identity() {
        let yield_row = EffectRow::singleton(EffectLabel::new(
            "Yield",
            ControlFlowLinearity::LinearOneShot,
            false,
        ));
        let fail_row = EffectRow::singleton(EffectLabel::new(
            "Fail",
            ControlFlowLinearity::AbortiveOneShot,
            true,
        ));

        let combined = yield_row.split_compose(&fail_row).expect("disjoint split");
        assert!(combined.contains("Yield"));
        assert!(combined.contains("Fail"));

        // Identity
        assert_eq!(
            EffectRow::empty().split_compose(&yield_row).unwrap(),
            yield_row
        );

        // Duplicate label rejected
        assert!(yield_row.split_compose(&yield_row).is_err());
    }

    #[test]
    fn linear_oneshot_allows_unique_and_once() {
        let live = vec![
            LiveBinding::new("tx", Mode::linear_handle(), Grade::One, false),
            LiveBinding::new("ring", Mode::unique_local(), Grade::One, false),
        ];
        assert!(check_continuation_capture(ControlFlowLinearity::LinearOneShot, &live).is_ok());
    }

    #[test]
    fn abortive_oneshot_requires_per_binding_lexical_defer() {
        let tx_no_defer = vec![LiveBinding::new(
            "tx",
            Mode::linear_handle(),
            Grade::One,
            false,
        )];
        assert!(matches!(
            check_continuation_capture(ControlFlowLinearity::AbortiveOneShot, &tx_no_defer),
            Err(ModeEffectError::AbortiveUndischargedOnce { .. })
        ));

        // Covering only `tx` while `rx` lacks its own `defer` MUST fail (no coarse scope bypass)
        let partial_defer = vec![
            LiveBinding::new("tx", Mode::linear_handle(), Grade::One, true),
            LiveBinding::new("rx", Mode::linear_handle(), Grade::One, false),
        ];
        assert!(matches!(
            check_continuation_capture(ControlFlowLinearity::AbortiveOneShot, &partial_defer),
            Err(ModeEffectError::AbortiveUndischargedOnce { ref binding }) if binding == "rx"
        ));

        // Covering every live `once` binding individually succeeds
        let all_deferred = vec![
            LiveBinding::new("tx", Mode::linear_handle(), Grade::One, true),
            LiveBinding::new("rx", Mode::linear_handle(), Grade::One, true),
        ];
        assert!(
            check_continuation_capture(ControlFlowLinearity::AbortiveOneShot, &all_deferred).is_ok()
        );

        // Affine unique buffer without `once` is automatically reclaimed on abort
        let aff_unique = vec![LiveBinding::new(
            "tmp_buf",
            Mode::unique_global(),
            Grade::Aff,
            false,
        )];
        assert!(
            check_continuation_capture(ControlFlowLinearity::AbortiveOneShot, &aff_unique).is_ok()
        );
    }

    #[test]
    fn defer_cleanup_rejects_abortive_and_multishot_effects() {
        let yield_eff = EffectLabel::new("Yield", ControlFlowLinearity::LinearOneShot, false);
        let cancel_eff = EffectLabel::new("Cancel", ControlFlowLinearity::AbortiveOneShot, false);
        let choice_eff = EffectLabel::new("Choice", ControlFlowLinearity::Multishot, false);

        assert!(check_defer_cleanup_effects("tx", &[]).is_ok());
        assert!(check_defer_cleanup_effects("tx", &[yield_eff]).is_ok());
        assert!(matches!(
            check_defer_cleanup_effects("tx", &[cancel_eff]),
            Err(ModeEffectError::UnsafeDeferCleanupEffect {
                cfl: ControlFlowLinearity::AbortiveOneShot,
                ..
            })
        ));
        assert!(matches!(
            check_defer_cleanup_effects("tx", &[choice_eff]),
            Err(ModeEffectError::UnsafeDeferCleanupEffect {
                cfl: ControlFlowLinearity::Multishot,
                ..
            })
        ));
    }

    #[test]
    fn multishot_unconditionally_rejects_once_and_unique_even_with_defer() {
        let live_once = vec![LiveBinding::new(
            "tx",
            Mode::new(Uniqueness::Aliased, Linearity::Once, Locality::Global),
            Grade::One,
            true,
        )];
        assert!(matches!(
            check_continuation_capture(ControlFlowLinearity::Multishot, &live_once),
            Err(ModeEffectError::MultishotCapturesOnce { .. })
        ));

        let live_unique = vec![LiveBinding::new(
            "ring",
            Mode::unique_global(),
            Grade::Omega,
            true,
        )];
        assert!(matches!(
            check_continuation_capture(ControlFlowLinearity::Multishot, &live_unique),
            Err(ModeEffectError::MultishotCapturesUnique { .. })
        ));

        // Shared many bindings (or erased grade-0 bindings) are allowed across multishot
        let live_shared = vec![
            LiveBinding::new("cfg", Mode::global_shared(), Grade::Omega, false),
            LiveBinding::new("ghost_tx", Mode::linear_handle(), Grade::Zero, false),
        ];
        assert!(check_continuation_capture(ControlFlowLinearity::Multishot, &live_shared).is_ok());
    }

    #[test]
    fn multishot_rejects_non_omega_qtt_grades_even_for_shared_many_bindings() {
        for grade in [Grade::One, Grade::Aff, Grade::Rel] {
            let live = vec![LiveBinding::new(
                "qtt_restricted",
                Mode::global_shared(),
                grade,
                true,
            )];
            assert_eq!(
                check_continuation_capture(ControlFlowLinearity::Multishot, &live),
                Err(ModeEffectError::MultishotCapturesNonOmegaGrade {
                    binding: "qtt_restricted".to_string(),
                    grade,
                })
            );
        }
    }
}
