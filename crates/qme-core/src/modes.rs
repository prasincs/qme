//! OxCaml 3-Axis Mode Lattice & Skew-Semiring Capture Rules (`ADR-001`).
//!
//! Orthogonal axes (`specs/core_qme_calculus.md` §3):
//! - Uniqueness (past): `unique <= aliased`
//! - Linearity (future): `many <= once`
//! - Locality (region): `global <= local`

use crate::qtt::Grade;
use serde::{Deserialize, Serialize};
use std::fmt;
use thiserror::Error;

/// Past-exclusivity axis (`unique <= aliased`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Uniqueness {
    Unique,
    Aliased,
}

impl fmt::Display for Uniqueness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unique => write!(f, "unique"),
            Self::Aliased => write!(f, "aliased"),
        }
    }
}

/// Future-multiplicity axis (`many <= once`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Linearity {
    Many,
    Once,
}

impl fmt::Display for Linearity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Many => write!(f, "many"),
            Self::Once => write!(f, "once"),
        }
    }
}

/// Escape-free lexical region locality axis (`global <= local`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Locality {
    Global,
    Local,
}

impl fmt::Display for Locality {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Global => write!(f, "global"),
            Self::Local => write!(f, "local"),
        }
    }
}

/// Point in the 3-axis OxCaml mode product lattice.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Mode {
    pub uniqueness: Uniqueness,
    pub linearity: Linearity,
    pub locality: Locality,
}

impl Mode {
    pub const fn new(uniqueness: Uniqueness, linearity: Linearity, locality: Locality) -> Self {
        Self {
            uniqueness,
            linearity,
            locality,
        }
    }

    /// Standard unrestricted global value (`aliased`, `many`, `global`).
    pub const fn global_shared() -> Self {
        Self::new(Uniqueness::Aliased, Linearity::Many, Locality::Global)
    }

    /// Owned mutable buffer (`unique`, `many`, `global`).
    pub const fn unique_global() -> Self {
        Self::new(Uniqueness::Unique, Linearity::Many, Locality::Global)
    }

    /// Linear protocol handle (`unique`, `once`, `global`), e.g. `Sender` / `Receiver`.
    pub const fn linear_handle() -> Self {
        Self::new(Uniqueness::Unique, Linearity::Once, Locality::Global)
    }

    /// Stack/region-scoped unique reference (`unique`, `many`, `local`).
    pub const fn unique_local() -> Self {
        Self::new(Uniqueness::Unique, Linearity::Many, Locality::Local)
    }

    /// Pointwise submoding (`self <= target`, `T-SubMode`).
    pub const fn can_weaken(self, target: Self) -> bool {
        let u_ok = matches!(
            (self.uniqueness, target.uniqueness),
            (Uniqueness::Unique, _) | (Uniqueness::Aliased, Uniqueness::Aliased)
        );
        let l_ok = matches!(
            (self.linearity, target.linearity),
            (Linearity::Many, _) | (Linearity::Once, Linearity::Once)
        );
        let r_ok = matches!(
            (self.locality, target.locality),
            (Locality::Global, _) | (Locality::Local, Locality::Local)
        );
        u_ok && l_ok && r_ok
    }

    /// Least upper bound (join / weakening merge across control-flow branches).
    pub fn join(self, other: Self) -> Self {
        Self {
            uniqueness: self.uniqueness.max(other.uniqueness),
            linearity: self.linearity.max(other.linearity),
            locality: self.locality.max(other.locality),
        }
    }

    /// Greatest lower bound (meet / strongest combined requirement).
    pub fn meet(self, other: Self) -> Self {
        Self {
            uniqueness: self.uniqueness.min(other.uniqueness),
            linearity: self.linearity.min(other.linearity),
            locality: self.locality.min(other.locality),
        }
    }
}

impl fmt::Display for Mode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}, {}, {})", self.uniqueness, self.linearity, self.locality)
    }
}

/// Errors produced by mode lattice, region escape, and closure capture checks.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum ModeError {
    #[error("in-place mutation requires `unique` mode, but `{binding}` is `{actual}`")]
    AliasedMutationForbidden {
        binding: String,
        actual: Uniqueness,
    },
    #[error("duplication requires `many` linearity, but `{binding}` is `{actual}`")]
    OnceDuplicationForbidden { binding: String, actual: Linearity },
    #[error("region escape forbidden: `{binding}` is `local` and cannot escape into `global` context `{context}`")]
    LocalEscapeForbidden { binding: String, context: String },
    #[error("invalid mode weakening for `{binding}`: cannot weaken `{from}` to `{to}`")]
    InvalidWeakening {
        binding: String,
        from: Mode,
        to: Mode,
    },
    #[error("closure capture violation for `{binding}` (mode {binding_mode}) inside closure {closure_mode}: {reason}")]
    ClosureCaptureViolation {
        binding: String,
        closure_mode: Mode,
        binding_mode: Mode,
        reason: String,
    },
    #[error("`once` handle `{binding}` cannot be bound at unrestricted QTT grade `{grade}` (must be 0, 1, or Aff)")]
    OnceWithUnrestrictedGrade { binding: String, grade: Grade },
}

/// Checks that `binding` has `Unique` mode before authorizing destructive in-place update or Perceus reuse.
pub fn check_in_place_mutation(binding: &str, mode: Mode) -> Result<(), ModeError> {
    if mode.uniqueness == Uniqueness::Unique {
        Ok(())
    } else {
        Err(ModeError::AliasedMutationForbidden {
            binding: binding.to_string(),
            actual: mode.uniqueness,
        })
    }
}

/// Checks that `binding` has `Many` future linearity before duplicating it.
pub fn check_duplication(binding: &str, mode: Mode) -> Result<(), ModeError> {
    if mode.linearity == Linearity::Many {
        Ok(())
    } else {
        Err(ModeError::OnceDuplicationForbidden {
            binding: binding.to_string(),
            actual: mode.linearity,
        })
    }
}

/// Checks that a `Local` reference does not escape into a `Global` container, return value, or closure.
pub fn check_region_escape(
    binding: &str,
    value_mode: Mode,
    target_locality: Locality,
    context: &str,
) -> Result<(), ModeError> {
    if value_mode.locality == Locality::Local && target_locality == Locality::Global {
        Err(ModeError::LocalEscapeForbidden {
            binding: binding.to_string(),
            context: context.to_string(),
        })
    } else {
        Ok(())
    }
}

/// Checks `T-SubMode` weakening `from <= to`.
pub fn check_mode_weakening(binding: &str, from: Mode, to: Mode) -> Result<(), ModeError> {
    if from.can_weaken(to) {
        Ok(())
    } else {
        Err(ModeError::InvalidWeakening {
            binding: binding.to_string(),
            from,
            to,
        })
    }
}

/// Enforces QTT grade / OxCaml linearity coupling (`specs/core_qme_calculus.md` §2.4).
pub fn check_grade_mode_coupling(binding: &str, grade: Grade, mode: Mode) -> Result<(), ModeError> {
    if mode.linearity == Linearity::Once && matches!(grade, Grade::Rel | Grade::Omega) {
        return Err(ModeError::OnceWithUnrestrictedGrade {
            binding: binding.to_string(),
            grade,
        });
    }
    Ok(())
}

/// Enforces Lorenzen skew-semiring closure capture boundaries (`specs/core_qme_calculus.md` §3.1).
pub fn check_closure_capture(
    closure_mode: Mode,
    captured: &[(&str, Grade, Mode)],
) -> Result<(), ModeError> {
    for &(name, grade, binding_mode) in captured {
        if grade.is_erased() {
            continue;
        }
        if closure_mode.linearity == Linearity::Many {
            if binding_mode.linearity == Linearity::Once {
                return Err(ModeError::ClosureCaptureViolation {
                    binding: name.to_string(),
                    closure_mode,
                    binding_mode,
                    reason: "cannot capture `once` handle inside a `many` closure".to_string(),
                });
            }
            if binding_mode.uniqueness == Uniqueness::Unique {
                return Err(ModeError::ClosureCaptureViolation {
                    binding: name.to_string(),
                    closure_mode,
                    binding_mode,
                    reason: "cannot capture `unique` reference inside a `many` closure (repeated calls would alias)".to_string(),
                });
            }
            if grade != Grade::Omega {
                return Err(ModeError::ClosureCaptureViolation {
                    binding: name.to_string(),
                    closure_mode,
                    binding_mode,
                    reason: format!(
                        "cannot capture non-omega QTT binding (grade `{grade}`) inside a `many` closure (must be `0` or `omega`)"
                    ),
                });
            }
        }
        if closure_mode.locality == Locality::Global && binding_mode.locality == Locality::Local {
            return Err(ModeError::ClosureCaptureViolation {
                binding: name.to_string(),
                closure_mode,
                binding_mode,
                reason: "cannot capture `local` reference inside a `global` closure".to_string(),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weakening_respects_all_three_axes() {
        let u = Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global);
        let a = Mode::new(Uniqueness::Aliased, Linearity::Many, Locality::Global);
        let o = Mode::new(Uniqueness::Aliased, Linearity::Once, Locality::Local);

        assert!(u.can_weaken(a));
        assert!(a.can_weaken(o));
        assert!(u.can_weaken(o));

        assert!(!a.can_weaken(u));
        assert!(!o.can_weaken(a));
        assert!(check_mode_weakening("buf", a, u).is_err());
    }

    #[test]
    fn mutation_duplication_and_escape_checks() {
        assert!(check_in_place_mutation("ring", Mode::unique_global()).is_ok());
        assert!(check_in_place_mutation("ring", Mode::global_shared()).is_err());

        assert!(check_duplication("cfg", Mode::global_shared()).is_ok());
        assert!(check_duplication("tx", Mode::linear_handle()).is_err());

        assert!(
            check_region_escape("slice", Mode::unique_local(), Locality::Local, "region r").is_ok()
        );
        assert!(
            check_region_escape(
                "slice",
                Mode::unique_local(),
                Locality::Global,
                "return_val"
            )
            .is_err()
        );
    }

    #[test]
    fn skew_semiring_closure_capture_enforces_once_unique_local_and_omega() {
        let many_global = Mode::global_shared();
        let once_local = Mode::new(Uniqueness::Aliased, Linearity::Once, Locality::Local);

        // `many` closure cannot capture `once` or `unique`
        assert!(
            check_closure_capture(many_global, &[("tx", Grade::One, Mode::linear_handle())])
                .is_err()
        );
        assert!(
            check_closure_capture(many_global, &[("buf", Grade::One, Mode::unique_global())])
                .is_err()
        );
        // `many` closure cannot capture non-omega QTT grades (1, Aff, Rel) even if aliased/many/global
        for grade in [Grade::One, Grade::Aff, Grade::Rel] {
            assert!(
                check_closure_capture(many_global, &[("x", grade, Mode::global_shared())]).is_err(),
                "expected many closure to reject grade {grade}"
            );
        }
        // `many` closure CAN capture `omega` + `(aliased, many, global)`
        assert!(
            check_closure_capture(many_global, &[("cfg", Grade::Omega, Mode::global_shared())])
                .is_ok()
        );
        // `global` closure cannot capture `local`
        assert!(
            check_closure_capture(
                many_global,
                &[(
                    "r",
                    Grade::Omega,
                    Mode::new(Uniqueness::Aliased, Linearity::Many, Locality::Local)
                )]
            )
            .is_err()
        );
        // `once` + `local` closure CAN capture `once`, `unique`, and `local`
        assert!(
            check_closure_capture(
                once_local,
                &[
                    ("tx", Grade::One, Mode::linear_handle()),
                    ("buf", Grade::One, Mode::unique_local()),
                ]
            )
            .is_ok()
        );
        // Erased grade-0 bindings never restrict capture
        assert!(
            check_closure_capture(many_global, &[("ghost", Grade::Zero, Mode::linear_handle())])
                .is_ok()
        );
    }

    #[test]
    fn once_handle_cannot_have_rel_or_omega_grade() {
        assert!(check_grade_mode_coupling("tx", Grade::One, Mode::linear_handle()).is_ok());
        assert!(check_grade_mode_coupling("tx", Grade::Aff, Mode::linear_handle()).is_ok());
        assert!(check_grade_mode_coupling("tx", Grade::Rel, Mode::linear_handle()).is_err());
        assert!(check_grade_mode_coupling("tx", Grade::Omega, Mode::linear_handle()).is_err());
    }
}
