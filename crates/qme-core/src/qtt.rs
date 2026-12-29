//! QTT 5-Point Semiring `{0, 1, Aff, Rel, omega}` with interval semantics over `N`.
//!
//! Exact denotation (`specs/core_qme_calculus.md` §2, `ADR-002`):
//! - `0`     = `{0}`      = `(can_be_zero: true,  max: Zero)`
//! - `1`     = `{1}`      = `(can_be_zero: false, max: One)`
//! - `Aff`   = `{0, 1}`   = `(can_be_zero: true,  max: One)`
//! - `Rel`   = `N >= 1`   = `(can_be_zero: false, max: Inf)`
//! - `omega` = `N`        = `(can_be_zero: true,  max: Inf)`

use serde::{Deserialize, Serialize};
use std::fmt;

/// Maximum multiplicity bound in the interval abstraction over `N`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum MaxCount {
    Zero,
    One,
    Inf,
}

impl MaxCount {
    const fn add(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Zero, other) | (other, Self::Zero) => other,
            (Self::One, Self::One)
            | (Self::One, Self::Inf)
            | (Self::Inf, Self::One)
            | (Self::Inf, Self::Inf) => Self::Inf,
        }
    }

    const fn mul(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Zero, _) | (_, Self::Zero) => Self::Zero,
            (Self::One, other) | (other, Self::One) => other,
            (Self::Inf, Self::Inf) => Self::Inf,
        }
    }
}

/// Usage grade in the Core-QME 5-point QTT semiring.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Grade {
    /// Erased compile-time/proof/observational grade (`{0}`).
    Zero,
    /// Strict linear runtime grade (`{1}`).
    One,
    /// Affine runtime grade (`{0, 1}`).
    Aff,
    /// Relevant (at-least-once) runtime grade (`N >= 1`).
    Rel,
    /// Unrestricted runtime grade (`N`).
    Omega,
}

impl Grade {
    /// All 5 elements of the semiring in canonical spec order.
    pub const ALL: [Grade; 5] = [
        Grade::Zero,
        Grade::One,
        Grade::Aff,
        Grade::Rel,
        Grade::Omega,
    ];

    /// Interval representation `(can_be_zero, max_count)`.
    const fn interval(self) -> (bool, MaxCount) {
        match self {
            Self::Zero => (true, MaxCount::Zero),
            Self::One => (false, MaxCount::One),
            Self::Aff => (true, MaxCount::One),
            Self::Rel => (false, MaxCount::Inf),
            Self::Omega => (true, MaxCount::Inf),
        }
    }

    /// Reconstruct a grade from its interval representation.
    const fn from_interval(can_be_zero: bool, max_count: MaxCount) -> Self {
        match (can_be_zero, max_count) {
            (_, MaxCount::Zero) => Self::Zero,
            (false, MaxCount::One) => Self::One,
            (true, MaxCount::One) => Self::Aff,
            (false, MaxCount::Inf) => Self::Rel,
            (true, MaxCount::Inf) => Self::Omega,
        }
    }

    /// Returns `true` iff this grade is strictly erased (`Grade::Zero`).
    pub const fn is_erased(self) -> bool {
        matches!(self, Self::Zero)
    }

    /// Returns `true` iff this grade permits runtime usage (`{1, Aff, Rel, omega}`).
    pub const fn is_runtime(self) -> bool {
        !self.is_erased()
    }

    /// Semiring addition (`+`, context splitting / joining).
    ///
    /// Identity: `Zero`. Preserves at-least-once relevance (`1 + omega = Rel`).
    pub const fn add(self, rhs: Self) -> Self {
        let (z1, m1) = self.interval();
        let (z2, m2) = rhs.interval();
        Self::from_interval(z1 && z2, m1.add(m2))
    }

    /// Semiring multiplication (`*`, grade scaling / substitution).
    ///
    /// Identity: `One`, annihilator: `Zero`, `Aff * Rel = omega`.
    pub const fn mul(self, rhs: Self) -> Self {
        if matches!(self, Self::Zero) || matches!(rhs, Self::Zero) {
            return Self::Zero;
        }
        let (z1, m1) = self.interval();
        let (z2, m2) = rhs.interval();
        Self::from_interval(z1 || z2, m1.mul(m2))
    }

    /// Sub-usaging partial order (`demand <= supply` iff `[[demand]] ⊆ [[supply]]`).
    ///
    /// Returns `true` iff a context supplying `supply` satisfies a term demanding `demand`.
    /// Crucially, `supply = Zero` NEVER satisfies any runtime demand (`{1, Aff, Rel, omega}`).
    pub const fn sub_usage_allows(supply: Self, demand: Self) -> bool {
        let (sup_z, sup_m) = supply.interval();
        let (dem_z, dem_m) = demand.interval();
        let zero_ok = !dem_z || sup_z;
        let max_ok = matches!(
            (dem_m, sup_m),
            (MaxCount::Zero, _)
                | (MaxCount::One, MaxCount::One | MaxCount::Inf)
                | (MaxCount::Inf, MaxCount::Inf)
        );
        zero_ok && max_ok
    }
}

impl fmt::Display for Grade {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Zero => write!(f, "0"),
            Self::One => write!(f, "1"),
            Self::Aff => write!(f, "Aff"),
            Self::Rel => write!(f, "Rel"),
            Self::Omega => write!(f, "omega"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Grade::{self, Aff, Omega, One, Rel, Zero};

    #[test]
    fn addition_matches_spec_cayley_table() {
        let expected = [
            // +     0      1      Aff    Rel    omega
            /* 0 */ [Zero, One, Aff, Rel, Omega],
            /* 1 */ [One, Rel, Rel, Rel, Rel],
            /* A */ [Aff, Rel, Omega, Rel, Omega],
            /* R */ [Rel, Rel, Rel, Rel, Rel],
            /* w */ [Omega, Rel, Omega, Rel, Omega],
        ];
        for (i, &a) in Grade::ALL.iter().enumerate() {
            for (j, &b) in Grade::ALL.iter().enumerate() {
                assert_eq!(a.add(b), expected[i][j], "mismatch for {a} + {b}");
            }
        }
        assert_eq!(One.add(Omega), Rel);
        assert_eq!(Aff.add(Aff), Omega);
    }

    #[test]
    fn multiplication_matches_spec_cayley_table() {
        let expected = [
            // *     0     1     Aff    Rel    omega
            /* 0 */ [Zero, Zero, Zero, Zero, Zero],
            /* 1 */ [Zero, One, Aff, Rel, Omega],
            /* A */ [Zero, Aff, Aff, Omega, Omega],
            /* R */ [Zero, Rel, Omega, Rel, Omega],
            /* w */ [Zero, Omega, Omega, Omega, Omega],
        ];
        for (i, &a) in Grade::ALL.iter().enumerate() {
            for (j, &b) in Grade::ALL.iter().enumerate() {
                assert_eq!(a.mul(b), expected[i][j], "mismatch for {a} * {b}");
            }
        }
        assert_eq!(Aff.mul(Rel), Omega);
    }

    #[test]
    fn sub_usage_matches_spec_table_and_blocks_zero_promotion() {
        // Rows = demand, Cols = supply (specs/core_qme_calculus.md §2.3)
        let expected = [
            // sup:  0      1      Aff    Rel    omega
            /* 0 */ [true, false, true, false, true],
            /* 1 */ [false, true, true, true, true],
            /* A */ [false, false, true, false, true],
            /* R */ [false, false, false, true, true],
            /* w */ [false, false, false, false, true],
        ];
        for (d_idx, &demand) in Grade::ALL.iter().enumerate() {
            for (s_idx, &supply) in Grade::ALL.iter().enumerate() {
                assert_eq!(
                    Grade::sub_usage_allows(supply, demand),
                    expected[d_idx][s_idx],
                    "mismatch for demand={demand} <= supply={supply}"
                );
            }
        }

        // Non-promotability of Grade::Zero
        for runtime_demand in [One, Aff, Rel, Omega] {
            assert!(
                !Grade::sub_usage_allows(Zero, runtime_demand),
                "Zero supply must NEVER satisfy runtime demand {runtime_demand}"
            );
        }
    }

    #[test]
    fn exhaustive_semiring_axioms_hold() {
        for &a in &Grade::ALL {
            // Identities and annihilation
            assert_eq!(a.add(Zero), a);
            assert_eq!(Zero.add(a), a);
            assert_eq!(a.mul(One), a);
            assert_eq!(One.mul(a), a);
            assert_eq!(a.mul(Zero), Zero);
            assert_eq!(Zero.mul(a), Zero);
            // Reflexivity of sub-usaging
            assert!(Grade::sub_usage_allows(a, a));

            for &b in &Grade::ALL {
                // Commutativity
                assert_eq!(a.add(b), b.add(a));
                assert_eq!(a.mul(b), b.mul(a));
                // Antisymmetry of sub-usaging
                if Grade::sub_usage_allows(a, b) && Grade::sub_usage_allows(b, a) {
                    assert_eq!(a, b);
                }

                for &c in &Grade::ALL {
                    // Associativity
                    assert_eq!(a.add(b).add(c), a.add(b.add(c)));
                    assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
                    // Distributivity
                    assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
                    assert_eq!(a.add(b).mul(c), a.mul(c).add(b.mul(c)));
                    // Transitivity of sub-usaging
                    if Grade::sub_usage_allows(b, a) && Grade::sub_usage_allows(c, b) {
                        assert!(Grade::sub_usage_allows(c, a));
                    }
                }
            }
        }
    }
}
