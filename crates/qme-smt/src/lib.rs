//! Fail-Closed Tier-1 SMT Proof-Checker Kernel (`crates/qme-smt`, `ADR-007`).
//!
//! Unchecked solver `Unsat` verdicts are NEVER trusted. [`kernel::ProofCert`] keeps all
//! fields strictly private so ONLY [`kernel::verify_resolution_proof`] (alias
//! [`kernel::verify_certificate`]) can mint [`SmtVerdict::Verified`]. Any malformed,
//! skipped, or unsound derivation downgrades fail-closed to [`SmtVerdict::Unknown`].

#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use std::fmt;

/// Solver telemetry attached to SMT inspection & `Unknown` verdicts (for Proof-State Inspector).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SmtTelemetry {
    pub solver_backend: String,
    pub fuel_used: u64,
    pub trigger_matches: u64,
}

impl SmtTelemetry {
    pub fn new(solver_backend: impl Into<String>, fuel_used: u64, trigger_matches: u64) -> Self {
        Self {
            solver_backend: solver_backend.into(),
            fuel_used,
            trigger_matches,
        }
    }
}

/// Propositional literal over 1-indexed Boolean variables (`var >= 1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Literal {
    pub var: u32,
    pub negated: bool,
}

impl Literal {
    pub const fn pos(var: u32) -> Self {
        Self {
            var,
            negated: false,
        }
    }

    pub const fn neg(var: u32) -> Self {
        Self { var, negated: true }
    }

    pub const fn complement(self) -> Self {
        Self {
            var: self.var,
            negated: !self.negated,
        }
    }
}

impl fmt::Display for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.negated {
            write!(f, "~x{}", self.var)
        } else {
            write!(f, "x{}", self.var)
        }
    }
}

/// Disjunctive clause of propositional literals; the empty clause `[]` denotes `False` (`Unsat`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Clause {
    pub literals: Vec<Literal>,
}

impl Clause {
    pub fn new(mut literals: Vec<Literal>) -> Self {
        literals.sort();
        literals.dedup();
        Self { literals }
    }

    pub fn empty() -> Self {
        Self {
            literals: Vec::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.literals.is_empty()
    }

    pub fn canonicalized(&self) -> Self {
        Self::new(self.literals.clone())
    }

    pub fn contains(&self, lit: Literal) -> bool {
        self.literals.contains(&lit)
    }
}

/// Propositional formula in Conjunctive Normal Form (CNF).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CnfFormula {
    pub clauses: Vec<Clause>,
}

impl CnfFormula {
    pub fn new(clauses: Vec<Clause>) -> Self {
        Self { clauses }
    }
}

/// Single binary resolution inference step deriving `resolvent` from `clauses[left_idx]`
/// and `clauses[right_idx]` by eliminating complementary literals on `pivot_var`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolutionStep {
    pub left_idx: usize,
    pub right_idx: usize,
    pub pivot_var: u32,
    pub resolvent: Clause,
}

/// Untrusted candidate resolution refutation proof produced by a Tier-1 solver.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolutionProof {
    pub steps: Vec<ResolutionStep>,
}

/// Result returned by the Tier-1 SMT kernel boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtVerdict {
    /// Mathematically verified proof certificate minted ONLY by [`kernel`].
    Verified(kernel::ProofCert),
    /// Satisfying counterexample model falsifying the refinement obligation.
    Counterexample(String),
    /// Fail-closed fallback whenever proof verification fails, is missing, or hits limits.
    Unknown(SmtTelemetry),
}

/// Small trusted proof-checker kernel (`ProofCert` is opaque outside this module).
pub mod kernel {
    use super::{Clause, CnfFormula, Literal, ResolutionProof, SmtTelemetry, SmtVerdict};
    use sha2::{Digest, Sha256};

    /// Kernel-verified proof certificate.
    ///
    /// All fields are strictly private so external code (including untrusted solver adapters)
    /// CANNOT fabricate a `ProofCert` without passing [`verify_resolution_proof`].
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ProofCert {
        formula_sha256: String,
        steps_verified: usize,
        backend: String,
    }

    impl ProofCert {
        pub fn formula_sha256(&self) -> &str {
            &self.formula_sha256
        }

        pub fn steps_verified(&self) -> usize {
            self.steps_verified
        }

        pub fn backend(&self) -> &str {
            &self.backend
        }
    }

    /// Independently checks a CNF resolution refutation proof step-by-step.
    ///
    /// Returns [`SmtVerdict::Verified`] ONLY when:
    /// 1. Every formula clause contains valid 1-indexed variables (`var > 0`).
    /// 2. Every step references in-bounds parent clauses (`left_idx`, `right_idx`).
    /// 3. One parent contains `+pivot_var` and the other contains `-pivot_var`.
    /// 4. The step's claimed `resolvent` equals the exact canonical resolution of the parents.
    /// 5. The final derived clause is strictly empty (`[]`, i.e., `False`).
    ///
    /// Any discrepancy fails closed to [`SmtVerdict::Unknown`].
    pub fn verify_resolution_proof(
        formula: &CnfFormula,
        proof: &ResolutionProof,
        telemetry: SmtTelemetry,
    ) -> SmtVerdict {
        // Validate formula literals (1-indexed variables only)
        let mut derived: Vec<Clause> = Vec::with_capacity(formula.clauses.len() + proof.steps.len());
        for clause in &formula.clauses {
            if clause.literals.iter().any(|l| l.var == 0) {
                return SmtVerdict::Unknown(telemetry);
            }
            derived.push(clause.canonicalized());
        }

        if proof.steps.is_empty() {
            // Only accept a zero-step refutation if the input formula itself already contains `[]`.
            if derived.iter().any(Clause::is_empty) {
                let formula_sha256 = hash_formula(&derived);
                return SmtVerdict::Verified(ProofCert {
                    formula_sha256,
                    steps_verified: 0,
                    backend: telemetry.solver_backend,
                });
            }
            return SmtVerdict::Unknown(telemetry);
        }

        for step in &proof.steps {
            if step.pivot_var == 0 {
                return SmtVerdict::Unknown(telemetry);
            }
            if step.resolvent.literals.iter().any(|l| l.var == 0) {
                return SmtVerdict::Unknown(telemetry);
            }
            let Some(left) = derived.get(step.left_idx) else {
                return SmtVerdict::Unknown(telemetry);
            };
            let Some(right) = derived.get(step.right_idx) else {
                return SmtVerdict::Unknown(telemetry);
            };

            let pos = Literal::pos(step.pivot_var);
            let neg = Literal::neg(step.pivot_var);

            let (left_piv, right_piv) = if left.contains(pos) && right.contains(neg) {
                (pos, neg)
            } else if left.contains(neg) && right.contains(pos) {
                (neg, pos)
            } else {
                return SmtVerdict::Unknown(telemetry);
            };

            let mut expected_lits = Vec::with_capacity(left.literals.len() + right.literals.len());
            for &lit in &left.literals {
                if lit != left_piv {
                    expected_lits.push(lit);
                }
            }
            for &lit in &right.literals {
                if lit != right_piv {
                    expected_lits.push(lit);
                }
            }
            let expected = Clause::new(expected_lits);
            let claimed = step.resolvent.canonicalized();

            if expected != claimed {
                return SmtVerdict::Unknown(telemetry);
            }
            derived.push(expected);
        }

        // Must derive the empty clause `[]` as the final step.
        if !derived.last().is_some_and(Clause::is_empty) {
            return SmtVerdict::Unknown(telemetry);
        }

        let formula_sha256 = hash_formula(&derived[..formula.clauses.len()]);
        SmtVerdict::Verified(ProofCert {
            formula_sha256,
            steps_verified: proof.steps.len(),
            backend: telemetry.solver_backend,
        })
    }

    /// Canonical entrypoint alias matching `PROJECT.md` Interface Contract #3.
    pub fn verify_certificate(
        formula: &CnfFormula,
        proof: &ResolutionProof,
        telemetry: SmtTelemetry,
    ) -> SmtVerdict {
        verify_resolution_proof(formula, proof, telemetry)
    }

    fn hash_formula(clauses: &[Clause]) -> String {
        let mut hasher = Sha256::new();
        hasher.update((clauses.len() as u64).to_le_bytes());
        for clause in clauses {
            hasher.update(b"[");
            hasher.update((clause.literals.len() as u64).to_le_bytes());
            for lit in &clause.literals {
                hasher.update(lit.var.to_le_bytes());
                hasher.update([u8::from(lit.negated)]);
            }
            hasher.update(b"]");
        }
        let digest = hasher.finalize();
        let mut hex = String::with_capacity(64);
        for byte in digest {
            use std::fmt::Write as _;
            let _ = write!(&mut hex, "{byte:02x}");
        }
        hex
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_unsat_formula() -> CnfFormula {
        // (x1) ∧ (~x1 ∨ x2) ∧ (~x2)
        CnfFormula::new(vec![
            Clause::new(vec![Literal::pos(1)]),
            Clause::new(vec![Literal::neg(1), Literal::pos(2)]),
            Clause::new(vec![Literal::neg(2)]),
        ])
    }

    fn sample_valid_proof() -> ResolutionProof {
        ResolutionProof {
            steps: vec![
                // Resolve C0=(x1) and C1=(~x1 ∨ x2) on x1 -> C3=(x2)
                ResolutionStep {
                    left_idx: 0,
                    right_idx: 1,
                    pivot_var: 1,
                    resolvent: Clause::new(vec![Literal::pos(2)]),
                },
                // Resolve C3=(x2) and C2=(~x2) on x2 -> C4=([])
                ResolutionStep {
                    left_idx: 3,
                    right_idx: 2,
                    pivot_var: 2,
                    resolvent: Clause::empty(),
                },
            ],
        }
    }

    #[test]
    fn accepts_genuine_resolution_proof_and_mints_cert() {
        let formula = sample_unsat_formula();
        let proof = sample_valid_proof();
        let telemetry = SmtTelemetry::new("oxiz-lrat-kernel", 12, 0);

        match kernel::verify_resolution_proof(&formula, &proof, telemetry) {
            SmtVerdict::Verified(cert) => {
                assert_eq!(cert.steps_verified(), 2);
                assert_eq!(cert.backend(), "oxiz-lrat-kernel");
                assert_eq!(cert.formula_sha256().len(), 64);
            }
            other => panic!("expected Verified(ProofCert), got {other:?}"),
        }
    }

    #[test]
    fn rejects_tampered_resolvent_fail_closed_to_unknown() {
        let formula = sample_unsat_formula();
        // Tampered proof tries to jump straight from C0 and C1 to [] (dropping x2!)
        let tampered = ResolutionProof {
            steps: vec![ResolutionStep {
                left_idx: 0,
                right_idx: 1,
                pivot_var: 1,
                resolvent: Clause::empty(),
            }],
        };
        let telemetry = SmtTelemetry::new("oxiz-untrusted", 5, 1);
        assert!(matches!(
            kernel::verify_resolution_proof(&formula, &tampered, telemetry),
            SmtVerdict::Unknown(_)
        ));
    }

    #[test]
    fn rejects_empty_proof_wrong_pivot_oob_index_and_incomplete_derivation() {
        let formula = sample_unsat_formula();
        let tel = || SmtTelemetry::new("oxiz", 1, 0);

        // Unchecked empty proof on non-trivially unsat formula -> Unknown
        assert!(matches!(
            kernel::verify_certificate(&formula, &ResolutionProof { steps: vec![] }, tel()),
            SmtVerdict::Unknown(_)
        ));

        // Wrong pivot variable
        let bad_pivot = ResolutionProof {
            steps: vec![ResolutionStep {
                left_idx: 0,
                right_idx: 2,
                pivot_var: 1,
                resolvent: Clause::new(vec![Literal::neg(2)]),
            }],
        };
        assert!(matches!(
            kernel::verify_certificate(&formula, &bad_pivot, tel()),
            SmtVerdict::Unknown(_)
        ));

        // Out-of-bounds clause index
        let oob = ResolutionProof {
            steps: vec![ResolutionStep {
                left_idx: 0,
                right_idx: 99,
                pivot_var: 1,
                resolvent: Clause::empty(),
            }],
        };
        assert!(matches!(
            kernel::verify_certificate(&formula, &oob, tel()),
            SmtVerdict::Unknown(_)
        ));

        // Valid intermediate step that fails to reach empty clause
        let incomplete = ResolutionProof {
            steps: vec![ResolutionStep {
                left_idx: 0,
                right_idx: 1,
                pivot_var: 1,
                resolvent: Clause::new(vec![Literal::pos(2)]),
            }],
        };
        assert!(matches!(
            kernel::verify_certificate(&formula, &incomplete, tel()),
            SmtVerdict::Unknown(_)
        ));
    }

    #[test]
    fn formula_hash_distinguishes_clause_boundaries_with_length_prefixes() {
        // Both trivially UNSAT via empty clause, but differ in accompanying clause structure
        let f1 = CnfFormula::new(vec![
            Clause::new(vec![Literal::pos(1), Literal::pos(2)]),
            Clause::empty(),
        ]);
        let f2 = CnfFormula::new(vec![
            Clause::new(vec![Literal::pos(1)]),
            Clause::new(vec![Literal::pos(2)]),
            Clause::empty(),
        ]);
        let empty_proof = ResolutionProof { steps: vec![] };
        let tel = || SmtTelemetry::new("oxiz", 0, 0);

        let h1 = match kernel::verify_certificate(&f1, &empty_proof, tel()) {
            SmtVerdict::Verified(c) => c.formula_sha256().to_string(),
            other => panic!("expected Verified, got {other:?}"),
        };
        let h2 = match kernel::verify_certificate(&f2, &empty_proof, tel()) {
            SmtVerdict::Verified(c) => c.formula_sha256().to_string(),
            other => panic!("expected Verified, got {other:?}"),
        };
        assert_ne!(h1, h2);
    }
}
