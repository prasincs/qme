//! Fail-Closed Tier-1 SMT Proof-Checker Kernel (`crates/qme-smt`, `ADR-007`).
//!
//! Pure-Rust `oxiz` (`oxiz-sat` + `oxiz-solver` + `oxiz-core` `0.3.4`) is strictly
//! isolated behind the small trusted proof-checker kernel in [`kernel`].
//!
//! Unchecked solver `Unsat` verdicts are NEVER trusted. [`kernel::ProofCert`] and
//! [`kernel::ArithProofCert`] (alias [`kernel::FarkasCert`]) keep all fields strictly
//! private so ONLY [`kernel`] verifiers ([`kernel::verify_resolution_proof`],
//! [`kernel::verify_certificate`], [`kernel::verify_lrat_proof`], and
//! [`kernel::verify_farkas_certificate`]) can mint [`SmtVerdict::Verified`]. Any missing,
//! malformed, tampered, or unsound derivation downgrades fail-closed to
//! [`SmtVerdict::Unknown`] with an explicit rejection reason.

#![forbid(unsafe_code)]

pub mod arith;
pub mod kernel;
pub mod solver;

pub use arith::{
    ArithAtom, ArithOp, ChvatalCut, CounterexampleModel, FarkasObligationProof, FarkasProof,
    LinearConstraint, LinearExpr, RefinementVc,
};
pub use solver::{OXIZ_CRATE_VERSION, OxizSolver, RefinementSolver, SolverConfig, verify_cnf_model};

use serde::{Deserialize, Serialize};
use std::fmt;

/// Solver telemetry attached to SMT inspection & `Unknown` verdicts (for Proof-State Inspector).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SmtTelemetry {
    pub solver_backend: String,
    pub fuel_used: u64,
    pub trigger_matches: u64,
    /// Explicit fail-closed rejection reason when downgraded to [`SmtVerdict::Unknown`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rejection_reason: Option<String>,
}

impl SmtTelemetry {
    pub fn new(solver_backend: impl Into<String>, fuel_used: u64, trigger_matches: u64) -> Self {
        Self {
            solver_backend: solver_backend.into(),
            fuel_used,
            trigger_matches,
            rejection_reason: None,
        }
    }

    /// Attach an explicit fail-closed rejection reason to this telemetry record.
    pub fn with_rejection_reason(mut self, reason: impl Into<String>) -> Self {
        self.rejection_reason = Some(reason.into());
        self
    }

    /// Read the fail-closed rejection reason, if any.
    pub fn rejection_reason(&self) -> Option<&str> {
        self.rejection_reason.as_deref()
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

/// Single step in an untrusted LRAT (Linear Resolution Asymmetric Tautology) proof stream.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LratStep {
    /// Derive clause `clause` with assigned clause ID `id` via RUP hint chain `hints`.
    Add {
        id: u64,
        clause: Clause,
        hints: Vec<u64>,
    },
    /// Delete previously active clause IDs from the proof database.
    Delete { ids: Vec<u64> },
}

/// Untrusted candidate LRAT refutation proof emitted by `oxiz-sat` or another SAT solver.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LratProof {
    /// Optional prefix count of original clauses registered with IDs `1..=k`
    /// (needed when `oxiz-sat` detects early level-0 conflict on a prefix of the CNF).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub original_clause_count: Option<usize>,
    /// Optional SHA-256 commitment to the full [`CnfFormula`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_formula_sha256: Option<String>,
    /// Ordered LRAT addition and deletion steps.
    pub steps: Vec<LratStep>,
}

impl LratProof {
    /// Parse standard text-format LRAT proof lines emitted by `oxiz-sat 0.3.4`.
    pub fn parse_lrat_text(
        text: &str,
        original_clause_count: Option<usize>,
        expected_formula_sha256: Option<String>,
    ) -> Result<Self, String> {
        let mut steps = Vec::new();
        for (line_no, raw_line) in text.lines().enumerate() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('c') {
                continue;
            }
            let tokens: Vec<&str> = line.split_whitespace().collect();
            if tokens.len() < 3 {
                return Err(format!(
                    "LRAT line {}: malformed line (too few tokens): `{line}`",
                    line_no + 1
                ));
            }
            let first_id: u64 = tokens[0].parse().map_err(|e| {
                format!(
                    "LRAT line {}: invalid clause id `{}`: {e}",
                    line_no + 1,
                    tokens[0]
                )
            })?;

            if tokens[1] == "d" {
                let mut ids = Vec::new();
                let mut saw_zero = false;
                for &tok in &tokens[2..] {
                    let v: i64 = tok.parse().map_err(|e| {
                        format!(
                            "LRAT line {}: invalid deletion id `{tok}`: {e}",
                            line_no + 1
                        )
                    })?;
                    if v == 0 {
                        saw_zero = true;
                        break;
                    }
                    if v < 0 {
                        return Err(format!(
                            "LRAT line {}: negative deletion id `{v}`",
                            line_no + 1
                        ));
                    }
                    ids.push(v as u64);
                }
                if !saw_zero {
                    return Err(format!(
                        "LRAT line {}: deletion line missing terminating 0",
                        line_no + 1
                    ));
                }
                steps.push(LratStep::Delete { ids });
            } else {
                if first_id == 0 {
                    return Err(format!(
                        "LRAT line {}: addition clause id must be >= 1",
                        line_no + 1
                    ));
                }
                let mut idx = 1;
                let mut lits = Vec::new();
                let mut saw_lit_zero = false;
                while idx < tokens.len() {
                    let v: i32 = tokens[idx].parse().map_err(|e| {
                        format!(
                            "LRAT line {}: invalid literal `{}`: {e}",
                            line_no + 1,
                            tokens[idx]
                        )
                    })?;
                    idx += 1;
                    if v == 0 {
                        saw_lit_zero = true;
                        break;
                    }
                    if v == i32::MIN {
                        return Err(format!(
                            "LRAT line {}: literal i32::MIN out of range",
                            line_no + 1
                        ));
                    }
                    let lit = if v > 0 {
                        Literal::pos(v as u32)
                    } else {
                        Literal::neg(v.unsigned_abs())
                    };
                    lits.push(lit);
                }
                if !saw_lit_zero {
                    return Err(format!(
                        "LRAT line {}: addition line missing literal terminator 0",
                        line_no + 1
                    ));
                }

                let mut hints = Vec::new();
                let mut saw_hint_zero = false;
                while idx < tokens.len() {
                    let h: i64 = tokens[idx].parse().map_err(|e| {
                        format!(
                            "LRAT line {}: invalid hint `{}`: {e}",
                            line_no + 1,
                            tokens[idx]
                        )
                    })?;
                    idx += 1;
                    if h == 0 {
                        saw_hint_zero = true;
                        break;
                    }
                    if h < 0 {
                        return Err(format!(
                            "LRAT line {}: negative RAT hint `{h}` is not supported by pure RUP kernel",
                            line_no + 1
                        ));
                    }
                    hints.push(h as u64);
                }
                if !saw_hint_zero || idx != tokens.len() {
                    return Err(format!(
                        "LRAT line {}: addition line missing hint terminator 0 or has trailing tokens",
                        line_no + 1
                    ));
                }
                steps.push(LratStep::Add {
                    id: first_id,
                    clause: Clause::new(lits),
                    hints,
                });
            }
        }
        Ok(Self {
            original_clause_count,
            expected_formula_sha256,
            steps,
        })
    }
}

/// Result returned by the Tier-1 SMT kernel boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtVerdict {
    /// Mathematically verified `Unsat` proof certificate minted ONLY by [`kernel`].
    Verified(kernel::ProofCert),
    /// Independently verified satisfying counterexample model falsifying the obligation.
    Sat(CounterexampleModel),
    /// Legacy string-formatted counterexample variant preserved for compatibility.
    Counterexample(String),
    /// Fail-closed fallback whenever proof verification fails, is missing, or hits limits.
    Unknown(SmtTelemetry),
}

impl SmtVerdict {
    /// Returns `true` iff the verdict carries a kernel-verified [`kernel::ProofCert`].
    pub fn is_verified(&self) -> bool {
        matches!(self, Self::Verified(_))
    }

    /// Returns `true` iff the verdict is a verified `Sat` counterexample model.
    pub fn is_sat(&self) -> bool {
        matches!(self, Self::Sat(_) | Self::Counterexample(_))
    }

    /// Returns `true` iff the verdict failed closed to `Unknown`.
    pub fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown(_))
    }

    /// Borrow the verified [`kernel::ProofCert`] if present.
    pub fn cert(&self) -> Option<&kernel::ProofCert> {
        match self {
            Self::Verified(c) => Some(c),
            _ => None,
        }
    }

    /// Borrow the structured [`CounterexampleModel`] if present.
    pub fn counterexample_model(&self) -> Option<&CounterexampleModel> {
        match self {
            Self::Sat(m) => Some(m),
            _ => None,
        }
    }

    /// Borrow the [`SmtTelemetry`] attached to an [`SmtVerdict::Unknown`] downgrade.
    pub fn unknown_telemetry(&self) -> Option<&SmtTelemetry> {
        match self {
            Self::Unknown(t) => Some(t),
            _ => None,
        }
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
                assert_eq!(cert.kind(), kernel::ProofKind::Resolution);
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
        match kernel::verify_resolution_proof(&formula, &tampered, telemetry) {
            SmtVerdict::Unknown(t) => {
                assert!(t.rejection_reason().is_some());
            }
            other => panic!("expected Unknown, got {other:?}"),
        }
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
