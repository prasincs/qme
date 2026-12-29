//! Small trusted proof-checker kernel (`crates/qme-smt`, `ADR-007`).
//!
//! **TRUST BOUNDARY:** [`ProofCert`] and [`ArithProofCert`] (alias [`FarkasCert`])
//! keep ALL fields strictly private and intentionally do NOT implement `Deserialize`.
//! External code — including untrusted `oxiz-sat` / `oxiz-solver` adapters and
//! candidate proof synthesizers — CANNOT construct a certificate without passing
//! independent verification inside this module.
//!
//! Any missing, malformed, tampered, hash-mismatched, or overflow-prone proof
//! downgrades fail-closed to [`SmtVerdict::Unknown`] with an explicit rejection reason.

use crate::arith::{ArithAtom, FarkasProof, LinearConstraint, LinearExpr, RefinementVc};
use crate::{
    Clause, CnfFormula, Literal, LratProof, LratStep, ResolutionProof, SmtTelemetry, SmtVerdict,
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};

/// Kind of machine-checkable proof independently verified by [`crate::kernel`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofKind {
    /// Binary resolution refutation over CNF clauses.
    Resolution,
    /// LRAT (Linear Resolution Asymmetric Tautology / RUP hint chain) refutation over CNF.
    Lrat,
    /// Farkas-lemma (with optional Chvátal-Gomory cuts) refutation over Linear Integer Arithmetic.
    FarkasLia,
}

/// Kernel-verified proof certificate.
///
/// All fields are strictly private so external code (including untrusted solver adapters)
/// CANNOT fabricate a `ProofCert` without passing one of the kernel verifiers in this module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofCert {
    formula_sha256: String,
    steps_verified: usize,
    backend: String,
    kind: ProofKind,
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

    pub fn kind(&self) -> ProofKind {
        self.kind
    }
}

/// Kernel-verified Linear Integer Arithmetic (Farkas / Chvátal-Gomory) certificate.
///
/// All fields are strictly private; constructible ONLY via [`verify_farkas_cert`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArithProofCert {
    vc_sha256: String,
    obligations_verified: usize,
    terms_combined: usize,
    cuts_verified: usize,
    backend: String,
}

/// Alias for [`ArithProofCert`].
pub type FarkasCert = ArithProofCert;

impl ArithProofCert {
    pub fn vc_sha256(&self) -> &str {
        &self.vc_sha256
    }

    pub fn obligations_verified(&self) -> usize {
        self.obligations_verified
    }

    pub fn terms_combined(&self) -> usize {
        self.terms_combined
    }

    pub fn cuts_verified(&self) -> usize {
        self.cuts_verified
    }

    pub fn backend(&self) -> &str {
        &self.backend
    }

    /// Promote this verified arithmetic certificate into a unified [`ProofCert`].
    pub fn into_proof_cert(self) -> ProofCert {
        ProofCert {
            formula_sha256: self.vc_sha256,
            steps_verified: self.terms_combined + self.cuts_verified,
            backend: self.backend,
            kind: ProofKind::FarkasLia,
        }
    }
}

/// Explicit fail-closed helper: downgrades any unchecked solver `Unsat` verdict
/// (without a kernel-verified certificate) to [`SmtVerdict::Unknown`].
pub fn reject_unchecked_unsat(telemetry: SmtTelemetry, reason: impl Into<String>) -> SmtVerdict {
    SmtVerdict::Unknown(telemetry.with_rejection_reason(reason))
}

/// Compute canonical length-prefixed SHA-256 hash of a [`CnfFormula`].
pub fn hash_cnf_formula(formula: &CnfFormula) -> String {
    let canonical: Vec<Clause> = formula.clauses.iter().map(Clause::canonicalized).collect();
    hash_formula(&canonical)
}

/// Compute canonical length-prefixed SHA-256 hash of a [`RefinementVc`].
pub fn hash_refinement_vc(vc: &RefinementVc) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"QME-SMT-VC-v1");
    hash_str(&mut hasher, &vc.name);
    hasher.update((vc.assumptions.len() as u64).to_le_bytes());
    for atom in &vc.assumptions {
        hash_atom(&mut hasher, atom);
    }
    hasher.update((vc.goals.len() as u64).to_le_bytes());
    for atom in &vc.goals {
        hash_atom(&mut hasher, atom);
    }
    hex_digest(&hasher.finalize())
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
    let mut derived: Vec<Clause> = Vec::with_capacity(formula.clauses.len() + proof.steps.len());
    for clause in &formula.clauses {
        if clause.literals.iter().any(|l| l.var == 0) {
            return reject_unchecked_unsat(
                telemetry,
                "formula contains invalid 0-indexed variable literal",
            );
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
                kind: ProofKind::Resolution,
            });
        }
        return reject_unchecked_unsat(
            telemetry,
            "empty resolution proof rejected: formula contains no empty clause",
        );
    }

    for (step_idx, step) in proof.steps.iter().enumerate() {
        if step.pivot_var == 0 {
            return reject_unchecked_unsat(
                telemetry,
                format!("resolution step {step_idx}: invalid pivot_var 0"),
            );
        }
        if step.resolvent.literals.iter().any(|l| l.var == 0) {
            return reject_unchecked_unsat(
                telemetry,
                format!("resolution step {step_idx}: resolvent contains invalid variable 0"),
            );
        }
        let Some(left) = derived.get(step.left_idx) else {
            return reject_unchecked_unsat(
                telemetry,
                format!(
                    "resolution step {step_idx}: left_idx {} out of bounds (len={})",
                    step.left_idx,
                    derived.len()
                ),
            );
        };
        let Some(right) = derived.get(step.right_idx) else {
            return reject_unchecked_unsat(
                telemetry,
                format!(
                    "resolution step {step_idx}: right_idx {} out of bounds (len={})",
                    step.right_idx,
                    derived.len()
                ),
            );
        };

        let pos = Literal::pos(step.pivot_var);
        let neg = Literal::neg(step.pivot_var);

        let (left_piv, right_piv) = if left.contains(pos) && right.contains(neg) {
            (pos, neg)
        } else if left.contains(neg) && right.contains(pos) {
            (neg, pos)
        } else {
            return reject_unchecked_unsat(
                telemetry,
                format!(
                    "resolution step {step_idx}: parents {} and {} do not contain complementary pivot x{}",
                    step.left_idx, step.right_idx, step.pivot_var
                ),
            );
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
            return reject_unchecked_unsat(
                telemetry,
                format!("resolution step {step_idx}: claimed resolvent does not match parent resolution"),
            );
        }
        derived.push(expected);
    }

    // Must derive the empty clause `[]` as the final step.
    if !derived.last().is_some_and(Clause::is_empty) {
        return reject_unchecked_unsat(
            telemetry,
            "resolution proof incomplete: final derived clause is not empty",
        );
    }

    let formula_sha256 = hash_formula(&derived[..formula.clauses.len()]);
    SmtVerdict::Verified(ProofCert {
        formula_sha256,
        steps_verified: proof.steps.len(),
        backend: telemetry.solver_backend,
        kind: ProofKind::Resolution,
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

/// Verify a resolution certificate AND enforce that the formula matches `expected_formula_sha256`.
pub fn verify_certificate_with_hash(
    formula: &CnfFormula,
    proof: &ResolutionProof,
    expected_formula_sha256: &str,
    telemetry: SmtTelemetry,
) -> SmtVerdict {
    let computed = hash_cnf_formula(formula);
    if computed != expected_formula_sha256 {
        return reject_unchecked_unsat(
            telemetry,
            format!(
                "CNF formula SHA-256 mismatch: expected {expected_formula_sha256}, computed {computed}"
            ),
        );
    }
    verify_resolution_proof(formula, proof, telemetry)
}

/// Independently checks an LRAT (RUP hint-chain) refutation proof over a [`CnfFormula`].
///
/// Every addition step `<id> C 0 h_1 ... h_k 0` is verified by Reverse Unit Propagation:
/// assuming `~l` for every `l in C`, hints `h_1 .. h_{k-1}` MUST each become unit
/// (propagating a single unassigned literal) and `h_k` MUST become completely falsified.
/// Deleted clause IDs are removed from the active map and can never be cited again.
///
/// Returns [`SmtVerdict::Verified`] with [`ProofKind::Lrat`] ONLY when the empty clause `[]`
/// is validly derived; every error fails closed to [`SmtVerdict::Unknown`].
pub fn verify_lrat_proof(
    formula: &CnfFormula,
    proof: &LratProof,
    telemetry: SmtTelemetry,
) -> SmtVerdict {
    let mut canonical_original = Vec::with_capacity(formula.clauses.len());
    for clause in &formula.clauses {
        if clause.literals.iter().any(|l| l.var == 0) {
            return reject_unchecked_unsat(
                telemetry,
                "LRAT rejected: formula contains invalid 0-indexed variable",
            );
        }
        canonical_original.push(clause.canonicalized());
    }

    let formula_sha256 = hash_formula(&canonical_original);
    if let Some(expected) = &proof.expected_formula_sha256
        && expected != &formula_sha256
    {
        return reject_unchecked_unsat(
            telemetry,
            format!(
                "LRAT formula SHA-256 mismatch: proof claimed {expected}, computed {formula_sha256}"
            ),
        );
    }

    let prefix_len = proof
        .original_clause_count
        .unwrap_or(canonical_original.len());
    if prefix_len > canonical_original.len() {
        return reject_unchecked_unsat(
            telemetry,
            format!(
                "LRAT original_clause_count {prefix_len} exceeds formula clause count {}",
                canonical_original.len()
            ),
        );
    }

    // Load active original clauses numbered 1..=prefix_len.
    let mut active: BTreeMap<u64, Clause> = BTreeMap::new();
    let mut original_has_empty = false;
    for (idx, clause) in canonical_original.iter().take(prefix_len).enumerate() {
        if clause.is_empty() {
            original_has_empty = true;
        }
        active.insert((idx + 1) as u64, clause.clone());
    }
    let mut max_id = prefix_len as u64;

    if proof.steps.is_empty() {
        if original_has_empty {
            return SmtVerdict::Verified(ProofCert {
                formula_sha256,
                steps_verified: 0,
                backend: telemetry.solver_backend,
                kind: ProofKind::Lrat,
            });
        }
        return reject_unchecked_unsat(
            telemetry,
            "empty LRAT proof rejected: formula contains no empty clause",
        );
    }

    let mut add_steps_verified: usize = 0;
    let mut last_added_empty = false;

    for (step_idx, step) in proof.steps.iter().enumerate() {
        match step {
            LratStep::Delete { ids } => {
                for id in ids {
                    active.remove(id);
                }
            }
            LratStep::Add { id, clause, hints } => {
                if *id <= max_id {
                    return reject_unchecked_unsat(
                        telemetry,
                        format!(
                            "LRAT step {step_idx}: clause id {id} must strictly exceed max_id {max_id}"
                        ),
                    );
                }
                if clause.literals.iter().any(|l| l.var == 0) {
                    return reject_unchecked_unsat(
                        telemetry,
                        format!("LRAT step {step_idx}: derived clause contains invalid var 0"),
                    );
                }
                let canonical = clause.canonicalized();

                // Check RUP derivation of `canonical` using ONLY active clauses in `hints`.
                if let Err(reason) = check_rup_step(&active, &canonical, hints) {
                    return reject_unchecked_unsat(
                        telemetry,
                        format!("LRAT step {step_idx} (clause id {id}): {reason}"),
                    );
                }

                last_added_empty = canonical.is_empty();
                active.insert(*id, canonical);
                max_id = *id;
                add_steps_verified += 1;
            }
        }
    }

    if !last_added_empty {
        return reject_unchecked_unsat(
            telemetry,
            "LRAT proof incomplete: final added clause is not empty",
        );
    }

    SmtVerdict::Verified(ProofCert {
        formula_sha256,
        steps_verified: add_steps_verified,
        backend: telemetry.solver_backend,
        kind: ProofKind::Lrat,
    })
}

/// Core trusted RUP checker for a single LRAT addition line.
fn check_rup_step(
    active: &BTreeMap<u64, Clause>,
    clause: &Clause,
    hints: &[u64],
) -> Result<(), String> {
    // Assign the negation of every literal in `clause`.
    // Map var -> truth value assigned to positive literal `x_var`.
    let mut assignment: HashMap<u32, bool> = HashMap::with_capacity(clause.literals.len() + hints.len());
    for &lit in &clause.literals {
        let neg_val = lit.negated; // ~lit is true iff x_var == lit.negated
        if let Some(&prev) = assignment.get(&lit.var) {
            if prev != neg_val {
                // Clause contains both `x` and `~x` (non-empty tautology).
                return Ok(());
            }
        } else {
            assignment.insert(lit.var, neg_val);
        }
    }

    if hints.is_empty() {
        return Err("non-tautological LRAT clause has empty hint list".to_string());
    }

    for (h_idx, &hint_id) in hints.iter().enumerate() {
        if hint_id == 0 {
            return Err("LRAT hint id 0 is invalid".to_string());
        }
        let hint_clause = active.get(&hint_id).ok_or_else(|| {
            format!("LRAT hint clause id {hint_id} is missing or was previously deleted")
        })?;

        let mut unassigned_lit: Option<Literal> = None;
        let mut unassigned_count: usize = 0;

        for &lit in &hint_clause.literals {
            match assignment.get(&lit.var) {
                Some(&var_is_true) => {
                    let lit_is_true = if lit.negated { !var_is_true } else { var_is_true };
                    if lit_is_true {
                        return Err(format!(
                            "LRAT hint {hint_id} is already satisfied by {lit}, not unit/conflict"
                        ));
                    }
                }
                None => {
                    unassigned_lit = Some(lit);
                    unassigned_count += 1;
                    if unassigned_count > 1 {
                        return Err(format!(
                            "LRAT hint {hint_id} has multiple unassigned literals (not unit)"
                        ));
                    }
                }
            }
        }

        let is_last = h_idx + 1 == hints.len();
        if is_last {
            if unassigned_count != 0 {
                return Err(format!(
                    "final LRAT hint {hint_id} is not falsified ({unassigned_count} unassigned literal left)"
                ));
            }
        } else if unassigned_count != 1 {
            return Err(format!(
                "intermediate LRAT hint {hint_id} expected 1 unassigned literal, found {unassigned_count}"
            ));
        } else if let Some(unit_lit) = unassigned_lit {
            // Propagate unit literal to true.
            assignment.insert(unit_lit.var, !unit_lit.negated);
        }
    }

    Ok(())
}

/// Independently verify a Farkas-lemma (with optional Chvátal-Gomory integer rounding cuts)
/// certificate for a Core-QME [`RefinementVc`] using pure exact checked `i128` arithmetic.
///
/// Soundness invariant (~80 lines of trusted code, ZERO solver trust):
/// For every refutation obligation `C_0, ..., C_{m-1}` (`a_k . x <= b_k`):
/// 1. Every multiplier `c_k >= 0` (strictly non-negative).
/// 2. Every optional Chvátal-Gomory cut divides all variable coefficients exactly by `d > 0`
///    and applies exact integer floor `rhs.div_euclid(d)`.
/// 3. The final non-negative combination cancels every variable (`sum(c_k * a_{k,v}) == 0`)
///    and yields a strict contradiction (`sum(c_k * b_k) <= -1`).
/// 4. Any `i128` overflow, negative multiplier, hash mismatch, or remaining variable fails closed.
pub fn verify_farkas_cert(
    vc: &RefinementVc,
    proof: &FarkasProof,
    telemetry: SmtTelemetry,
) -> Result<ArithProofCert, SmtTelemetry> {
    let vc_sha256 = hash_refinement_vc(vc);
    if let Some(expected) = &proof.expected_vc_sha256
        && expected != &vc_sha256
    {
        return Err(telemetry.with_rejection_reason(format!(
            "RefinementVc SHA-256 mismatch: proof claimed {expected}, computed {vc_sha256}"
        )));
    }

    let obligations = match vc.obligations() {
        Ok(obls) if !obls.is_empty() => obls,
        Ok(_) => {
            return Err(
                telemetry.with_rejection_reason("RefinementVc has no goal obligations to verify")
            );
        }
        Err(reason) => return Err(telemetry.with_rejection_reason(reason)),
    };

    if proof.obligations.len() != obligations.len() {
        return Err(telemetry.with_rejection_reason(format!(
            "Farkas obligation count mismatch: expected {}, got {}",
            obligations.len(),
            proof.obligations.len()
        )));
    }

    let mut total_terms_combined: usize = 0;
    let mut total_cuts_verified: usize = 0;

    for (obl_idx, (base_constraints, obl_proof)) in
        obligations.iter().zip(&proof.obligations).enumerate()
    {
        let mut constraints = base_constraints.clone();

        for (cut_idx, cut) in obl_proof.cuts.iter().enumerate() {
            if cut.divisor <= 0 {
                return Err(telemetry.with_rejection_reason(format!(
                    "obligation {obl_idx} cut {cut_idx}: divisor {} must be positive",
                    cut.divisor
                )));
            }
            let (combined_coeffs, combined_rhs, active) =
                combine_linear_constraints(&constraints, &cut.multipliers).map_err(|reason| {
                    telemetry
                        .clone()
                        .with_rejection_reason(format!("obligation {obl_idx} cut {cut_idx}: {reason}"))
                })?;

            let mut cut_coeffs = BTreeMap::new();
            for (var, coeff) in combined_coeffs {
                if coeff % cut.divisor != 0 {
                    return Err(telemetry.with_rejection_reason(format!(
                        "obligation {obl_idx} cut {cut_idx}: coeff {coeff} of `{var}` not divisible by {}",
                        cut.divisor
                    )));
                }
                let q = coeff / cut.divisor;
                if q != 0 {
                    cut_coeffs.insert(var, q);
                }
            }
            let cut_rhs = combined_rhs.div_euclid(cut.divisor);
            constraints.push(LinearConstraint::from_parts(cut_coeffs, cut_rhs));
            total_terms_combined += active;
            total_cuts_verified += 1;
        }

        let (final_coeffs, final_rhs, active) =
            combine_linear_constraints(&constraints, &obl_proof.multipliers).map_err(|reason| {
                telemetry
                    .clone()
                    .with_rejection_reason(format!("obligation {obl_idx}: {reason}"))
            })?;

        if !final_coeffs.is_empty() {
            return Err(telemetry.with_rejection_reason(format!(
                "obligation {obl_idx}: Farkas combination did not cancel variables: {final_coeffs:?}"
            )));
        }
        if final_rhs >= 0 {
            return Err(telemetry.with_rejection_reason(format!(
                "obligation {obl_idx}: Farkas RHS {final_rhs} is not strictly negative (need <= -1)"
            )));
        }
        total_terms_combined += active;
    }

    Ok(ArithProofCert {
        vc_sha256,
        obligations_verified: obligations.len(),
        terms_combined: total_terms_combined,
        cuts_verified: total_cuts_verified,
        backend: telemetry.solver_backend,
    })
}

/// Verify a [`FarkasProof`] for a [`RefinementVc`] and return a unified [`SmtVerdict`].
pub fn verify_farkas_certificate(
    vc: &RefinementVc,
    proof: &FarkasProof,
    telemetry: SmtTelemetry,
) -> SmtVerdict {
    match verify_farkas_cert(vc, proof, telemetry) {
        Ok(arith_cert) => SmtVerdict::Verified(arith_cert.into_proof_cert()),
        Err(rejected_telemetry) => SmtVerdict::Unknown(rejected_telemetry),
    }
}

/// Checked non-negative linear combination of `LinearConstraint`s over `i128`.
fn combine_linear_constraints(
    constraints: &[LinearConstraint],
    multipliers: &[i128],
) -> Result<(BTreeMap<String, i128>, i128, usize), String> {
    if multipliers.len() != constraints.len() {
        return Err(format!(
            "multiplier count mismatch: expected {}, got {}",
            constraints.len(),
            multipliers.len()
        ));
    }

    let mut sum_coeffs: BTreeMap<String, i128> = BTreeMap::new();
    let mut sum_rhs: i128 = 0;
    let mut active_terms: usize = 0;

    for (idx, (constraint, &mult)) in constraints.iter().zip(multipliers).enumerate() {
        if mult < 0 {
            return Err(format!(
                "negative Farkas multiplier {mult} at constraint {idx} is unsound"
            ));
        }
        if mult == 0 {
            continue;
        }
        active_terms += 1;
        let scaled_rhs = mult
            .checked_mul(constraint.rhs())
            .ok_or_else(|| format!("i128 overflow scaling RHS at constraint {idx}"))?;
        sum_rhs = sum_rhs
            .checked_add(scaled_rhs)
            .ok_or_else(|| format!("i128 overflow summing RHS at constraint {idx}"))?;

        for (var, &coeff) in constraint.coeffs() {
            let scaled = mult
                .checked_mul(coeff)
                .ok_or_else(|| format!("i128 overflow scaling `{var}` at constraint {idx}"))?;
            let entry = sum_coeffs.entry(var.clone()).or_insert(0);
            *entry = entry
                .checked_add(scaled)
                .ok_or_else(|| format!("i128 overflow summing `{var}` at constraint {idx}"))?;
        }
    }

    sum_coeffs.retain(|_, c| *c != 0);
    Ok((sum_coeffs, sum_rhs, active_terms))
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
    hex_digest(&hasher.finalize())
}

fn hash_str(hasher: &mut Sha256, s: &str) {
    hasher.update((s.len() as u64).to_le_bytes());
    hasher.update(s.as_bytes());
}

fn hash_linear_expr(hasher: &mut Sha256, expr: &LinearExpr) {
    let nonzero: Vec<(&String, &i128)> = expr.coeffs.iter().filter(|(_, c)| **c != 0).collect();
    hasher.update((nonzero.len() as u64).to_le_bytes());
    for (var, coeff) in nonzero {
        hash_str(hasher, var);
        hasher.update(coeff.to_le_bytes());
    }
    hasher.update(expr.constant.to_le_bytes());
}

fn hash_atom(hasher: &mut Sha256, atom: &ArithAtom) {
    hasher.update([atom.op.discriminant()]);
    hash_linear_expr(hasher, &atom.lhs);
    hash_linear_expr(hasher, &atom.rhs);
}

fn hex_digest(digest: &[u8]) -> String {
    let mut hex = String::with_capacity(digest.len() * 2);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}
