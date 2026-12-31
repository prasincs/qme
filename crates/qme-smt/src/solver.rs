//! Untrusted Tier-1 SMT solver adapters (`oxiz-sat` & `oxiz-solver` 0.3.4) and
//! candidate Farkas certificate synthesis (`ADR-007`).
//!
//! **TRUST BOUNDARY:** This module is strictly OUTSIDE [`crate::kernel`]. It CANNOT
//! construct [`crate::kernel::ProofCert`] or [`crate::kernel::ArithProofCert`].
//! Every `Unsat` result returned by `oxiz-sat` or `oxiz-solver` MUST be backed by a
//! machine-checkable certificate (LRAT or Farkas/Chvátal-Gomory) verified independently
//! by [`crate::kernel`], or it is downgraded fail-closed to [`SmtVerdict::Unknown`].
//! Every `Sat` result is likewise independently evaluated against the original formula/VC.

use crate::arith::{
    ChvatalCut, CounterexampleModel, FarkasObligationProof, FarkasProof, LinearConstraint,
    RefinementVc,
};
use crate::kernel;
use crate::{Clause, CnfFormula, LratProof, ResolutionProof, SmtTelemetry, SmtVerdict};
use oxiz_core::ast::{TermId, TermKind, TermManager};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

/// Exact pure-Rust `oxiz` crate version wired into `qme-smt`.
pub const OXIZ_CRATE_VERSION: &str = "0.3.4";

static LRAT_FILE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Abstract Tier-1 refinement solver interface (`ADR-007`).
pub trait RefinementSolver {
    fn backend_name(&self) -> &str;
    fn solve_cnf(&self, formula: &CnfFormula) -> SmtVerdict;
    fn solve_vc(&self, vc: &RefinementVc) -> SmtVerdict;
}

/// Configuration for [`OxizSolver`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SolverConfig {
    /// Maximum SAT conflicts per check (fuel budget).
    pub max_conflicts: Option<u64>,
    /// Optional timeout in milliseconds per LIA check.
    pub timeout_ms: Option<u64>,
    /// Whether to extract and kernel-verify certificates on `Unsat`.
    ///
    /// Defaults to `true`. Setting this to `false` exercises the fail-closed
    /// trust boundary: any solver `Unsat` without a kernel-verified certificate
    /// MUST downgrade to [`SmtVerdict::Unknown`].
    pub extract_certificates: bool,
    /// Maximum working-set rows for untrusted Fourier-Motzkin Farkas synthesis.
    pub max_farkas_rows: usize,
}

impl Default for SolverConfig {
    fn default() -> Self {
        Self {
            max_conflicts: Some(100_000),
            timeout_ms: Some(5_000),
            extract_certificates: true,
            max_farkas_rows: 512,
        }
    }
}

/// Pure-Rust `oxiz` 0.3.4 solver adapter strictly isolated behind [`crate::kernel`].
#[derive(Debug, Clone)]
pub struct OxizSolver {
    config: SolverConfig,
}

impl Default for OxizSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl OxizSolver {
    /// Create a default pure-Rust `oxiz` 0.3.4 solver with full certificate verification enabled.
    pub fn new() -> Self {
        Self {
            config: SolverConfig::default(),
        }
    }

    /// Create an `oxiz` solver with custom limits/configuration.
    pub fn with_config(config: SolverConfig) -> Self {
        Self { config }
    }

    /// Create an `oxiz` solver with certificate extraction disabled — used to verify
    /// that unchecked `Unsat` results ALWAYS fail closed to [`SmtVerdict::Unknown`].
    pub fn without_certificates() -> Self {
        Self {
            config: SolverConfig {
                extract_certificates: false,
                ..SolverConfig::default()
            },
        }
    }

    /// Access the solver configuration.
    pub fn config(&self) -> &SolverConfig {
        &self.config
    }

    /// Solve a propositional CNF formula using `oxiz-sat 0.3.4` with online LRAT proof
    /// extraction, independently verified by [`kernel::verify_lrat_proof`].
    pub fn solve_cnf(&self, formula: &CnfFormula) -> SmtVerdict {
        let backend = format!("oxiz-sat-{OXIZ_CRATE_VERSION}+lrat-kernel");
        let base_tel = || SmtTelemetry::new(&backend, 0, 0);

        // Validate 1-indexed DIMACS variable bounds before touching solver.
        let mut max_var: u32 = 0;
        for clause in &formula.clauses {
            for lit in &clause.literals {
                if lit.var == 0 {
                    return kernel::reject_unchecked_unsat(
                        base_tel(),
                        "invalid 0-indexed variable in CNF formula",
                    );
                }
                if lit.var > i32::MAX as u32 {
                    return kernel::reject_unchecked_unsat(
                        base_tel(),
                        format!("CNF variable {} exceeds DIMACS i32::MAX", lit.var),
                    );
                }
                max_var = max_var.max(lit.var);
            }
        }

        // Empty CNF is trivially satisfiable with empty model.
        if formula.clauses.is_empty() {
            return SmtVerdict::Sat(CounterexampleModel::Boolean(BTreeMap::new()));
        }

        // If the formula already contains an empty clause `[]`, verify directly via kernel.
        if formula.clauses.iter().any(Clause::is_empty) {
            return kernel::verify_resolution_proof(
                formula,
                &ResolutionProof { steps: Vec::new() },
                SmtTelemetry::new(&backend, 0, 0),
            );
        }

        let mut sat = oxiz_sat::Solver::new();
        if let Some(limit) = self.config.max_conflicts {
            sat.set_max_conflicts(Some(limit));
        }

        let temp_lrat = if self.config.extract_certificates {
            match TempLratFile::new() {
                Ok(tf) => {
                    if let Err(err) = sat.enable_lrat_proof(&tf.path) {
                        return kernel::reject_unchecked_unsat(
                            base_tel(),
                            format!("failed to enable oxiz-sat LRAT proof tracing: {err}"),
                        );
                    }
                    Some(tf)
                }
                Err(err) => {
                    return kernel::reject_unchecked_unsat(
                        base_tel(),
                        format!("failed to allocate temporary LRAT trace path: {err}"),
                    );
                }
            }
        } else {
            None
        };

        let mut added_clauses: usize = 0;
        let mut dimacs_buf = Vec::new();
        for clause in &formula.clauses {
            dimacs_buf.clear();
            for lit in &clause.literals {
                let v = lit.var as i32;
                dimacs_buf.push(if lit.negated { -v } else { v });
            }
            added_clauses += 1;
            if !sat.add_clause_dimacs(&dimacs_buf) {
                // Early level-0 UNSAT detected on prefix 1..=added_clauses;
                // oxiz-sat has finalized its LRAT stream on this prefix.
                break;
            }
        }

        let result = sat.solve();
        sat.disable_lrat_proof();

        let stats = sat.stats();
        let fuel = stats.conflicts.saturating_add(stats.decisions);
        let telemetry = SmtTelemetry::new(&backend, fuel, stats.propagations);

        match result {
            oxiz_sat::SolverResult::Sat => {
                let mut assignment = BTreeMap::new();
                for v in 1..=max_var {
                    let val = matches!(
                        sat.model_value(oxiz_sat::Var::new(v - 1)),
                        oxiz_sat::LBool::True
                    );
                    assignment.insert(v, val);
                }
                // Independently verify every clause of the original CNF against the model.
                if verify_cnf_model(formula, &assignment) {
                    SmtVerdict::Sat(CounterexampleModel::Boolean(assignment))
                } else {
                    kernel::reject_unchecked_unsat(
                        telemetry,
                        "oxiz-sat returned SAT but extracted model failed independent clause check",
                    )
                }
            }
            oxiz_sat::SolverResult::Unknown => {
                SmtVerdict::Unknown(telemetry.with_rejection_reason("oxiz-sat returned Unknown"))
            }
            oxiz_sat::SolverResult::Unsat => {
                let Some(tf) = temp_lrat else {
                    return kernel::reject_unchecked_unsat(
                        telemetry,
                        "unchecked oxiz-sat Unsat rejected: certificate extraction disabled",
                    );
                };
                let lrat_text = match fs::read_to_string(&tf.path) {
                    Ok(s) => s,
                    Err(err) => {
                        return kernel::reject_unchecked_unsat(
                            telemetry,
                            format!("unchecked oxiz-sat Unsat rejected: failed reading LRAT proof: {err}"),
                        );
                    }
                };
                let expected_hash = kernel::hash_cnf_formula(formula);
                let lrat_proof = match LratProof::parse_lrat_text(
                    &lrat_text,
                    Some(added_clauses),
                    Some(expected_hash),
                ) {
                    Ok(p) => p,
                    Err(err) => {
                        return kernel::reject_unchecked_unsat(
                            telemetry,
                            format!("unchecked oxiz-sat Unsat rejected: malformed LRAT proof: {err}"),
                        );
                    }
                };
                kernel::verify_lrat_proof(formula, &lrat_proof, telemetry)
            }
        }
    }

    /// Solve a Core-QME Linear Integer Arithmetic [`RefinementVc`] using `oxiz-solver 0.3.4`
    /// (`QF_LIA`), backed by independent Farkas/Chvátal-Gomory verification in [`crate::kernel`].
    ///
    /// - If ANY obligation is satisfiable and `oxiz-solver`'s concrete integer model passes
    ///   independent evaluation via [`RefinementVc::is_counterexample`], returns
    ///   [`SmtVerdict::Sat`].
    /// - If ALL obligations are `Unsat` under `oxiz-solver`, synthesizes a candidate
    ///   [`FarkasProof`] and passes it to [`kernel::verify_farkas_certificate`].
    /// - NEVER trusts an unverified `oxiz-solver` `Unsat`: any missing/failed/invalid
    ///   certificate downgrades fail-closed to [`SmtVerdict::Unknown`].
    pub fn solve_vc(&self, vc: &RefinementVc) -> SmtVerdict {
        // `oxiz` is untrusted and computes over machine-word rationals: constants near
        // `i64::MAX` make it panic on internal overflow. A solver crash is not a proof, so it
        // downgrades fail-closed to `Unknown` instead of taking the checker down with it.
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.solve_vc_inner(vc))) {
            Ok(verdict) => verdict,
            Err(_) => kernel::reject_unchecked_unsat(
                SmtTelemetry::new(format!("oxiz-solver-{OXIZ_CRATE_VERSION}+farkas-kernel"), 0, 0),
                "untrusted solver panicked (internal arithmetic overflow); no certificate",
            ),
        }
    }

    fn solve_vc_inner(&self, vc: &RefinementVc) -> SmtVerdict {
        let backend = format!("oxiz-solver-{OXIZ_CRATE_VERSION}+farkas-kernel");
        let obligations = match vc.obligations() {
            Ok(obls) if !obls.is_empty() => obls,
            Ok(_) => {
                return kernel::reject_unchecked_unsat(
                    SmtTelemetry::new(&backend, 0, 0),
                    "RefinementVc has no goal obligations to check",
                );
            }
            Err(err) => {
                return kernel::reject_unchecked_unsat(SmtTelemetry::new(&backend, 0, 0), err);
            }
        };

        let all_vars: BTreeSet<String> = vc.variables();
        let mut total_fuel: u64 = 0;
        let mut total_triggers: u64 = 0;
        let mut obl_proofs = Vec::with_capacity(obligations.len());

        for (obl_idx, constraints) in obligations.iter().enumerate() {
            let mut solver = oxiz_solver::Solver::new();
            solver.set_logic("QF_LIA");
            if let Some(limit) = self.config.max_conflicts {
                solver.set_conflict_limit(limit);
            }
            if let Some(ms) = self.config.timeout_ms {
                solver.set_timeout(Duration::from_millis(ms));
            }

            let mut tm = TermManager::new();
            let mut var_terms: BTreeMap<String, TermId> = BTreeMap::new();
            for var in &all_vars {
                let tid = tm.mk_var(var, tm.sorts.int_sort);
                var_terms.insert(var.clone(), tid);
            }

            for constraint in constraints {
                let term = encode_linear_constraint(constraint, &var_terms, &mut tm);
                solver.assert(term, &mut tm);
            }

            let verdict = solver.check(&mut tm);
            let stats = solver.stats();
            total_fuel = total_fuel
                .saturating_add(stats.conflicts)
                .saturating_add(stats.decisions);
            total_triggers = total_triggers.saturating_add(stats.propagations);

            match verdict {
                oxiz_solver::SolverResult::Sat => {
                    let telemetry = SmtTelemetry::new(&backend, total_fuel, total_triggers);
                    let Some(model) = solver.model() else {
                        return kernel::reject_unchecked_unsat(
                            telemetry,
                            format!(
                                "oxiz-solver returned SAT on obligation {obl_idx} without a model"
                            ),
                        );
                    };
                    let assignment = match extract_int_model(model, &var_terms, &mut tm) {
                        Ok(a) => a,
                        Err(err) => {
                            return kernel::reject_unchecked_unsat(
                                telemetry,
                                format!("failed extracting oxiz-solver SAT model: {err}"),
                            );
                        }
                    };
                    if vc.is_counterexample(&assignment) {
                        return SmtVerdict::Sat(CounterexampleModel::Integer(assignment));
                    }
                    return kernel::reject_unchecked_unsat(
                        telemetry,
                        format!(
                            "oxiz-solver SAT model ({assignment:?}) failed independent RefinementVc evaluation"
                        ),
                    );
                }
                oxiz_solver::SolverResult::Unknown => {
                    return SmtVerdict::Unknown(
                        SmtTelemetry::new(&backend, total_fuel, total_triggers)
                            .with_rejection_reason(format!(
                                "oxiz-solver returned Unknown on obligation {obl_idx}"
                            )),
                    );
                }
                oxiz_solver::SolverResult::Unsat => {
                    if !self.config.extract_certificates {
                        return kernel::reject_unchecked_unsat(
                            SmtTelemetry::new(&backend, total_fuel, total_triggers),
                            format!(
                                "unchecked oxiz-solver Unsat on obligation {obl_idx} rejected: certificate extraction disabled"
                            ),
                        );
                    }
                    let Some(obl_proof) =
                        synthesize_farkas_obligation(constraints, self.config.max_farkas_rows)
                    else {
                        return kernel::reject_unchecked_unsat(
                            SmtTelemetry::new(&backend, total_fuel, total_triggers),
                            format!(
                                "unchecked oxiz-solver Unsat on obligation {obl_idx} rejected: unable to synthesize verifiable Farkas certificate"
                            ),
                        );
                    };
                    obl_proofs.push(obl_proof);
                }
            }
        }

        let telemetry = SmtTelemetry::new(&backend, total_fuel, total_triggers);
        let proof = FarkasProof {
            expected_vc_sha256: Some(kernel::hash_refinement_vc(vc)),
            obligations: obl_proofs,
        };
        kernel::verify_farkas_certificate(vc, &proof, telemetry)
    }

    /// Synthesize a candidate [`FarkasProof`] for a [`RefinementVc`] without running
    /// kernel verification (useful for inspecting or adversarially tampering with certificates
    /// before passing them to [`kernel::verify_farkas_certificate`]).
    pub fn synthesize_farkas_proof(&self, vc: &RefinementVc) -> Option<FarkasProof> {
        let obligations = vc.obligations().ok()?;
        if obligations.is_empty() {
            return None;
        }
        let mut obl_proofs = Vec::with_capacity(obligations.len());
        for constraints in &obligations {
            obl_proofs.push(synthesize_farkas_obligation(
                constraints,
                self.config.max_farkas_rows,
            )?);
        }
        Some(FarkasProof {
            expected_vc_sha256: Some(kernel::hash_refinement_vc(vc)),
            obligations: obl_proofs,
        })
    }
}

impl RefinementSolver for OxizSolver {
    fn backend_name(&self) -> &str {
        "oxiz-0.3.4"
    }

    fn solve_cnf(&self, formula: &CnfFormula) -> SmtVerdict {
        OxizSolver::solve_cnf(self, formula)
    }

    fn solve_vc(&self, vc: &RefinementVc) -> SmtVerdict {
        OxizSolver::solve_vc(self, vc)
    }
}

/// Independently evaluate a Boolean assignment against every clause in a CNF formula.
pub fn verify_cnf_model(formula: &CnfFormula, assignment: &BTreeMap<u32, bool>) -> bool {
    formula.clauses.iter().all(|clause| {
        clause.literals.iter().any(|lit| {
            let var_val = assignment.get(&lit.var).copied().unwrap_or(false);
            if lit.negated { !var_val } else { var_val }
        })
    })
}

/// Encode `sum(a_v * x_v) <= rhs` into `oxiz-core` terms.
fn encode_linear_constraint(
    constraint: &LinearConstraint,
    var_terms: &BTreeMap<String, TermId>,
    tm: &mut TermManager,
) -> TermId {
    let mut summands: Vec<TermId> = Vec::with_capacity(constraint.coeffs().len());
    for (var, &coeff) in constraint.coeffs() {
        if coeff == 0 {
            continue;
        }
        let v_tid = var_terms[var];
        let term = match coeff {
            1 => v_tid,
            -1 => tm.mk_neg(v_tid),
            c => {
                let c_tid = tm.mk_int(c);
                tm.mk_mul([c_tid, v_tid])
            }
        };
        summands.push(term);
    }

    let lhs = match summands.len() {
        0 => tm.mk_int(0_i128),
        1 => summands[0],
        _ => tm.mk_add(summands),
    };
    let rhs = tm.mk_int(constraint.rhs());
    tm.mk_le(lhs, rhs)
}

/// Extract concrete `i128` values for all VC variables from an `oxiz-solver` model.
fn extract_int_model(
    model: &oxiz_solver::Model,
    var_terms: &BTreeMap<String, TermId>,
    tm: &mut TermManager,
) -> Result<BTreeMap<String, i128>, String> {
    let mut out = BTreeMap::new();
    for (name, &tid) in var_terms {
        let evaluated = model.eval(tid, tm);
        let value = term_to_i128(evaluated, tm)?;
        out.insert(name.clone(), value);
    }
    Ok(out)
}

fn term_to_i128(tid: TermId, tm: &TermManager) -> Result<i128, String> {
    let Some(term) = tm.get(tid) else {
        return Ok(0);
    };
    match &term.kind {
        TermKind::IntConst(bi) => {
            i128::try_from(bi).map_err(|_| format!("integer model value `{bi}` exceeds i128"))
        }
        TermKind::Neg(inner) => {
            let v = term_to_i128(*inner, tm)?;
            v.checked_neg()
                .ok_or_else(|| "i128 overflow negating model value".to_string())
        }
        // Unconstrained variable evaluated back to itself -> pick canonical 0.
        TermKind::Var(_) => Ok(0),
        other => Err(format!("unexpected non-integer model term {other:?}")),
    }
}

/// RAII temporary file guard for `oxiz-sat` LRAT trace output.
struct TempLratFile {
    path: PathBuf,
}

impl TempLratFile {
    fn new() -> std::io::Result<Self> {
        let pid = std::process::id();
        let seq = LRAT_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("qme_smt_lrat_{pid}_{seq}.lrat"));
        Ok(Self { path })
    }
}

impl Drop for TempLratFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

// ---------------------------------------------------------------------------
// Untrusted Farkas / Chvátal-Gomory Certificate Synthesizer
// ---------------------------------------------------------------------------
// Note: This synthesizer is strictly UNTRUSTED. Its output ALWAYS goes through
// `crate::kernel::verify_farkas_certificate` before any `ProofCert` is minted.

#[derive(Debug, Clone)]
struct FmRow {
    coeffs: Vec<i128>,
    rhs: i128,
    provenance: Vec<i128>,
}

fn synthesize_farkas_obligation(
    base_constraints: &[LinearConstraint],
    max_rows: usize,
) -> Option<FarkasObligationProof> {
    if base_constraints.is_empty() {
        return None;
    }

    // Collect deterministic variable indexing.
    let mut var_set = BTreeSet::new();
    for c in base_constraints {
        for (v, &coeff) in c.coeffs() {
            if coeff != 0 {
                var_set.insert(v.clone());
            }
        }
    }
    let vars: Vec<String> = var_set.into_iter().collect();

    let mut active_constraints = base_constraints.to_vec();
    let mut cuts: Vec<ChvatalCut> = Vec::new();

    // Up to 4 Chvátal-Gomory integer-rounding rounds if pure rational Farkas is insufficient.
    for _round in 0..=4 {
        let (rows, found) = run_fourier_motzkin(&active_constraints, &vars, max_rows);
        if let Some(multipliers) = found {
            return Some(FarkasObligationProof { cuts, multipliers });
        }

        // Look for an integer-tightenable derived row where gcd(coeffs) = g > 1 and rhs % g != 0.
        let mut added_cut = false;
        for row in rows {
            let g = gcd_slice(&row.coeffs);
            if g > 1 && row.rhs.rem_euclid(g) != 0 {
                let mut cut_coeffs = BTreeMap::new();
                for (idx, &c) in row.coeffs.iter().enumerate() {
                    if c != 0 {
                        cut_coeffs.insert(vars[idx].clone(), c / g);
                    }
                }
                let cut_rhs = row.rhs.div_euclid(g);
                cuts.push(ChvatalCut {
                    multipliers: row.provenance,
                    divisor: g,
                });
                active_constraints.push(LinearConstraint::from_parts(cut_coeffs, cut_rhs));
                added_cut = true;
                break;
            }
        }
        if !added_cut {
            break;
        }
    }

    None
}

/// Fourier-Motzkin variable elimination with exact non-negative provenance tracking.
///
/// Returns `(surviving_rows, Some(farkas_multipliers))` as soon as `0 <= -1` is derived.
fn run_fourier_motzkin(
    constraints: &[LinearConstraint],
    vars: &[String],
    max_rows: usize,
) -> (Vec<FmRow>, Option<Vec<i128>>) {
    let m = constraints.len();
    let n = vars.len();
    let var_idx: BTreeMap<&str, usize> = vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.as_str(), i))
        .collect();

    let mut rows: Vec<FmRow> = Vec::with_capacity(m);
    for (k, c) in constraints.iter().enumerate() {
        let mut coeffs = vec![0_i128; n];
        for (v, &a) in c.coeffs() {
            if let Some(&idx) = var_idx.get(v.as_str()) {
                coeffs[idx] = a;
            }
        }
        let mut provenance = vec![0_i128; m];
        provenance[k] = 1;
        if coeffs.iter().all(|&a| a == 0) {
            if c.rhs() <= -1 {
                return (rows, Some(provenance));
            }
            // Drop tautology `0 <= rhs` (rhs >= 0).
            continue;
        }
        rows.push(FmRow {
            coeffs,
            rhs: c.rhs(),
            provenance,
        });
    }

    // Also preserve snapshot of initial + intermediate rows for potential CG cuts.
    let mut cg_candidates: Vec<FmRow> = rows.clone();
    let mut eliminated = vec![false; n];

    for _ in 0..n {
        // Choose uneliminated variable minimizing `pos_count * neg_count`.
        let mut best_var: Option<(usize, usize)> = None;
        for (v, &is_elim) in eliminated.iter().enumerate() {
            if is_elim {
                continue;
            }
            let pos = rows.iter().filter(|r| r.coeffs[v] > 0).count();
            let neg = rows.iter().filter(|r| r.coeffs[v] < 0).count();
            let cost = pos.saturating_mul(neg);
            if best_var.is_none_or(|(_, best_cost)| cost < best_cost) {
                best_var = Some((v, cost));
            }
        }
        let Some((v, _)) = best_var else {
            break;
        };
        eliminated[v] = true;

        let mut next_rows: Vec<FmRow> = Vec::new();
        let mut pos_rows: Vec<&FmRow> = Vec::new();
        let mut neg_rows: Vec<&FmRow> = Vec::new();

        for r in &rows {
            if r.coeffs[v] > 0 {
                pos_rows.push(r);
            } else if r.coeffs[v] < 0 {
                neg_rows.push(r);
            } else {
                next_rows.push(r.clone());
            }
        }

        for p_row in &pos_rows {
            for n_row in &neg_rows {
                let p = p_row.coeffs[v]; // > 0
                let q = -n_row.coeffs[v]; // > 0
                let g = gcd_i128(p, q);
                let alpha = q / g;
                let beta = p / g;

                let Some(mut combined) = combine_fm_rows(p_row, alpha, n_row, beta) else {
                    continue;
                };
                normalize_fm_row(&mut combined);

                if combined.coeffs.iter().all(|&a| a == 0) {
                    if combined.rhs <= -1 {
                        return (cg_candidates, Some(combined.provenance));
                    }
                    // Tautology `0 <= >=0` — discard.
                    continue;
                }
                next_rows.push(combined);
                if next_rows.len() > max_rows * 2 {
                    break;
                }
            }
            if next_rows.len() > max_rows * 2 {
                break;
            }
        }

        rows = deduplicate_fm_rows(next_rows, max_rows);
        if cg_candidates.len() < max_rows {
            for r in &rows {
                if cg_candidates.len() >= max_rows {
                    break;
                }
                cg_candidates.push(r.clone());
            }
        }
        if rows.is_empty() {
            break;
        }
    }

    (cg_candidates, None)
}

fn combine_fm_rows(a: &FmRow, alpha: i128, b: &FmRow, beta: i128) -> Option<FmRow> {
    let mut coeffs = Vec::with_capacity(a.coeffs.len());
    for (&ca, &cb) in a.coeffs.iter().zip(&b.coeffs) {
        let term = alpha.checked_mul(ca)?.checked_add(beta.checked_mul(cb)?)?;
        coeffs.push(term);
    }
    let rhs = alpha
        .checked_mul(a.rhs)?
        .checked_add(beta.checked_mul(b.rhs)?)?;
    let mut provenance = Vec::with_capacity(a.provenance.len());
    for (&pa, &pb) in a.provenance.iter().zip(&b.provenance) {
        let term = alpha.checked_mul(pa)?.checked_add(beta.checked_mul(pb)?)?;
        provenance.push(term);
    }
    Some(FmRow {
        coeffs,
        rhs,
        provenance,
    })
}

/// Divide `(coeffs, rhs, provenance)` by `gcd(provenance)` when `> 1` — mathematically
/// guaranteed to divide `coeffs` and `rhs` evenly while keeping multipliers minimal.
fn normalize_fm_row(row: &mut FmRow) {
    let g = gcd_slice(&row.provenance);
    if g > 1 {
        for c in &mut row.coeffs {
            *c /= g;
        }
        row.rhs /= g;
        for p in &mut row.provenance {
            *p /= g;
        }
    }
}

/// Keep the tightest (smallest `rhs`) row for each distinct normalized coefficient vector.
fn deduplicate_fm_rows(rows: Vec<FmRow>, max_rows: usize) -> Vec<FmRow> {
    let mut best: BTreeMap<Vec<i128>, FmRow> = BTreeMap::new();
    for row in rows {
        match best.get(&row.coeffs) {
            Some(existing) if existing.rhs <= row.rhs => {}
            _ => {
                best.insert(row.coeffs.clone(), row);
            }
        }
    }
    let mut out: Vec<FmRow> = best.into_values().collect();
    if out.len() > max_rows {
        out.sort_by_key(|r| r.coeffs.iter().filter(|&&c| c != 0).count());
        out.truncate(max_rows);
    }
    out
}

fn gcd_i128(a: i128, b: i128) -> i128 {
    let mut x = a.unsigned_abs();
    let mut y = b.unsigned_abs();
    while y != 0 {
        let r = x % y;
        x = y;
        y = r;
    }
    i128::try_from(x).unwrap_or(1)
}

fn gcd_slice(vals: &[i128]) -> i128 {
    let mut g: i128 = 0;
    for &v in vals {
        if v != 0 {
            g = if g == 0 {
                i128::try_from(v.unsigned_abs()).unwrap_or(1)
            } else {
                gcd_i128(g, v)
            };
            if g == 1 {
                return 1;
            }
        }
    }
    g
}
