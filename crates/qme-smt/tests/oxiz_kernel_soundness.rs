//! Comprehensive soundness, `oxiz 0.3.4` integration, counterexample extraction,
//! and adversarial fail-closed tests for `qme-smt` (`ADR-007`).

use qme_smt::kernel::{self, ProofKind};
use qme_smt::{
    ArithAtom, ChvatalCut, Clause, CnfFormula, CounterexampleModel, FarkasObligationProof,
    FarkasProof, LinearExpr, Literal, LratProof, LratStep, OXIZ_CRATE_VERSION, OxizSolver,
    RefinementSolver, RefinementVc, ResolutionProof, ResolutionStep, SmtTelemetry, SmtVerdict,
    verify_cnf_model,
};

/// Build the Pigeonhole Principle CNF `PHP(pigeons, holes)`:
/// `pigeons` pigeons placed into `holes` holes.
/// UNSAT iff `pigeons > holes`; SAT iff `pigeons <= holes`.
fn pigeonhole_cnf(pigeons: u32, holes: u32) -> CnfFormula {
    let var = |p: u32, h: u32| -> u32 { p * holes + h + 1 };
    let mut clauses = Vec::new();

    // Every pigeon must occupy at least one hole.
    for p in 0..pigeons {
        let lits: Vec<Literal> = (0..holes).map(|h| Literal::pos(var(p, h))).collect();
        clauses.push(Clause::new(lits));
    }

    // No hole can hold two distinct pigeons.
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                clauses.push(Clause::new(vec![
                    Literal::neg(var(p1, h)),
                    Literal::neg(var(p2, h)),
                ]));
            }
        }
    }

    CnfFormula::new(clauses)
}

// ---------------------------------------------------------------------------
// 1. Real oxiz-sat 0.3.4 Propositional CNF + LRAT Kernel Verification
// ---------------------------------------------------------------------------

#[test]
fn oxiz_sat_unit_chain_unsat_emits_verified_lrat_proof_cert() {
    let solver = OxizSolver::new();
    let formula = CnfFormula::new(vec![
        Clause::new(vec![Literal::pos(1)]),
        Clause::new(vec![Literal::neg(1), Literal::pos(2)]),
        Clause::new(vec![Literal::neg(2)]),
    ]);

    let verdict = solver.solve_cnf(&formula);
    match verdict {
        SmtVerdict::Verified(cert) => {
            assert_eq!(cert.kind(), ProofKind::Lrat);
            assert_eq!(cert.formula_sha256(), kernel::hash_cnf_formula(&formula));
            assert!(cert.backend().contains(OXIZ_CRATE_VERSION));
            assert!(cert.steps_verified() >= 1);
        }
        other => panic!("expected Verified(ProofCert), got {other:?}"),
    }
}

#[test]
fn oxiz_sat_php_3_2_and_4_3_cdcl_lrat_verified_by_independent_kernel() {
    let solver = OxizSolver::new();

    for (pigeons, holes) in [(3, 2), (4, 3)] {
        let formula = pigeonhole_cnf(pigeons, holes);
        let verdict = solver.solve_cnf(&formula);
        match verdict {
            SmtVerdict::Verified(cert) => {
                assert_eq!(cert.kind(), ProofKind::Lrat);
                assert_eq!(cert.formula_sha256(), kernel::hash_cnf_formula(&formula));
                assert!(
                    cert.steps_verified() >= 1,
                    "PHP({pigeons},{holes}) must verify non-trivial LRAT derivation steps"
                );
            }
            other => panic!("PHP({pigeons},{holes}) expected Verified(ProofCert), got {other:?}"),
        }
    }
}

#[test]
fn oxiz_sat_satisfiable_cnf_returns_independently_verified_boolean_model() {
    let solver = OxizSolver::new();
    let formula = pigeonhole_cnf(2, 2);
    let verdict = solver.solve_cnf(&formula);

    match verdict {
        SmtVerdict::Sat(CounterexampleModel::Boolean(model)) => {
            assert!(
                verify_cnf_model(&formula, &model),
                "extracted boolean model must satisfy every clause of PHP(2,2)"
            );
            assert_eq!(model.len(), 4);
        }
        other => panic!("PHP(2,2) expected Sat(Boolean), got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 2. Real oxiz-solver 0.3.4 (QF_LIA) + Independent Farkas Kernel Verification
// ---------------------------------------------------------------------------

#[test]
fn oxiz_lia_array_bounds_and_slice_offset_vc_verified_by_farkas_kernel() {
    let solver = OxizSolver::new();

    // Standard Array<T, n> bounds: 0 <= i && i < n && n <= cap ==> 0 <= i && i < cap
    let vc = RefinementVc::array_bounds_vc();
    match solver.solve_vc(&vc) {
        SmtVerdict::Verified(cert) => {
            assert_eq!(cert.kind(), ProofKind::FarkasLia);
            assert_eq!(cert.formula_sha256(), kernel::hash_refinement_vc(&vc));
            assert!(cert.steps_verified() >= 2);
        }
        other => panic!("array_bounds_vc expected Verified(ProofCert), got {other:?}"),
    }

    // Offset slice bounds: 0 <= off && 0 <= idx && idx < len && off + len <= cap
    //   ==> 0 <= off + idx && off + idx < cap
    let off = LinearExpr::var("off");
    let idx = LinearExpr::var("idx");
    let len = LinearExpr::var("len");
    let cap = LinearExpr::var("cap");
    let zero = LinearExpr::constant(0);
    let slice_vc = RefinementVc::new(
        "slice_offset_bounds",
        vec![
            ArithAtom::ge(off.clone(), zero.clone()),
            ArithAtom::ge(idx.clone(), zero.clone()),
            ArithAtom::lt(idx.clone(), len.clone()),
            ArithAtom::le(off.add(&len), cap.clone()),
        ],
        vec![
            ArithAtom::ge(off.add(&idx), zero),
            ArithAtom::lt(off.add(&idx), cap),
        ],
    );

    match solver.solve_vc(&slice_vc) {
        SmtVerdict::Verified(cert) => {
            assert_eq!(cert.kind(), ProofKind::FarkasLia);
            assert_eq!(cert.formula_sha256(), kernel::hash_refinement_vc(&slice_vc));
        }
        other => panic!("slice_offset_bounds expected Verified(ProofCert), got {other:?}"),
    }
}

#[test]
fn oxiz_lia_carry_split_decreases_and_valid_radix_vcs_verified() {
    let solver = OxizSolver::new();

    // Curve25519 5x51-bit limb carry_split bounds (ADR-017)
    let carry51 = RefinementVc::carry_split_bounds_vc(51, 3);
    assert!(
        solver.solve_vc(&carry51).is_verified(),
        "carry_split w=51 must verify via Farkas kernel"
    );

    // AVX2 / RVV 26-bit limb carry_split bounds
    let carry26 = RefinementVc::carry_split_bounds_vc(26, 7);
    assert!(
        solver.solve_vc(&carry26).is_verified(),
        "carry_split w=26 must verify via Farkas kernel"
    );

    // Loop termination decreases measure: n - next_i >= 0 && n - next_i < n - i
    let dec_vc = RefinementVc::decreases_measure_vc();
    match solver.solve_vc(&dec_vc) {
        SmtVerdict::Verified(cert) => {
            assert_eq!(cert.kind(), ProofKind::FarkasLia);
            assert_eq!(cert.formula_sha256(), kernel::hash_refinement_vc(&dec_vc));
        }
        other => panic!("decreases_measure_vc expected Verified(ProofCert), got {other:?}"),
    }

    // valid_radix positivity & minimum limb count:
    // 51 * limbs >= 255 ==> limbs >= 5; 25 * limbs >= 255 ==> limbs >= 11
    let radix51 = RefinementVc::valid_radix_vc(51, 255);
    assert!(solver.solve_vc(&radix51).is_verified());

    let radix25 = RefinementVc::valid_radix_vc(25, 255);
    assert!(solver.solve_vc(&radix25).is_verified());
}

#[test]
fn oxiz_lia_integer_only_chvatal_gomory_cut_vc_verified_by_kernel() {
    let solver = OxizSolver::new();
    // 2*x == 1 is satisfiable over Q (x = 1/2) but UNSAT over Z!
    // Under assumptions `2*x == 1`, any goal (e.g. `x >= 10`) is vacuously valid via CG cut.
    let x = LinearExpr::var("x");
    let vc = RefinementVc::new(
        "parity_cg_cut",
        vec![ArithAtom::eq(x.scale(2), LinearExpr::constant(1))],
        vec![ArithAtom::ge(x, LinearExpr::constant(10))],
    );

    let proof = solver
        .synthesize_farkas_proof(&vc)
        .expect("synthesizer should produce CG-cut Farkas proof for 2x == 1");
    let cert = kernel::verify_farkas_cert(
        &vc,
        &proof,
        SmtTelemetry::new("oxiz-solver-0.3.4+farkas-kernel", 1, 0),
    )
    .expect("kernel must verify sound Chvatal-Gomory integer rounding cut");
    assert!(cert.cuts_verified() >= 1);
    assert_eq!(cert.obligations_verified(), 1);

    // End-to-end via OxizSolver::solve_vc also verifies.
    assert!(solver.solve_vc(&vc).is_verified());
}

// ---------------------------------------------------------------------------
// 3. Falsifiable Refinement VCs -> Independently Checked Counterexample Models
// ---------------------------------------------------------------------------

#[test]
fn falsifiable_array_bounds_off_by_one_extracts_verified_counterexample() {
    let solver = OxizSolver::new();
    let i = LinearExpr::var("i");
    let n = LinearExpr::var("n");
    let zero = LinearExpr::constant(0);

    // Weak assumption `i <= n` FAILS to prove `i < n` (counterexample has i == n).
    let vc = RefinementVc::new(
        "array_bounds_off_by_one",
        vec![
            ArithAtom::ge(i.clone(), zero),
            ArithAtom::le(i.clone(), n.clone()),
        ],
        vec![ArithAtom::lt(i, n)],
    );

    match solver.solve_vc(&vc) {
        SmtVerdict::Sat(model) => {
            let map = model.as_int_map().expect("expected integer model");
            assert!(
                vc.is_counterexample(map),
                "counterexample model {map:?} must satisfy assumptions and falsify goal"
            );
            let i_val = model.get_int("i").expect("i in model");
            let n_val = model.get_int("n").expect("n in model");
            assert_eq!(i_val, n_val, "only counterexample to (i <= n => i < n) has i == n");
            assert!(i_val >= 0);
        }
        other => panic!("expected Sat(CounterexampleModel), got {other:?}"),
    }
}

#[test]
fn falsifiable_decreases_and_valid_radix_extract_verified_counterexamples() {
    let solver = OxizSolver::new();

    // Missing `i < n` (using `i <= n`) breaks `n - next_i >= 0` when i == n.
    let i = LinearExpr::var("i");
    let next_i = LinearExpr::var("next_i");
    let n = LinearExpr::var("n");
    let bad_dec = RefinementVc::new(
        "decreases_off_by_one",
        vec![
            ArithAtom::ge(i.clone(), LinearExpr::constant(0)),
            ArithAtom::le(i.clone(), n.clone()),
            ArithAtom::eq(next_i.clone(), i.add(&LinearExpr::constant(1))),
        ],
        vec![ArithAtom::ge(n.sub(&next_i), LinearExpr::constant(0))],
    );
    match solver.solve_vc(&bad_dec) {
        SmtVerdict::Sat(model) => {
            let map = model.as_int_map().expect("integer model");
            assert!(bad_dec.is_counterexample(map));
            assert_eq!(model.get_int("i"), model.get_int("n"));
        }
        other => panic!("expected Sat counterexample, got {other:?}"),
    }

    // 51 * limbs >= 255 does NOT imply limbs >= 6 (counterexample: limbs == 5).
    let limbs = LinearExpr::var("limbs");
    let bad_radix = RefinementVc::new(
        "radix_overclaimed_limbs",
        vec![
            ArithAtom::ge(limbs.scale(51), LinearExpr::constant(255)),
            ArithAtom::ge(limbs.clone(), LinearExpr::constant(1)),
        ],
        vec![ArithAtom::ge(limbs, LinearExpr::constant(6))],
    );
    match solver.solve_vc(&bad_radix) {
        SmtVerdict::Sat(model) => {
            let map = model.as_int_map().expect("integer model");
            assert!(bad_radix.is_counterexample(map));
            assert_eq!(model.get_int("limbs"), Some(5));
        }
        other => panic!("expected Sat(limbs=5), got {other:?}"),
    }

    // carry_split with carry <= 4 does NOT imply x < 4 * 2^51 (counterexample has carry == 4).
    let radix51: i128 = 1_i128 << 51;
    let x = LinearExpr::var("x");
    let lo = LinearExpr::var("lo");
    let carry = LinearExpr::var("carry");
    let bad_carry = RefinementVc::new(
        "carry_split_insufficient_upper",
        vec![
            ArithAtom::eq(x.clone(), lo.add(&carry.scale(radix51))),
            ArithAtom::ge(lo.clone(), LinearExpr::constant(0)),
            ArithAtom::lt(lo, LinearExpr::constant(radix51)),
            ArithAtom::ge(carry.clone(), LinearExpr::constant(0)),
            ArithAtom::le(carry, LinearExpr::constant(4)),
        ],
        vec![ArithAtom::lt(x, LinearExpr::constant(4 * radix51))],
    );
    match solver.solve_vc(&bad_carry) {
        SmtVerdict::Sat(model) => {
            let map = model.as_int_map().expect("integer model");
            assert!(bad_carry.is_counterexample(map));
            assert_eq!(model.get_int("carry"), Some(4));
        }
        other => panic!("expected Sat(carry=4), got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 4. Adversarial Fail-Closed Trust Boundary Tests
// ---------------------------------------------------------------------------

#[test]
fn unchecked_oxiz_unsat_without_proof_must_downgrade_fail_closed_to_unknown() {
    let unchecked = OxizSolver::without_certificates();

    // Unchecked oxiz-sat Unsat on PHP(3,2) -> MUST downgrade to Unknown!
    let php = pigeonhole_cnf(3, 2);
    match unchecked.solve_cnf(&php) {
        SmtVerdict::Unknown(tel) => {
            let reason = tel
                .rejection_reason()
                .expect("downgrade must explain why unchecked Unsat was rejected");
            assert!(
                reason.contains("unchecked") || reason.contains("disabled"),
                "unexpected rejection reason: {reason}"
            );
        }
        other => panic!("SECURITY VIOLATION: unchecked CNF Unsat was not downgraded: {other:?}"),
    }

    // Unchecked oxiz-solver Unsat on valid array_bounds_vc -> MUST downgrade to Unknown!
    let vc = RefinementVc::array_bounds_vc();
    match unchecked.solve_vc(&vc) {
        SmtVerdict::Unknown(tel) => {
            let reason = tel
                .rejection_reason()
                .expect("downgrade must explain why unchecked LIA Unsat was rejected");
            assert!(
                reason.contains("unchecked") || reason.contains("disabled"),
                "unexpected rejection reason: {reason}"
            );
        }
        other => panic!("SECURITY VIOLATION: unchecked LIA Unsat was not downgraded: {other:?}"),
    }
}

#[test]
fn adversarial_tampered_resolution_and_lrat_proofs_downgrade_to_unknown() {
    let formula = CnfFormula::new(vec![
        Clause::new(vec![Literal::pos(1)]),
        Clause::new(vec![Literal::neg(1), Literal::pos(2)]),
        Clause::new(vec![Literal::neg(2)]),
    ]);
    let tel = || SmtTelemetry::new("adversary", 1, 0);

    // 1. Tampered resolution step drops literal x2 illegally.
    let bad_res = ResolutionProof {
        steps: vec![ResolutionStep {
            left_idx: 0,
            right_idx: 1,
            pivot_var: 1,
            resolvent: Clause::empty(),
        }],
    };
    let v_res = kernel::verify_certificate(&formula, &bad_res, tel());
    assert!(v_res.is_unknown());
    assert!(v_res.unknown_telemetry().unwrap().rejection_reason().is_some());

    // 2. LRAT citing a deleted clause ID -> MUST reject!
    let lrat_use_after_delete = LratProof {
        original_clause_count: Some(3),
        expected_formula_sha256: Some(kernel::hash_cnf_formula(&formula)),
        steps: vec![
            LratStep::Delete { ids: vec![1] },
            LratStep::Add {
                id: 4,
                clause: Clause::empty(),
                hints: vec![1, 2, 3],
            },
        ],
    };
    let v_del = kernel::verify_lrat_proof(&formula, &lrat_use_after_delete, tel());
    assert!(v_del.is_unknown());
    assert!(
        v_del
            .unknown_telemetry()
            .unwrap()
            .rejection_reason()
            .unwrap()
            .contains("missing or was previously deleted")
    );

    // 3. LRAT clause ID collision attempting to overwrite original clause #2 -> MUST reject!
    let lrat_overwrite = LratProof {
        original_clause_count: Some(3),
        expected_formula_sha256: None,
        steps: vec![LratStep::Add {
            id: 2,
            clause: Clause::empty(),
            hints: vec![1, 2, 3],
        }],
    };
    assert!(kernel::verify_lrat_proof(&formula, &lrat_overwrite, tel()).is_unknown());

    // 4. LRAT missing hints / non-unit hint / wrong order -> MUST reject!
    let lrat_bad_hints = LratProof {
        original_clause_count: Some(3),
        expected_formula_sha256: None,
        steps: vec![LratStep::Add {
            id: 4,
            clause: Clause::empty(),
            hints: vec![2, 3], // Missing unit clause 1!
        }],
    };
    assert!(kernel::verify_lrat_proof(&formula, &lrat_bad_hints, tel()).is_unknown());

    // 5. Negative RAT hints rejected by LRAT text parser!
    assert!(LratProof::parse_lrat_text("4 0 1 -2 3 0\n", Some(3), None).is_err());
}

#[test]
fn adversarial_tampered_farkas_weights_negative_weights_cuts_and_overflow_rejected() {
    let solver = OxizSolver::new();
    let vc = RefinementVc::array_bounds_vc();
    let genuine = solver
        .synthesize_farkas_proof(&vc)
        .expect("genuine Farkas proof should synthesize");
    let tel = || SmtTelemetry::new("adversary-farkas", 1, 0);

    // Baseline genuine proof passes.
    assert!(kernel::verify_farkas_certificate(&vc, &genuine, tel()).is_verified());

    // 1. Negative Farkas weight attack -> MUST reject!
    let mut neg_weight = genuine.clone();
    neg_weight.obligations[0].multipliers[0] = -1;
    let v_neg = kernel::verify_farkas_certificate(&vc, &neg_weight, tel());
    assert!(v_neg.is_unknown());
    assert!(
        v_neg
            .unknown_telemetry()
            .unwrap()
            .rejection_reason()
            .unwrap()
            .contains("negative Farkas multiplier")
    );

    // 2. Tampered multiplier breaking variable cancellation -> MUST reject!
    let mut bad_mult = genuine.clone();
    bad_mult.obligations[1].multipliers[1] += 1;
    let v_tamper = kernel::verify_farkas_certificate(&vc, &bad_mult, tel());
    assert!(v_tamper.is_unknown());

    // 3. All-zero multipliers (`0 <= 0`, not `<= -1`) -> MUST reject!
    let mut all_zero = genuine.clone();
    all_zero.obligations[0].multipliers.fill(0);
    let v_zero = kernel::verify_farkas_certificate(&vc, &all_zero, tel());
    assert!(v_zero.is_unknown());
    assert!(
        v_zero
            .unknown_telemetry()
            .unwrap()
            .rejection_reason()
            .unwrap()
            .contains("not strictly negative")
    );

    // 4. Incomplete obligation proof (dropping second goal obligation) -> MUST reject!
    let mut missing_obl = genuine.clone();
    missing_obl.obligations.pop();
    assert!(kernel::verify_farkas_certificate(&vc, &missing_obl, tel()).is_unknown());

    // 5. Invalid Chvátal-Gomory cut (non-divisible coefficient OR divisor <= 0) -> MUST reject!
    let mut bad_cut_div0 = genuine.clone();
    let n_base = bad_cut_div0.obligations[0].multipliers.len();
    bad_cut_div0.obligations[0].cuts.push(ChvatalCut {
        multipliers: vec![1; n_base],
        divisor: 0,
    });
    bad_cut_div0.obligations[0].multipliers.push(0);
    assert!(kernel::verify_farkas_certificate(&vc, &bad_cut_div0, tel()).is_unknown());

    let mut bad_cut_nondiv = genuine.clone();
    let mut pick_first = vec![0_i128; n_base];
    pick_first[0] = 1; // constraint 0 has coeff -1 on `i`, not divisible by 2!
    bad_cut_nondiv.obligations[0].cuts.push(ChvatalCut {
        multipliers: pick_first,
        divisor: 2,
    });
    bad_cut_nondiv.obligations[0].multipliers.push(0);
    assert!(kernel::verify_farkas_certificate(&vc, &bad_cut_nondiv, tel()).is_unknown());

    // 6. i128::MAX overflow attack -> MUST fail closed without panicking!
    let x = LinearExpr::var("x");
    let big_vc = RefinementVc::new(
        "overflow_attack",
        vec![
            ArithAtom::le(x.scale(2), LinearExpr::constant(10)),
            ArithAtom::ge(x.scale(2), LinearExpr::constant(20)),
        ],
        vec![ArithAtom::ge(LinearExpr::var("y"), LinearExpr::constant(0))],
    );
    let overflow_proof = FarkasProof {
        expected_vc_sha256: None,
        obligations: vec![FarkasObligationProof {
            cuts: vec![],
            multipliers: vec![i128::MAX, i128::MAX, 0],
        }],
    };
    let v_ovf = kernel::verify_farkas_certificate(&big_vc, &overflow_proof, tel());
    assert!(v_ovf.is_unknown());
    assert!(
        v_ovf
            .unknown_telemetry()
            .unwrap()
            .rejection_reason()
            .unwrap()
            .contains("overflow")
    );
}

#[test]
fn adversarial_formula_and_vc_hash_mismatch_must_reject() {
    let tel = || SmtTelemetry::new("adversary-hash", 1, 0);

    // 1. Resolution certificate with wrong expected formula SHA-256 -> MUST reject!
    let formula = CnfFormula::new(vec![
        Clause::new(vec![Literal::pos(1)]),
        Clause::new(vec![Literal::neg(1)]),
    ]);
    let res_proof = ResolutionProof {
        steps: vec![ResolutionStep {
            left_idx: 0,
            right_idx: 1,
            pivot_var: 1,
            resolvent: Clause::empty(),
        }],
    };
    let wrong_hash = "0".repeat(64);
    let v_res = kernel::verify_certificate_with_hash(&formula, &res_proof, &wrong_hash, tel());
    assert!(v_res.is_unknown());
    assert!(
        v_res
            .unknown_telemetry()
            .unwrap()
            .rejection_reason()
            .unwrap()
            .contains("SHA-256 mismatch")
    );

    // 2. LRAT proof with mismatched expected_formula_sha256 -> MUST reject!
    let lrat_wrong_hash = LratProof {
        original_clause_count: Some(2),
        expected_formula_sha256: Some(wrong_hash.clone()),
        steps: vec![LratStep::Add {
            id: 3,
            clause: Clause::empty(),
            hints: vec![1, 2],
        }],
    };
    let v_lrat = kernel::verify_lrat_proof(&formula, &lrat_wrong_hash, tel());
    assert!(v_lrat.is_unknown());
    assert!(
        v_lrat
            .unknown_telemetry()
            .unwrap()
            .rejection_reason()
            .unwrap()
            .contains("SHA-256 mismatch")
    );

    // 3. FarkasProof generated for `array_bounds_vc` replayed against `decreases_measure_vc`
    //    (hash mismatch!) -> MUST reject!
    let solver = OxizSolver::new();
    let vc_a = RefinementVc::array_bounds_vc();
    let vc_b = RefinementVc::decreases_measure_vc();
    let proof_a = solver
        .synthesize_farkas_proof(&vc_a)
        .expect("proof for vc_a");
    let v_replay = kernel::verify_farkas_certificate(&vc_b, &proof_a, tel());
    assert!(v_replay.is_unknown());
    assert!(
        v_replay
            .unknown_telemetry()
            .unwrap()
            .rejection_reason()
            .unwrap()
            .contains("SHA-256 mismatch")
    );
}

#[test]
fn refinement_solver_trait_object_dispatches_cleanly() {
    let solver: Box<dyn RefinementSolver> = Box::new(OxizSolver::new());
    assert_eq!(solver.backend_name(), "oxiz-0.3.4");
    assert!(solver.solve_cnf(&pigeonhole_cnf(3, 2)).is_verified());
    assert!(solver.solve_vc(&RefinementVc::array_bounds_vc()).is_verified());
}
