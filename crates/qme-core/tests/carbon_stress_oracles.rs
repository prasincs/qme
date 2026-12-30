//! Differential & Soundness Oracle Suite for Carbon's 3 Surgical Stress Tests
//! and Live Cracks A & B Regressions:
//!   1. `carry_split_signed` (`ADR-017` trigger #2) centered split oracle across `i128`
//!   2. `examples/mldsa_rej_sign.qme` — CT AST audit (0 `Stmt::If`), norm & bounded-sign fuzzing
//!   3. `examples/pdqsort_inplace_slices.qme` — zero-alloc recursive in-place sort vs Rust `.sort()`
//!   4. `examples/io_uring_dma_cancel.qme` + adversarial tests `19`, `20`, `21` (Live Cracks A & B)

use proptest::prelude::*;
use qme_core::lang::{
    Block, EvalValue, FnDecl, Stmt, build_fn_tables, check_source, eval_fn_call_in_program,
    eval_zero_arg_in_program, parse_program,
};
use qme_core::zoom::LivenessBadge;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

fn load_example(filename: &str) -> (String, BTreeMap<String, FnDecl>, BTreeMap<String, FnDecl>) {
    let path = examples_dir().join(filename);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {filename}: {e}"));
    let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {filename}: {e}"));
    let report = check_source(&src);
    assert!(
        report.is_ok(),
        "{filename} failed static check: {:?}",
        report.diagnostics
    );
    let (orig, erased) = build_fn_tables(&prog);
    (src, orig, erased)
}

fn eval_both(
    orig: &BTreeMap<String, FnDecl>,
    erased: &BTreeMap<String, FnDecl>,
    fn_name: &str,
    args: Vec<EvalValue>,
) -> EvalValue {
    let v_orig = eval_fn_call_in_program(fn_name, args.clone(), orig)
        .unwrap_or_else(|e| panic!("eval orig {fn_name}: {e}"));
    let v_erased = eval_fn_call_in_program(fn_name, args, erased)
        .unwrap_or_else(|e| panic!("eval erased {fn_name}: {e}"));
    assert_eq!(
        v_orig, v_erased,
        "Grade-0 erasure changed semantics of {fn_name}"
    );
    v_orig
}

fn to_qme_ints(xs: &[i128]) -> EvalValue {
    EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect())
}

fn expect_ints(val: EvalValue) -> Vec<i128> {
    match val {
        EvalValue::Array(elems) => elems
            .into_iter()
            .map(|e| match e {
                EvalValue::Int(n) => n,
                other => panic!("expected Int, got {other}"),
            })
            .collect(),
        other => panic!("expected Array, got {other}"),
    }
}

fn count_if_stmts_in_block(block: &Block) -> usize {
    let mut count = 0usize;
    for stmt in &block.stmts {
        match stmt {
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                count += 1 + count_if_stmts_in_block(then_block);
                if let Some(eb) = else_block {
                    count += count_if_stmts_in_block(eb);
                }
            }
            Stmt::For { body, .. }
            | Stmt::While { body, .. }
            | Stmt::Loop { body, .. }
            | Stmt::Defer { body, .. } => {
                count += count_if_stmts_in_block(body);
            }
            Stmt::Let { .. }
            | Stmt::LetTuple { .. }
            | Stmt::Assign { .. }
            | Stmt::IndexAssign { .. }
            | Stmt::FieldAssign { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Return { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::ObsBlock { .. }
            | Stmt::Expr { .. } => {}
        }
    }
    count
}

fn ref_carry_split_signed(x: i128, width: u32) -> (i128, i128) {
    let modulus = 1i128 << width;
    let half = 1i128 << (width - 1);
    let mut lo = x.rem_euclid(modulus);
    let mut hi = x.div_euclid(modulus);
    if lo > half {
        lo -= modulus;
        hi += 1;
    }
    (lo, hi)
}

fn ref_mldsa_candidate_z(seed: i128, attempt: i128, y_width: u32, s1: &[i128]) -> Vec<i128> {
    let c_raw = ((seed * 31 + attempt * 17 + 5) & 3) - 1;
    let c = if c_raw > 1 { 0 } else { c_raw };
    s1.iter()
        .enumerate()
        .map(|(i, &s)| {
            let mixed = (seed * 6_364_136_223_846_793_005
                + attempt * 1_442_695_040_888_963_407
                + (i as i128) * 2_654_435_761)
                & 16_777_215;
            let (y_i, _) = ref_carry_split_signed(mixed, y_width);
            y_i + c * s
        })
        .collect()
}

fn ref_mldsa_sign_bounded(
    seed: i128,
    max_attempts: usize,
    gamma1: i128,
    beta: i128,
    y_width: u32,
    s1: &[i128],
) -> (bool, i128, Vec<i128>) {
    let bound = gamma1 - beta;
    let best_z = vec![0i128; s1.len()];
    let mut attempts = 0i128;
    for k in 0..max_attempts {
        attempts = (k + 1) as i128;
        let z = ref_mldsa_candidate_z(seed, k as i128, y_width, s1);
        let rej_z = z.iter().any(|&v| v.abs() > bound);
        let rej_r0 = z.iter().any(|&v| ref_carry_split_signed(v, 13).0.abs() > 4096);
        if !rej_z && !rej_r0 {
            return (true, attempts, z);
        }
    }
    (false, attempts, best_z)
}

// ============================================================================
// 1. `carry_split_signed` Proptest + Boundary Edge Cases
// ============================================================================

#[test]
fn carry_split_signed_boundaries() {
    let src = r#"
        fn split_s(x: Int, w: Nat) -> (Int, Int) {
          return carry_split_signed(x, w);
        }
    "#;
    let prog = parse_program(src).expect("parse split_s");
    let (orig, erased) = build_fn_tables(&prog);

    let cases: &[(i128, u32)] = &[
        (0, 1),
        (1, 1),
        (-1, 1),
        (-2, 1),
        (8, 4),
        (9, 4),
        (-8, 4),
        (-7, 4),
        (-9, 4),
        (4096, 13),
        (4097, 13),
        (-4096, 13),
        (-4095, 13),
        (i128::MAX, 30),
        (i128::MIN, 30),
        (-1, 125),
        (1i128 << 124, 125),
    ];

    for &(x, w) in cases {
        let res = eval_both(
            &orig,
            &erased,
            "split_s",
            vec![EvalValue::Int(x), EvalValue::Int(i128::from(w))],
        );
        let (lo, hi) = match res {
            EvalValue::Tuple(t) if t.len() == 2 => match (&t[0], &t[1]) {
                (EvalValue::Int(lo), EvalValue::Int(hi)) => (*lo, *hi),
                _ => panic!("expected (Int, Int)"),
            },
            other => panic!("expected 2-tuple, got {other}"),
        };
        let modulus = 1i128 << w;
        let half = 1i128 << (w - 1);
        assert!(lo > -half && lo <= half, "x={x}, w={w}: lo={lo} out of (-{half}, {half}]");
        // Overflow-free exact verification of `x == lo + hi * 2^w` over the entire `i128` range:
        // when `lo < 0`, rewrite as `(lo + 2^w) + (hi - 1) * 2^w` so neither term overflows at `i128::MAX`.
        let recomposed = if lo < 0 {
            let hi_adj = hi.checked_sub(1).expect("hi-1");
            hi_adj
                .checked_mul(modulus)
                .and_then(|p| p.checked_add(lo + modulus))
                .expect("recompose negative lo")
        } else {
            hi.checked_mul(modulus)
                .and_then(|p| p.checked_add(lo))
                .expect("recompose non-negative lo")
        };
        assert_eq!(recomposed, x, "x={x}, w={w}: {lo} + {hi} * 2^{w} != {x}");
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn proptest_carry_split_signed(x in any::<i128>(), w in 1u32..=30u32) {
        let src = "fn split_s(x: Int, w: Nat) -> (Int, Int) { return carry_split_signed(x, w); }";
        let prog = parse_program(src).expect("parse split_s");
        let (orig, _) = build_fn_tables(&prog);

        let res = eval_fn_call_in_program(
            "split_s",
            vec![EvalValue::Int(x), EvalValue::Int(i128::from(w))],
            &orig,
        ).expect("eval split_s");
        let (lo, hi) = match res {
            EvalValue::Tuple(t) => match (&t[0], &t[1]) {
                (EvalValue::Int(lo), EvalValue::Int(hi)) => (*lo, *hi),
                _ => unreachable!(),
            },
            _ => unreachable!(),
        };
        let half = 1i128 << (w - 1);
        let modulus = 1i128 << w;
        prop_assert!(lo > -half && lo <= half, "lo={lo} not in (-{half}, {half}]");
        let recomposed = if lo < 0 {
            (hi - 1).checked_mul(modulus).unwrap().checked_add(lo + modulus).unwrap()
        } else {
            hi.checked_mul(modulus).unwrap().checked_add(lo).unwrap()
        };
        prop_assert_eq!(recomposed, x);
    }
}

// ============================================================================
// 2. `examples/mldsa_rej_sign.qme` — Demo, CT AST Audit & Differential Fuzzing
// ============================================================================

#[test]
fn mldsa_rej_sign_demo_and_ct_audit() {
    let (src, orig, erased) = load_example("mldsa_rej_sign.qme");

    // Verify zoom_chain lifts TS under LIVE cleanly without Z-No-Launder poisoning
    let report = check_source(&src);
    assert_eq!(report.verified_chains.len(), 1, "expected 1 zoom_chain");
    assert_eq!(
        report.verified_chains[0].composite_badge(),
        LivenessBadge::Live,
        "MldsaOverAsyncTls chain must achieve LIVE"
    );

    // Static constant-time audit: ZERO `Stmt::If` branches inside CT helpers
    for ct_fn in ["ct_abs", "ct_gt_bit", "ct_inf_norm_exceeds"] {
        let decl = &orig[ct_fn];
        let if_count = count_if_stmts_in_block(&decl.body);
        assert_eq!(
            if_count, 0,
            "constant-time violation: `{ct_fn}` contains {if_count} `Stmt::If` branch(es)"
        );
    }

    // Evaluate demo_mldsa_rej_sign() (original + Grade-0 erased)
    let v_orig =
        eval_zero_arg_in_program(&orig["demo_mldsa_rej_sign"], &orig).expect("eval mldsa orig");
    let v_erased = eval_zero_arg_in_program(&erased["demo_mldsa_rej_sign"], &erased)
        .expect("eval mldsa erased");
    assert_eq!(v_orig, v_erased, "Grade-0 erasure changed demo_mldsa_rej_sign");

    let (accepted, attempts, z) = match v_orig {
        EvalValue::Tuple(t) if t.len() == 3 => match (&t[0], &t[1], &t[2]) {
            (EvalValue::Bool(a), EvalValue::Int(k), EvalValue::Array(_)) => {
                (*a, *k, expect_ints(t[2].clone()))
            }
            other => panic!("unexpected tuple elements: {other:?}"),
        },
        other => panic!("expected 3-tuple, got {other}"),
    };
    let (ref_acc, ref_att, ref_z) = ref_mldsa_sign_bounded(42, 32, 4200, 78, 13, &[2, -3, 1, -2]);
    assert_eq!((accepted, attempts, z.clone()), (ref_acc, ref_att, ref_z));
    if accepted {
        let bound = 4200 - 78;
        assert!(z.iter().all(|&c| c.abs() <= bound));
        assert!(z.iter().all(|&c| ref_carry_split_signed(c, 13).0.abs() <= 4096));
    }
    assert!((1..=32).contains(&attempts));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn proptest_mldsa_ct_inf_norm_exceeds(
        vec in proptest::collection::vec(-1_000_000i128..=1_000_000i128, 0..=24),
        bound in 0i128..=1_000_000i128,
    ) {
        let (_, orig, erased) = load_example("mldsa_rej_sign.qme");
        let got = eval_both(
            &orig,
            &erased,
            "ct_inf_norm_exceeds",
            vec![to_qme_ints(&vec), EvalValue::Int(bound)],
        );
        let expected = i128::from(vec.iter().any(|&v| v.abs() > bound));
        prop_assert_eq!(got, EvalValue::Int(expected));
    }

    #[test]
    fn proptest_mldsa_sign_bounded_oracle(
        seed in 0i128..=500i128,
        max_attempts in 1usize..=8usize,
        gamma1 in 4100i128..=4500i128,
        beta in 0i128..=200i128,
        s1 in proptest::collection::vec(-10i128..=10i128, 1..=6),
    ) {
        let (_, orig, erased) = load_example("mldsa_rej_sign.qme");
        let got = eval_both(
            &orig,
            &erased,
            "mldsa_sign_bounded",
            vec![
                EvalValue::Int(seed),
                EvalValue::Int(s1.len() as i128),
                EvalValue::Int(max_attempts as i128),
                EvalValue::Int(gamma1),
                EvalValue::Int(beta),
                EvalValue::Int(13),
                to_qme_ints(&s1),
            ],
        );
        let (acc, att, z) = match got {
            EvalValue::Tuple(t) if t.len() == 3 => match (&t[0], &t[1], &t[2]) {
                (EvalValue::Bool(a), EvalValue::Int(k), EvalValue::Array(_)) => {
                    (*a, *k, expect_ints(t[2].clone()))
                }
                other => panic!("unexpected tuple: {other:?}"),
            },
            other => panic!("expected 3-tuple, got {other}"),
        };
        let (ref_acc, ref_att, ref_z) = ref_mldsa_sign_bounded(seed, max_attempts, gamma1, beta, 13, &s1);
        prop_assert_eq!((acc, att, &z), (ref_acc, ref_att, &ref_z));
        prop_assert!(att <= max_attempts as i128);
        if acc {
            let bound = gamma1 - beta;
            prop_assert!(z.iter().all(|&c| c.abs() <= bound));
            prop_assert!(z.iter().all(|&c| ref_carry_split_signed(c, 13).0.abs() <= 4096));
        }
    }
}

// ============================================================================
// 3. `examples/pdqsort_inplace_slices.qme` — Demo & Differential Sort Fuzzing
// ============================================================================

#[test]
fn pdqsort_inplace_demo_and_edge_cases() {
    let (_, orig, erased) = load_example("pdqsort_inplace_slices.qme");

    let v_orig =
        eval_zero_arg_in_program(&orig["demo_pdqsort_inplace"], &orig).expect("eval pdqsort orig");
    let v_erased = eval_zero_arg_in_program(&erased["demo_pdqsort_inplace"], &erased)
        .expect("eval pdqsort erased");
    assert_eq!(v_orig, v_erased, "Grade-0 erasure changed demo_pdqsort_inplace");

    let (ok, sorted) = match v_orig {
        EvalValue::Tuple(t) if t.len() == 2 => match (&t[0], &t[1]) {
            (EvalValue::Bool(b), EvalValue::Array(_)) => (*b, expect_ints(t[1].clone())),
            other => panic!("unexpected tuple: {other:?}"),
        },
        other => panic!("expected 2-tuple, got {other}"),
    };
    let mut expected = vec![42, -7, 19, 0, 42, -100, 8, 3, 3, 100, -1, 25, 19, -7, 7, 1];
    expected.sort();
    assert!(ok, "is_sorted_checked returned false");
    assert_eq!(sorted, expected);

    // Explicit edge cases: empty, single, sorted, reverse-sorted, all-equal
    let edges: Vec<Vec<i128>> = vec![
        vec![],
        vec![7],
        (0..20).collect(),
        (0..20).rev().collect(),
        vec![5; 25],
        vec![-5, 5, -5, 5, 0, -5, 5, 0, -1, 1, -1, 1],
    ];
    for xs in edges {
        let hi = (xs.len() as i128) - 1;
        let got = eval_both(
            &orig,
            &erased,
            "quicksort_range",
            vec![to_qme_ints(&xs), EvalValue::Int(0), EvalValue::Int(hi)],
        );
        let mut exp = xs;
        exp.sort();
        assert_eq!(expect_ints(got), exp);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn proptest_pdqsort_matches_rust_sort(
        xs in proptest::collection::vec(-500i128..=500i128, 0..=40),
    ) {
        let (_, orig, erased) = load_example("pdqsort_inplace_slices.qme");
        let hi = (xs.len() as i128) - 1;
        let got = eval_both(
            &orig,
            &erased,
            "quicksort_range",
            vec![to_qme_ints(&xs), EvalValue::Int(0), EvalValue::Int(hi)],
        );
        let mut expected = xs;
        expected.sort();
        prop_assert_eq!(expect_ints(got), expected);
    }
}

// ============================================================================
// 4. `examples/io_uring_dma_cancel.qme` + Live Crack A & B Regression Tests
// ============================================================================

#[test]
fn io_uring_dma_cancel_static_and_live_badge() {
    let (src, _, _) = load_example("io_uring_dma_cancel.qme");
    let report = check_source(&src);
    assert!(report.is_ok(), "unexpected errors: {:?}", report.diagnostics);
    assert_eq!(report.verified_edges.len(), 1, "expected 1 zoom edge");
    assert_eq!(report.verified_edges[0].edge().name, "IoUringDmaZoom");
    assert_eq!(report.verified_edges[0].badge(), LivenessBadge::Live);
}

#[test]
fn live_crack_a_and_b_adversarial_regressions() {
    let cases = [
        ("adversarial/19_defer_post_consume_double_free.qme", "E-CFL-Violation"),
        ("adversarial/20_unique_same_call_alias.qme", "E-Mode-UniqueAlias"),
        ("adversarial/21_region_borrow_parent_mutation.qme", "E-Mode-BorrowFrozen"),
    ];
    for (rel_path, expected_code) in cases {
        let path = examples_dir().join(rel_path);
        let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
        let report = check_source(&src);
        assert!(
            !report.is_ok(),
            "{rel_path} should fail with {expected_code}, but passed!"
        );
        assert!(
            report.diagnostics.iter().any(|d| d.code == expected_code),
            "{rel_path} expected `{expected_code}`, got: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn region_borrow_unfreezes_after_exit() {
    let src = r#"
        fn read_then_mutate(n: Nat) -> unique Array<Int, n> {
          let mut buf: unique Array<Int, n> = Array::fill(n, 0);
          let first: Int = region r {
            let view: local Array<Int, n> = buf.borrow(r);
            view.get(0)
          };
          buf = buf.set_inplace(0, first + 1);
          return buf;
        }
    "#;
    let report = check_source(src);
    assert!(
        report.is_ok(),
        "mutating after exiting region borrow must succeed, got: {:?}",
        report.diagnostics
    );
}
