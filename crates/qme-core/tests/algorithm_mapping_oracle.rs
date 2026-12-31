//! Multi-Domain Differential Oracles for Core-QME Algorithm Mapping Validation
//!
//! Validates all 6 new cross-domain `.qme` prototypes against independent Rust reference oracles
//! and verifies Grade-0 (`Obs_0`) erasure equivalence on every single run:
//!   1. `examples/ntt_kyber.qme`       — Post-Quantum Crypto / DSP (Exact / Barrett / Montgomery NTT)
//!   2. `examples/gemm_tiled.qme`      — Dense Linear Algebra / ML (Row / Col / 2x2 Z-Blocked GEMM)
//!   3. `examples/edit_distance_dp.qme`— Dynamic Programming (Full Table / Rolling `unique` / Wavefront)
//!   4. `examples/graph_semiring.qme`  — Sparse Graphs / GraphBLAS (Dense / CSR / ELLPACK x 3 Semirings)
//!   5. `examples/scan_and_bitonic.qme`— Parallel Scan (Blelloch vs Seq) & Bitonic Sorting Network
//!   6. `examples/simd_json_mask.qme`  — SIMD Parsing (`simdjson` `clmul` Bitmask <=[TS] Byte DFA)

use proptest::prelude::*;
use qme_core::lang::{
    build_fn_tables, check_source, eval_fn_call_in_program, eval_zero_arg_in_program,
    parse_program, EvalValue, FnDecl,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

fn load_example_qme(filename: &str) -> (BTreeMap<String, FnDecl>, BTreeMap<String, FnDecl>) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(filename);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {filename}: {e}"));
    let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {filename}: {e}"));
    let report = check_source(&src);
    assert!(
        report.is_ok(),
        "{filename} failed static check: {:?}",
        report.diagnostics
    );
    build_fn_tables(&prog)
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

fn unit_variant(enum_name: &str, variant: &str) -> EvalValue {
    EvalValue::Enum {
        enum_name: enum_name.to_string(),
        variant: variant.to_string(),
        fields: Vec::new(),
    }
}

fn to_qme_array(xs: &[i128]) -> EvalValue {
    EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect())
}

fn expect_int_array(val: EvalValue) -> Vec<i128> {
    match val {
        EvalValue::Array(elems) => elems
            .into_iter()
            .map(|e| match e {
                EvalValue::Int(n) => n,
                other => panic!("expected Int element, got {other}"),
            })
            .collect(),
        other => panic!("expected Array, got {other}"),
    }
}

fn expect_int(val: EvalValue) -> i128 {
    match val {
        EvalValue::Int(n) => n,
        other => panic!("expected Int, got {other}"),
    }
}

// ============================================================================
// 1. Post-Quantum Crypto / DSP: Negacyclic NTT (Exact / Barrett / Montgomery)
// ============================================================================

fn schoolbook_negacyclic_mul(a: &[i128], b: &[i128], q: i128) -> Vec<i128> {
    let n = a.len();
    let mut out = vec![0i128; n];
    for i in 0..n {
        for j in 0..n {
            let prod = (a[i] * b[j]).rem_euclid(q);
            if i + j < n {
                out[i + j] = (out[i + j] + prod).rem_euclid(q);
            } else {
                out[i + j - n] = (out[i + j - n] - prod).rem_euclid(q);
            }
        }
    }
    out
}

#[test]
fn ntt_demo_and_kyber_prime_smoke() {
    let (orig, erased) = load_example_qme("ntt_kyber.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_ntt_reduction_polymorphic"], &orig)
        .expect("eval ntt demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_ntt_reduction_polymorphic"], &erased)
        .expect("eval erased ntt demo");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Bool(true), EvalValue::Bool(true)])
    );
}

// ============================================================================
// 2. Dense Linear Algebra / ML: Layout- & Tile-Polymorphic GEMM
// ============================================================================

fn rust_gemm_row_major(a: &[i128], b: &[i128], m: usize, n: usize, k: usize) -> Vec<i128> {
    let mut c = vec![0i128; m * n];
    for i in 0..m {
        for j in 0..n {
            let mut acc = 0i128;
            for p in 0..k {
                acc += a[i * k + p] * b[p * n + j];
            }
            c[i * n + j] = acc;
        }
    }
    c
}

#[test]
fn gemm_demo_smoke() {
    let (orig, erased) = load_example_qme("gemm_tiled.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_gemm_layout_polymorphic"], &orig)
        .expect("eval gemm demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_gemm_layout_polymorphic"], &erased)
        .expect("eval erased gemm demo");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Bool(true), EvalValue::Bool(true)])
    );
}

// ============================================================================
// 3. Dynamic Programming / Bioinformatics: Schedule-Polymorphic Edit Distance
// ============================================================================

fn rust_edit_distance(a: &[i128], b: &[i128]) -> i128 {
    let m = a.len();
    let n = b.len();
    let mut dp = vec![vec![0i128; n + 1]; m + 1];
    for (i, row) in dp.iter_mut().enumerate().take(m + 1) {
        row[0] = i as i128;
    }
    for (j, cell) in dp[0].iter_mut().enumerate().take(n + 1) {
        *cell = j as i128;
    }
    for i in 1..=m {
        for j in 1..=n {
            let sub = if a[i - 1] == b[j - 1] { 0 } else { 1 };
            dp[i][j] = (dp[i - 1][j] + 1)
                .min(dp[i][j - 1] + 1)
                .min(dp[i - 1][j - 1] + sub);
        }
    }
    dp[m][n]
}

#[test]
fn edit_distance_demo_smoke() {
    let (orig, erased) = load_example_qme("edit_distance_dp.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_edit_distance_schedules"], &orig)
        .expect("eval edit distance demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_edit_distance_schedules"], &erased)
        .expect("eval erased edit distance demo");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![
            EvalValue::Int(3),
            EvalValue::Bool(true),
            EvalValue::Bool(true)
        ])
    );
}

// ============================================================================
// 4. Sparse Linear Algebra & Graphs: GraphBLAS Semirings (Dense / CSR / ELLPACK)
// ============================================================================

#[test]
fn graph_semiring_demo_smoke() {
    let (orig, erased) = load_example_qme("graph_semiring.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_graph_semiring_formats"], &orig)
        .expect("eval graph semiring demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_graph_semiring_formats"], &erased)
        .expect("eval erased graph semiring demo");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Bool(true), EvalValue::Bool(true)])
    );
}

// ============================================================================
// 5. Parallel Prefix-Scan (Blelloch) & Data-Oblivious Bitonic Sort
// ============================================================================

#[test]
fn scan_and_bitonic_demo_smoke() {
    let (orig, erased) = load_example_qme("scan_and_bitonic.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_scan_and_bitonic"], &orig)
        .expect("eval scan & bitonic demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_scan_and_bitonic"], &erased)
        .expect("eval erased scan & bitonic demo");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Bool(true), EvalValue::Bool(true)])
    );
}

// ============================================================================
// 6. SIMD Parsing (`simdjson` Stage-1 Bitmask <=[TS] Scalar Byte DFA)
// ============================================================================

fn rust_json_structural_dfa(bytes: &[i128]) -> i128 {
    let mut in_string = false;
    let mut escaped = false;
    let mut mask: i128 = 0;
    for (i, &b) in bytes.iter().enumerate() {
        if escaped {
            escaped = false;
        } else if b == 92 {
            escaped = true;
        } else if b == 34 {
            in_string = !in_string;
        } else if !in_string && matches!(b, 123 | 125 | 91 | 93 | 58 | 44) {
            mask |= 1i128 << i;
        }
    }
    mask
}

#[test]
fn simdjson_demo_smoke() {
    let (orig, erased) = load_example_qme("simd_json_mask.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_simdjson_zoom"], &orig)
        .expect("eval simdjson demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_simdjson_zoom"], &erased)
        .expect("eval erased simdjson demo");
    assert_eq!(v_orig, v_erased);
    // Expected structural indices in `{"a":"\"[1,2]\\"}`: bit 0 ('{'), bit 4 (':'), bit 16 ('}')
    let expected_mask = (1i128 << 0) | (1i128 << 4) | (1i128 << 16);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Int(expected_mask), EvalValue::Bool(true)])
    );
}

// ============================================================================
// 7. Differential `proptest` Fuzzing Across ALL 6 Algorithm Families
// ============================================================================

fn json_byte_strategy() -> impl Strategy<Value = i128> {
    // Heavily bias toward nasty escape/quote/structural combinations to stress bitmask carry logic!
    prop_oneof![
        3 => Just(34i128),  // '"'
        3 => Just(92i128),  // '\'
        1 => Just(123i128), // '{'
        1 => Just(125i128), // '}'
        1 => Just(91i128),  // '['
        1 => Just(93i128),  // ']'
        1 => Just(58i128),  // ':'
        1 => Just(44i128),  // ','
        2 => Just(97i128),  // 'a'
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn prop_ntt_exact_barrett_montgomery_match_schoolbook_kyber(
        a in prop::collection::vec(0i128..3329, 8..=8),
        b in prop::collection::vec(0i128..3329, 8..=8),
    ) {
        let (orig, erased) = load_example_qme("ntt_kyber.qme");
        let q = 3329i128;
        // Compute primitive 16th root of unity psi = 17^16 mod 3329 (= 2642; satisfies psi^8 == -1 mod 3329)
        let mut psi = 1i128;
        for _ in 0..16 {
            psi = (psi * 17) % q;
        }
        let mut psi_8 = 1i128;
        for _ in 0..8 {
            psi_8 = (psi_8 * psi) % q;
        }
        prop_assert_eq!(psi_8, q - 1);
        let expected = schoolbook_negacyclic_mul(&a, &b, q);

        for red_mode in 0i128..=2 {
            let got = expect_int_array(eval_both(
                &orig,
                &erased,
                "poly_mul_ntt",
                vec![
                    to_qme_array(&a),
                    to_qme_array(&b),
                    EvalValue::Int(q),
                    EvalValue::Int(psi),
                    EvalValue::Int(3),
                    EvalValue::Int(red_mode),
                ],
            ));
            prop_assert_eq!(got, expected.clone(), "NTT mismatch for red_mode={}", red_mode);
        }
    }

    #[test]
    fn prop_gemm_all_layouts_and_tiles_match_naive(
        a in prop::collection::vec(-50i128..50, 16..=16),
        b in prop::collection::vec(-50i128..50, 16..=16),
    ) {
        let (orig, erased) = load_example_qme("gemm_tiled.qme");
        let expected = rust_gemm_row_major(&a, &b, 4, 4, 4);

        // Row-major (1x1x1), Col-major (2x2x2), 2x2 Z-blocked (2x2x4)
        let configs = [(0i128, 1i128, 1i128, 1i128), (1, 2, 2, 2), (2, 2, 2, 4)];
        for (layout, bm, bn, bk) in configs {
            let a_packed = eval_both(
                &orig,
                &erased,
                "pack_matrix",
                vec![to_qme_array(&a), EvalValue::Int(4), EvalValue::Int(4), EvalValue::Int(layout)],
            );
            let b_packed = eval_both(
                &orig,
                &erased,
                "pack_matrix",
                vec![to_qme_array(&b), EvalValue::Int(4), EvalValue::Int(4), EvalValue::Int(layout)],
            );
            let c_packed = expect_int_array(eval_both(
                &orig,
                &erased,
                "gemm_poly",
                vec![
                    a_packed,
                    b_packed,
                    EvalValue::Int(4),
                    EvalValue::Int(4),
                    EvalValue::Int(4),
                    EvalValue::Int(layout),
                    EvalValue::Int(layout),
                    EvalValue::Int(0), // output in row-major for direct comparison
                    EvalValue::Int(bm),
                    EvalValue::Int(bn),
                    EvalValue::Int(bk),
                ],
            ));
            prop_assert_eq!(c_packed, expected.clone(), "GEMM mismatch for layout={}", layout);
        }
    }

    #[test]
    fn prop_edit_distance_all_three_schedules_match_oracle(
        a in prop::collection::vec(0i128..4, 0..=8),
        b in prop::collection::vec(0i128..4, 0..=8),
    ) {
        let (orig, erased) = load_example_qme("edit_distance_dp.qme");
        let expected = rust_edit_distance(&a, &b);

        for fn_name in ["edit_distance_full_table", "edit_distance_rolling", "edit_distance_wavefront"] {
            let got = expect_int(eval_both(
                &orig,
                &erased,
                fn_name,
                vec![to_qme_array(&a), to_qme_array(&b)],
            ));
            prop_assert_eq!(got, expected, "Edit distance mismatch in {}", fn_name);
        }
    }

    #[test]
    fn prop_graph_semiring_dense_csr_ellpack_agree_on_all_semirings(
        // 5x5 sparse adjacency: None = no edge, Some(w) = edge weight in 1..20
        adj in prop::collection::vec(prop::option::weighted(0.4, 1i128..20), 25..=25),
        x in prop::collection::vec(0i128..30, 5..=5),
    ) {
        let (orig, erased) = load_example_qme("graph_semiring.qme");
        let n = 5usize;
        let inf = 1_000_000_000i128;

        // Build CSR + ELLPACK from `adj`
        let mut row_ptr = vec![0i128; n + 1];
        let mut col_idx = Vec::new();
        let mut vals = Vec::new();
        let mut max_nnz = 0usize;
        for r in 0..n {
            let mut row_nnz = 0usize;
            for c in 0..n {
                if let Some(w) = adj[r * n + c] {
                    col_idx.push(c as i128);
                    vals.push(w);
                    row_nnz += 1;
                }
            }
            row_ptr[r + 1] = col_idx.len() as i128;
            max_nnz = max_nnz.max(row_nnz);
        }
        let ell_w = max_nnz.max(1);
        let mut ell_cols = vec![-1i128; n * ell_w];
        let mut ell_vals = vec![0i128; n * ell_w];
        for r in 0..n {
            let mut slot = 0usize;
            for c in 0..n {
                if let Some(w) = adj[r * n + c] {
                    ell_cols[r * ell_w + slot] = c as i128;
                    ell_vals[r * ell_w + slot] = w;
                    slot += 1;
                }
            }
        }

        for (sr, sr_name) in [(0i128, "Arith"), (1, "Tropical"), (2, "Boolean")] {
            let zero = if sr == 1 { inf } else { 0 };
            let dense: Vec<i128> = adj
                .iter()
                .map(|o| match o {
                    Some(w) => if sr == 2 { 1 } else { *w },
                    None => zero,
                })
                .collect();
            let csr_vals: Vec<i128> = vals.iter().map(|&w| if sr == 2 { 1 } else { w }).collect();
            let ell_v: Vec<i128> = ell_vals.iter().map(|&w| if sr == 2 { 1 } else { w }).collect();
            let x_sr: Vec<i128> = x.iter().map(|&v| if sr == 2 { i128::from(v % 2 == 1) } else { v }).collect();

            let yd = expect_int_array(eval_both(
                &orig,
                &erased,
                "spmv_dense",
                vec![unit_variant("Semiring", sr_name), EvalValue::Int(n as i128), to_qme_array(&dense), to_qme_array(&x_sr)],
            ));
            let yc = expect_int_array(eval_both(
                &orig,
                &erased,
                "spmv_csr",
                vec![
                    unit_variant("Semiring", sr_name),
                    EvalValue::Int(n as i128),
                    to_qme_array(&row_ptr),
                    to_qme_array(&col_idx),
                    to_qme_array(&csr_vals),
                    to_qme_array(&x_sr),
                ],
            ));
            let ye = expect_int_array(eval_both(
                &orig,
                &erased,
                "spmv_ellpack",
                vec![
                    unit_variant("Semiring", sr_name),
                    EvalValue::Int(n as i128),
                    EvalValue::Int(ell_w as i128),
                    to_qme_array(&ell_cols),
                    to_qme_array(&ell_v),
                    to_qme_array(&x_sr),
                ],
            ));
            prop_assert_eq!(yc, yd.clone(), "CSR != Dense for semiring={}", sr);
            prop_assert_eq!(ye, yd, "ELLPACK != Dense for semiring={}", sr);
        }
    }

    #[test]
    fn prop_blelloch_scan_and_bitonic_sort_match_rust_oracles(
        xs in prop::collection::vec(-1000i128..1000, 8..=8),
    ) {
        let (orig, erased) = load_example_qme("scan_and_bitonic.qme");
        for monoid in ["Sum", "Max", "Xor"] {
            let seq = expect_int_array(eval_both(
                &orig,
                &erased,
                "scan_sequential",
                vec![unit_variant("Monoid", monoid), to_qme_array(&xs)],
            ));
            let blelloch = expect_int_array(eval_both(
                &orig,
                &erased,
                "scan_blelloch",
                vec![unit_variant("Monoid", monoid), to_qme_array(&xs)],
            ));
            prop_assert_eq!(blelloch, seq, "Blelloch != Sequential for monoid={}", monoid);
        }

        let got_sorted = expect_int_array(eval_both(
            &orig,
            &erased,
            "bitonic_sort",
            vec![to_qme_array(&xs)],
        ));
        let mut expected_sorted = xs.clone();
        expected_sorted.sort();
        prop_assert_eq!(got_sorted, expected_sorted, "Bitonic sort != Rust sort");
    }

    #[test]
    fn prop_simdjson_bitmask_zoom_matches_scalar_dfa_on_adversarial_escapes(
        bytes in prop::collection::vec(json_byte_strategy(), 0..=40),
    ) {
        let (orig, erased) = load_example_qme("simd_json_mask.qme");
        let rust_expected = rust_json_structural_dfa(&bytes);
        let qme_dfa = expect_int(eval_both(
            &orig,
            &erased,
            "scan_json_scalar_dfa",
            vec![to_qme_array(&bytes)],
        ));
        let qme_simd = expect_int(eval_both(
            &orig,
            &erased,
            "scan_json_simd_bitmask",
            vec![to_qme_array(&bytes)],
        ));
        prop_assert_eq!(qme_dfa, rust_expected, "QME scalar DFA != Rust DFA");
        prop_assert_eq!(qme_simd, rust_expected, "QME simdjson bitmask != Rust DFA on bytes={:?}", bytes);
    }
}
