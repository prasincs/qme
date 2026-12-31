//! Upstream conformance: `examples/edit_distance_dp.qme` against the Levenshtein tests of the
//! Rust `strsim` crate.
//!
//! Source: `strsim` 0.11.1 (https://github.com/rapidfuzz/strsim-rs, commit
//! 76c5a900e6e12cfc605eee5ab6e36300384c8682), `src/lib.rs` and `tests/lib.rs`.
//! Licence: MIT, Copyright (c) 2015 Danny Guo, (c) 2016 Titus Wormer, (c) 2018 Akash Kurdekar.
//!
//! Strings are passed to QME as arrays of Unicode scalar values, matching upstream's `chars()`.
//! Every case runs all three schedules of the example through the built-in evaluator.
//! `normalized_levenshtein_*` and the other metrics are not ported: the example does not
//! implement them.

use proptest::prelude::*;
use qme_core::lang::{
    EvalValue, FnDecl, build_fn_tables, check_source, eval_fn_call_in_program, parse_program,
};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

const SCHEDULES: [&str; 3] = [
    "edit_distance_full_table",
    "edit_distance_rolling",
    "edit_distance_wavefront",
];

type FnTable = BTreeMap<String, FnDecl>;

fn load() -> FnTable {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/edit_distance_dp.qme");
    let src = fs::read_to_string(path).expect("read edit_distance_dp.qme");
    let report = check_source(&src);
    assert!(report.is_ok(), "static check: {:?}", report.diagnostics);
    build_fn_tables(&parse_program(&src).expect("parse")).0
}

fn assert_distance_ints(fns: &FnTable, expected: usize, a: &[i128], b: &[i128]) {
    let arr = |xs: &[i128]| EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect());
    for schedule in SCHEDULES {
        let got = eval_fn_call_in_program(schedule, vec![arr(a), arr(b)], fns)
            .unwrap_or_else(|e| panic!("eval {schedule}: {e}"));
        assert_eq!(
            got,
            EvalValue::Int(expected as i128),
            "{schedule}({a:?}, {b:?})"
        );
    }
}

fn scalars(s: &str) -> Vec<i128> {
    s.chars().map(|c| i128::from(u32::from(c))).collect()
}

fn assert_levenshtein(expected: usize, a: &str, b: &str) {
    assert_distance_ints(&load(), expected, &scalars(a), &scalars(b));
}

#[test]
fn levenshtein_empty() {
    assert_levenshtein(0, "", "");
}

#[test]
fn levenshtein_same() {
    assert_levenshtein(0, "levenshtein", "levenshtein");
}

#[test]
fn levenshtein_diff_short() {
    assert_levenshtein(3, "kitten", "sitting");
}

#[test]
fn levenshtein_diff_with_space() {
    assert_levenshtein(5, "hello, world", "bye, world");
}

#[test]
fn levenshtein_diff_multibyte() {
    assert_levenshtein(3, "öঙ香", "abc");
    assert_levenshtein(3, "abc", "öঙ香");
}

#[test]
fn levenshtein_diff_longer() {
    let a = "The quick brown fox jumped over the angry dog.";
    let b = "Lorem ipsum dolor sit amet, dicta latine an eam.";
    assert_levenshtein(37, a, b);
}

#[test]
fn levenshtein_first_empty() {
    assert_levenshtein(7, "", "sitting");
}

#[test]
fn levenshtein_second_empty() {
    assert_levenshtein(6, "kitten", "");
}

/// `tests/lib.rs::levenshtein_works`.
#[test]
fn levenshtein_works() {
    assert_levenshtein(3, "kitten", "sitting");
}

/// The doc test on `generic_levenshtein`.
#[test]
fn generic_levenshtein_doctest() {
    assert_distance_ints(&load(), 3, &[1, 2, 3], &[1, 2, 3, 4, 5, 6]);
}

fn text() -> impl Strategy<Value = String> {
    prop_oneof![
        // Few symbols, so that matches are common.
        "[abc]{0,20}",
        // Arbitrary Unicode scalar values.
        proptest::collection::vec(any::<char>(), 0..=12).prop_map(String::from_iter),
        "[a öঙ香\u{10FFFF}\u{0}]{0,16}",
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(192))]

    #[test]
    fn differential_levenshtein_matches_strsim(a in text(), b in text()) {
        assert_distance_ints(&load(), strsim::levenshtein(&a, &b), &scalars(&a), &scalars(&b));
    }

    #[test]
    fn differential_generic_levenshtein_matches_strsim(
        a in proptest::collection::vec(prop_oneof![-2i64..=2, any::<i64>()], 0..=16),
        b in proptest::collection::vec(prop_oneof![-2i64..=2, any::<i64>()], 0..=16),
    ) {
        let wide = |xs: &[i64]| xs.iter().map(|&x| i128::from(x)).collect::<Vec<_>>();
        assert_distance_ints(&load(), strsim::generic_levenshtein(&a, &b), &wide(&a), &wide(&b));
    }
}
