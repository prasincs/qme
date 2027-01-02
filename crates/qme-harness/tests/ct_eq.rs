//! `ct_eq` gives the same answer on every backend (issue #38, ADR-044).

mod backends;

use backends::{Case, assert_all_right, cranelift, evaluated, program, rust};
use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_from_source};

/// Equal arrays, each single change to them, and arrays of different lengths. `change` is added to
/// one element at a time, so a difference that only shows in the high bits is covered too.
fn array_cases(change: i128) -> Vec<Case> {
    let array = |xs: &[i128]| format!("{xs:?}");
    let call = |a: &[i128], b: &[i128]| format!("ints({}, {})", array(a), array(b));
    let mut cases = Vec::new();
    for len in 1..=5 {
        let a: Vec<i128> = (1..=len).collect();
        cases.push((call(&a, &a), true));
        for i in 0..a.len() {
            let mut b = a.clone();
            b[i] += change;
            cases.push((call(&a, &b), false));
            cases.push((call(&b, &a), false));
        }
        let longer: Vec<i128> = (1..=len + 1).collect();
        cases.push((call(&a, &longer), false));
        cases.push((call(&longer, &a), false));
    }
    // Two differences that would cancel if they were added or XORed together.
    cases.push((call(&[1, 2], &[2, 1]), false));
    cases
}

const ARRAYS: &str = "
fn ints(a: local Array<secret Int>, b: local Array<Int>) -> Bool {
  return declassify_ct(ct_eq(a, b));
}
fn mixed(a: secret Int, b: Bool, c: U8, d: Int, e: Bool, f: U8) -> Bool {
  return declassify_ct(ct_eq((a, (b, c)), (d, (e, f))));
}
fn nested(a: local Array<Array<Int> >, b: local Array<Array<Int> >) -> Bool { return ct_eq(a, b); }
fn pairs(a: local Array<(Int, Bool)>, b: local Array<(Int, Bool)>) -> Bool { return ct_eq(a, b); }
fn scalar(a: secret Int, b: Nat) -> Bool { return declassify_ct(ct_eq(a, b)); }
fn kept(a: unique Array<Int, 2>, b: unique Array<Int, 2>) -> Bool {
  let before = ct_eq(a, b);
  a[0] = 9;
  return before && !ct_eq(a, b);
}";

fn aggregate_cases() -> Vec<Case> {
    let case = |call: &str, equal| (call.to_string(), equal);
    vec![
        case("mixed(1, true, 3, 1, true, 3)", true),
        case("mixed(1, true, 3, 2, true, 3)", false),
        case("mixed(1, true, 3, 1, false, 3)", false),
        case("mixed(1, true, 3, 1, true, 4)", false),
        // `1 ^ 2` and `3 ^ 0` are equal, so these differences would cancel too.
        case("mixed(1, true, 3, 2, true, 0)", false),
        case("nested([[1], [2, 3]], [[1], [2, 3]])", true),
        case("nested([[1], [2, 3]], [[0], [2, 3]])", false),
        case("nested([[1], [2, 3]], [[1], [2, 4]])", false),
        case("nested([[1], [2, 3]], [[1], [2]])", false),
        case("pairs([(1, true), (2, false)], [(1, true), (2, false)])", true),
        case("pairs([(1, true), (2, false)], [(1, true), (2, true)])", false),
        case("pairs([(1, true), (2, false)], [(0, true), (2, false)])", false),
        case("scalar(7, 7)", true),
        case("scalar(263, 7)", false),
        case("ct_eq(true, true)", true),
        case("ct_eq(true, false)", false),
        case("kept([1, 2], [1, 2])", true),
    ]
}

#[test]
fn integers_arrays_and_tuples_compare_the_same_on_every_backend() {
    for (width, high_bit) in [(IntWidth::I64, 1 << 40), (IntWidth::I128, 1 << 100)] {
        let mut cases = array_cases(1);
        cases.extend(array_cases(high_bit));
        cases.extend(aggregate_cases());
        let src = program(ARRAYS, &cases);
        assert_all_right(&cases, "eval", &evaluated(&src));
        assert_all_right(&cases, "cranelift", &cranelift(&src, width).expect("no trap"));
        assert_all_right(&cases, "rust", &rust(&src, width, "ct_eq").expect("no trap"));
    }
}

/// The Cranelift backend has no `String`.
#[test]
fn strings_compare_the_same_on_both_backends_that_have_them() {
    let decls = "
fn strings(a: secret String, b: String) -> Bool { return declassify_ct(ct_eq(a, b)); }
fn tagged(a: secret String, n: Int, b: String) -> Bool {
  return declassify_ct(ct_eq((a, n), (b, 1)));
}
fn lists(a: local Array<String>, b: local Array<String>) -> Bool { return ct_eq(a, b); }";
    let words = ["", "a", "b", "ab", "abc", "bbc", "adc", "abd", "é", "e"];
    let mut cases: Vec<Case> = Vec::new();
    for a in words {
        for b in words {
            cases.push((format!("strings({a:?}, {b:?})"), a == b));
        }
    }
    cases.push(("tagged(\"k\", 1, \"k\")".into(), true));
    cases.push(("tagged(\"k\", 2, \"k\")".into(), false));
    cases.push(("tagged(\"k\", 1, \"j\")".into(), false));
    cases.push(("lists([\"a\", \"b\"], [\"a\", \"b\"])".into(), true));
    cases.push(("lists([\"a\", \"b\"], [\"a\", \"c\"])".into(), false));
    cases.push(("ct_eq(str_concat(\"a\", \"b\"), \"ab\")".into(), true));
    let src = program(decls, &cases);
    assert_all_right(&cases, "eval", &evaluated(&src));
    assert_all_right(&cases, "rust", &rust(&src, IntWidth::I64, "ct_eq_strings").expect("no trap"));
}

/// The answers above would also be right for `==`, which stops early.
#[test]
fn the_rust_backend_never_compares_an_aggregate_with_its_own_equality() {
    let src = "
fn s(a: secret String, b: String) -> Bool { return declassify_ct(ct_eq(a, b)); }
fn a(a: local Array<secret Int>, b: local Array<Int>) -> Bool { return declassify_ct(ct_eq(a, b)); }
fn t(a: (secret Int, Int), b: (Int, Int)) -> Bool { return declassify_ct(ct_eq(a, b)); }";
    let emitted = emit_rust_from_source(src, &RustCodegenOptions::default()).expect("emit").rust_source;
    let functions: Vec<&str> = emitted.split("pub fn ").skip(1).take(3).collect();
    assert_eq!(functions.len(), 3, "{emitted}");
    for f in functions {
        let body = &f[..f.find("\n}").expect("end of function")];
        assert!(body.contains("__qme_ct_eq(") && !body.contains("=="), "{body}");
    }
}
