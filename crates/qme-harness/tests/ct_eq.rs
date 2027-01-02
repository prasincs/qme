//! `ct_eq` gives the same answer on every backend (issue #38, ADR-044).

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_from_source};
use qme_core::lang::check_source;
use qme_core::lang::eval::eval_program_fn_with_hooks;
use qme_core::lang::parser::parse_program;
use qme_harness::codegen_cranelift::{CraneliftOptions, compile_and_run_cranelift_with_opts};
use std::collections::BTreeMap;
use std::fs;
use std::process::{Command, id};

/// A comparison written in QME, and whether its sides are equal.
type Case = (String, bool);

fn evaluated(src: &str) -> String {
    let program = parse_program(src).expect("parse");
    let run = eval_program_fn_with_hooks(&program, "main", Vec::new(), BTreeMap::new(), true);
    run.expect("eval").result.expect("no abort").to_string()
}

fn cranelift(src: &str, int_width: IntWidth) -> String {
    let opts = CraneliftOptions { entry: Some("main".into()), int_width, ..Default::default() };
    let run = compile_and_run_cranelift_with_opts(src, &opts, &[("QME_CHECK_LEAKS", "1")]);
    let run = run.expect("compile");
    assert_eq!((run.signal, run.exit_code), (None, 0), "{}", run.stderr);
    run.stdout.trim().to_string()
}

fn rust(src: &str, int_width: IntWidth, name: &str) -> String {
    let opts = RustCodegenOptions { int_width, ..Default::default() };
    let emitted = emit_rust_from_source(src, &opts).expect("emit").rust_source;
    let path = std::env::temp_dir().join(format!("qme_ct_eq_{name}_{int_width:?}_{}", id()));
    let source = path.with_extension("rs");
    let emitted = emitted.replace("pub fn main()", "pub fn qme_main()");
    let main = format!("{emitted}\nfn main() {{ let r = qme_main(); println!(\"{{r}}\"); }}");
    fs::write(&source, main).expect("write");
    let rustc = Command::new("rustc")
        .args(["--edition=2024", "-Copt-level=2", "-Awarnings", "-o"])
        .args([&path, &source])
        .output()
        .expect("rustc");
    assert!(rustc.status.success(), "{}", String::from_utf8_lossy(&rustc.stderr));
    let run = Command::new(&path).output().expect("run");
    let _ = (fs::remove_file(&source), fs::remove_file(&path));
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    String::from_utf8(run.stdout).expect("utf8").trim().to_string()
}

/// A program that returns the number of the first case it gets wrong, or 0.
fn program(decls: &str, cases: &[Case]) -> String {
    let checks: String = cases
        .iter()
        .enumerate()
        .map(|(i, (call, equal))| format!("  if ({call}) != {equal} {{ return {}; }}\n", i + 1))
        .collect();
    let src = format!("{decls}\nfn main() -> Int {{\n{checks}  return 0;\n}}\n");
    let report = check_source(&src);
    assert!(report.diagnostics.is_empty(), "{:?}\n{src}", report.diagnostics);
    src
}

fn assert_all_right(cases: &[Case], backend: &str, first_wrong: &str) {
    if first_wrong != "0" {
        let n: usize = first_wrong.parse().expect("a case number");
        panic!("{backend} gets this wrong: {:?}", cases[n - 1]);
    }
}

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
        assert_all_right(&cases, "cranelift", &cranelift(&src, width));
        assert_all_right(&cases, "rust", &rust(&src, width, "arrays"));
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
    assert_all_right(&cases, "rust", &rust(&src, IntWidth::I64, "strings"));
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
