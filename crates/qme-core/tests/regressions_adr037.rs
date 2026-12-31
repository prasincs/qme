//! Regression tests for six defects found while porting upstream suites (ADR-037). Each test
//! pins the corrected behaviour and, where the fix loosens a rule, the case that must still fail.

use qme_core::codegen_rust::{RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::checker::check_source;
use qme_core::lang::eval::{EvalValue, MAX_EVAL_CALL_DEPTH, eval_program_fn_with_hooks};
use qme_core::lang::parser::parse_program;
use std::collections::BTreeMap;
use std::fs;
use std::process::Command;

fn codes(src: &str) -> Vec<String> {
    check_source(src).diagnostics.into_iter().map(|d| d.code).collect()
}

fn messages(src: &str) -> String {
    let diags = check_source(src).diagnostics;
    diags.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join("\n")
}

fn eval(src: &str, func: &str, args: Vec<EvalValue>) -> Result<EvalValue, String> {
    let program = parse_program(src).expect("parse");
    eval_program_fn_with_hooks(&program, func, args, BTreeMap::new(), true)
        .map(|outcome| outcome.result.expect("no abort"))
}

/// Compiles `src` with the Rust backend and returns what `main_body` prints.
fn compiled_stdout(src: &str, tag: &str, main_body: &str) -> String {
    assert_eq!(codes(src), Vec::<String>::new(), "program must type-check");
    let emitted =
        emit_rust_binary_source(src, main_body, &RustCodegenOptions::default()).expect("emit");
    let dir = std::env::temp_dir().join(format!("qme_adr037_{tag}_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("temp dir");
    let (rs, bin) = (dir.join("m.rs"), dir.join("m"));
    fs::write(&rs, &emitted.rust_source).expect("write rs");
    let rustc = Command::new("rustc")
        .args(["--edition=2024", "-o"])
        .arg(&bin)
        .arg(&rs)
        .output()
        .expect("spawn rustc");
    assert!(rustc.status.success(), "rustc: {}", String::from_utf8_lossy(&rustc.stderr));
    let out = Command::new(&bin).output().expect("run");
    let _ = fs::remove_dir_all(&dir);
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("utf8").trim().to_string()
}

// ---------------------------------------------------------------------------------------------
// 1. Evaluator: deep recursion is an error, not a process abort.
// ---------------------------------------------------------------------------------------------

const DEPTH_SRC: &str = "fn depth(n: Int) -> Int { if n <= 0 { 0 } else { depth(n - 1) + 1 } }";

#[test]
fn evaluator_recurses_to_the_documented_depth_on_a_small_caller_stack() {
    // A 256 KiB caller stack: the evaluation must not depend on the caller's stack size.
    let worker = std::thread::Builder::new().stack_size(256 * 1024).spawn(|| {
        let deep = (MAX_EVAL_CALL_DEPTH - 1) as i128;
        assert_eq!(eval(DEPTH_SRC, "depth", vec![EvalValue::Int(deep)]), Ok(EvalValue::Int(deep)));
    });
    worker.expect("spawn").join().expect("evaluation must not overflow the stack");
}

#[test]
fn evaluator_reports_runaway_recursion_as_an_error() {
    let too_deep = EvalValue::Int(MAX_EVAL_CALL_DEPTH as i128 + 1);
    let err = eval(DEPTH_SRC, "depth", vec![too_deep]).expect_err("must fail");
    assert!(err.contains("call depth") && err.contains("`depth`"), "{err}");

    let spin = "fn spin(n: Int) -> Int { spin(n) }";
    assert!(eval(spin, "spin", vec![EvalValue::Int(0)]).is_err());
}

// ---------------------------------------------------------------------------------------------
// 2. Rust backend: closures capture values, as the evaluator does.
// ---------------------------------------------------------------------------------------------

const CAPTURE_SRC: &str = r#"
fn scalar(n: Int) -> Int {
  let mut k: Int = 1;
  let f = |x: Int| x + k;
  k = n;
  f(0) + k
}
fn with_array(n: Int) -> Int {
  let a: Array<Int, 3> = [10, 20, 30];
  let mut k: Int = 1;
  let f = |x: Int| a[x] + k;
  k = n;
  f(2) + k + a[0]
}
"#;

#[test]
fn closure_sees_the_captured_value_not_a_later_assignment() {
    // `f` captured k == 1; the later `k = n` is visible only outside the closure.
    assert_eq!(eval(CAPTURE_SRC, "scalar", vec![EvalValue::Int(5)]), Ok(EvalValue::Int(6)));
    assert_eq!(eval(CAPTURE_SRC, "with_array", vec![EvalValue::Int(7)]), Ok(EvalValue::Int(48)));
    let printed = compiled_stdout(
        CAPTURE_SRC,
        "capture",
        "println!(\"{} {}\", scalar(5), with_array(7));",
    );
    assert_eq!(printed, "6 48");
}

// ---------------------------------------------------------------------------------------------
// 3. Rust backend: statements after an unconditional `return` are not emitted.
// ---------------------------------------------------------------------------------------------

#[test]
fn code_after_return_does_not_break_the_let_return_peephole() {
    let src = r#"
fn g(x: Int) -> Int { x + 1 }
fn f(n: Int) -> Int {
  let mut pos: Int = g(n);
  return pos;
  pos = pos + 1;
  pos
}
"#;
    assert_eq!(eval(src, "f", vec![EvalValue::Int(1)]), Ok(EvalValue::Int(2)));
    assert_eq!(compiled_stdout(src, "dead", "println!(\"{}\", f(1));"), "2");
}

// ---------------------------------------------------------------------------------------------
// 4. Checker: a scalar payload matched out of a `local` enum is not itself `local`.
// ---------------------------------------------------------------------------------------------

#[test]
fn scalar_payload_of_a_borrowed_enum_may_be_stored_in_the_result() {
    let src = r#"
enum C { A(Int, Array<Int, 4>), B(Int) }
fn clone_c(c: local C) -> unique C {
  match c {
    C::A(len, arr) => C::A(len, Array::clone(arr)),
    C::B(n) => C::B(n)
  }
}
"#;
    assert_eq!(codes(src), Vec::<String>::new());
}

#[test]
fn aggregate_payload_of_a_borrowed_enum_still_cannot_escape() {
    let src = r#"
enum C { A(Int, Array<Int, 4>), B(Int) }
fn leak(c: local C) -> Array<Int, 4> {
  match c {
    C::A(len, arr) => arr,
    C::B(n) => [0, 0, 0, 0]
  }
}
"#;
    assert!(codes(src).contains(&"E-Local-Escape".to_string()), "{}", messages(src));
}

// ---------------------------------------------------------------------------------------------
// 5. Checker: an array length in a return type is instantiated at the call site.
// ---------------------------------------------------------------------------------------------

const ZEROS: &str = "fn zeros(w: Nat) -> unique Array<Int, w> { Array::fill(w, 0) }\n";

#[test]
fn callee_length_name_does_not_capture_a_caller_variable() {
    // The caller's own `w` (a loop counter) is unrelated to `zeros`'s parameter `w`.
    let src = format!(
        "{ZEROS}fn sum() -> Int {{
  let q = zeros(4);
  let mut t: Int = 0;
  let mut w: Int = 0;
  while w < 4 {{ t = t + q[w]; w = w + 1; }}
  t
}}"
    );
    assert_eq!(codes(&src), Vec::<String>::new(), "{}", messages(&src));
}

#[test]
fn instantiated_length_is_the_argument_so_bounds_are_still_checked() {
    let out_of_bounds = format!("{ZEROS}fn f() -> Int {{ let q = zeros(4); q[7] }}");
    assert!(
        codes(&out_of_bounds).contains(&"E-SMT-BoundsViolation".to_string()),
        "{}",
        messages(&out_of_bounds)
    );
    // Through an immutable caller variable the length is known symbolically.
    let symbolic = format!(
        "{ZEROS}fn f(n: {{ v: Nat | v > 2 }}) -> Int {{ let q = zeros(n); q[2] + q[n - 1] }}"
    );
    assert_eq!(codes(&symbolic), Vec::<String>::new(), "{}", messages(&symbolic));
}

#[test]
fn length_through_a_mutable_argument_is_forgotten_not_frozen() {
    // `n` changes after the call; the array's length must not track the new value.
    let src = format!(
        "{ZEROS}fn f() -> Int {{
  let mut n: Nat = 2;
  let q = zeros(n);
  n = 9;
  proof {{ assert n == 9; }}
  q[0]
}}"
    );
    assert!(!messages(&src).contains("of length `n`"), "{}", messages(&src));
}

// ---------------------------------------------------------------------------------------------
// 6. Checker: exhaustiveness looks inside tuples and payloads.
// ---------------------------------------------------------------------------------------------

const KINDS: &str = "enum K { P, Q }\nenum Opt { Some(Bool), None }\n";

fn match_codes(scrutinee_params: &str, arms: &str) -> (Vec<String>, String) {
    let src = format!("{KINDS}fn f({scrutinee_params}) -> Int {{ {arms} }}");
    (codes(&src), messages(&src))
}

#[test]
fn tuple_of_enums_must_cover_every_combination() {
    let (codes, msg) =
        match_codes("a: K, b: K", "match (a, b) { (K::P, K::P) => 1, (K::Q, K::Q) => 2 }");
    assert_eq!(codes, ["E-Match-NonExhaustive"]);
    assert!(msg.contains("`(K::P, K::Q)` is not covered"), "{msg}");

    for complete in [
        "match (a, b) { (K::P, K::P) => 1, (K::Q, K::Q) => 2, (K::P, K::Q) => 3, (K::Q, K::P) => 4 }",
        "match (a, b) { (K::P, _) => 1, (_, K::P) => 2, (K::Q, K::Q) => 3 }",
        "match (a, b) { (K::P, K::P) => 1, _ => 2 }",
    ] {
        assert_eq!(match_codes("a: K, b: K", complete).0, Vec::<String>::new(), "{complete}");
    }
}

#[test]
fn payload_patterns_are_checked_and_may_split_a_variant() {
    let split = "match o { Opt::Some(true) => 1, Opt::Some(false) => 2, Opt::None => 3 }";
    assert_eq!(match_codes("o: Opt", split).0, Vec::<String>::new());

    let (codes, msg) = match_codes("o: Opt", "match o { Opt::Some(true) => 1, Opt::None => 3 }");
    assert_eq!(codes, ["E-Match-NonExhaustive"]);
    assert!(msg.contains("`Opt::Some(false)` is not covered"), "{msg}");
}

#[test]
fn missing_variant_integer_and_guard_cases_are_reported() {
    let (codes, msg) = match_codes("k: K", "match k { K::P => 1 }");
    assert_eq!(codes, ["E-Match-NonExhaustive"]);
    assert!(msg.contains("`K::Q` is not covered"), "{msg}");

    // Integers have no finite set of constructors: a catch-all arm is required.
    assert_eq!(match_codes("n: Int", "match n { 0 => 1, 1 => 2 }").0, ["E-Match-NonExhaustive"]);
    assert_eq!(match_codes("n: Int", "match n { 0 => 1, _ => 2 }").0, Vec::<String>::new());

    // A guarded arm may decline, so it covers nothing.
    let guarded = "match k { K::P => 1, K::Q if 1 < 2 => 2 }";
    assert_eq!(match_codes("k: K", guarded).0, ["E-Match-NonExhaustive"]);
}
