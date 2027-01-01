//! Regression tests for GitHub issues #24 and #25:
//! - #24: unknown field reads emit `E-Field-Unknown`; unbound variables emit `E-Scope-Unknown`.
//! - #25: refinement predicates reject unbound names with `E-Scope-Unknown` at declaration,
//!   and call sites perform capture-avoiding substitution of callee parameters with caller args
//!   (using fresh symbols for non-linear args).

use qme_core::lang::check_source;

fn codes(src: &str) -> Vec<String> {
    check_source(src)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[test]
fn issue24_unknown_field_on_int_and_struct_rejected() {
    let prim = r#"
fn a(x: Int) -> Int { return x.name; }
fn main() -> Int { a(3) }
"#;
    assert!(codes(prim).contains(&"E-Field-Unknown".to_string()), "{:?}", codes(prim));

    let strct = r#"
struct P { a: Int }
fn b(p: local P) -> Int { return p.nope; }
"#;
    assert!(codes(strct).contains(&"E-Field-Unknown".to_string()), "{:?}", codes(strct));

    let bool_ret = r#"
fn c(x: Int) -> Bool { return x.name; }
"#;
    assert!(codes(bool_ret).contains(&"E-Field-Unknown".to_string()), "{:?}", codes(bool_ret));

    let ref_ret = r#"
fn d(x: Int) -> { v: Int | v > 0 } { return x.name; }
"#;
    assert!(codes(ref_ret).contains(&"E-Field-Unknown".to_string()), "{:?}", codes(ref_ret));

    let non_path = r#"
fn e(x: Int) -> Int { return (x + 1).nope; }
"#;
    assert!(codes(non_path).contains(&"E-Field-Unknown".to_string()), "{:?}", codes(non_path));
}

#[test]
fn issue24_unbound_variable_rejected() {
    let src = r#"
fn g(x: Int) -> Int { return zzz; }
"#;
    let c = codes(src);
    assert!(c.contains(&"E-Scope-Unknown".to_string()), "{c:?}");
}

#[test]
fn issue25_undefined_name_in_refinement_rejected_at_declaration() {
    let src = r#"
fn b(x: { v: Int | zzz }) -> Int { return x; }
"#;
    let c = codes(src);
    assert!(c.contains(&"E-Scope-Unknown".to_string()), "{c:?}");
}

#[test]
fn issue25_caller_scope_cannot_capture_callee_refinement_param() {
    let bad_scalar = r#"
fn g(len: Nat, i: { v: Nat | v < len }) -> Int { return i; }
fn main() -> Int { let len: Nat = 100; g(4, 9) }
"#;
    let c = codes(bad_scalar);
    assert!(c.contains(&"E-SMT-RefinementFailed".to_string()), "{c:?}");

    let bad_array = r#"
fn g(len: Nat, xs: local Array<Int, len>, i: { v: Nat | v < len }) -> Int { return xs[i]; }
fn main() -> Int {
  let len: Nat = 100;
  let a: unique Array<Int, 4> = Array::fill(4, 7);
  g(4, a, 9)
}
"#;
    let ca = codes(bad_array);
    assert!(ca.contains(&"E-SMT-RefinementFailed".to_string()), "{ca:?}");
}

#[test]
fn issue25_valid_parameter_refinement_calls_pass() {
    let lit = r#"
fn g(len: Nat, i: { v: Nat | v < len }) -> Int { return i; }
fn main() -> Int { g(4, 3) }
"#;
    let c1 = codes(lit);
    assert!(c1.is_empty(), "{c1:?}");

    let var = r#"
fn g(len: Nat, i: { v: Nat | v < len }) -> Int { return i; }
fn main() -> Int { let n: Nat = 4; g(n, 3) }
"#;
    let c2 = codes(var);
    assert!(c2.is_empty(), "{c2:?}");

    let no_capture = r#"
fn g(len: Nat, i: { v: Nat | v < len }) -> Int { return i; }
fn main() -> Int { let v: Nat = 4; g(v, 3) }
"#;
    let c3 = codes(no_capture);
    assert!(c3.is_empty(), "{c3:?}");
}
