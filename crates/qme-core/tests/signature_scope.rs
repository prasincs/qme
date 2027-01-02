//! Names in a signature belong to that signature (issue #25). At a call they stand for the
//! arguments; they are never looked up among the caller's variables.

use qme_core::lang::checker::check_source;

fn codes(src: &str) -> Vec<String> {
    check_source(src).diagnostics.into_iter().map(|d| d.code).collect()
}

#[track_caller]
fn accepts(src: &str) {
    assert_eq!(codes(src), Vec::<String>::new(), "should be accepted:\n{src}");
}

#[track_caller]
fn rejects(code: &str, src: &str) {
    assert_eq!(codes(src), [code], "should be rejected once:\n{src}");
}

const REFINEMENT: &str = "E-SMT-RefinementFailed";
const SCOPE: &str = "E-Scope-Unknown";

/// `i < len`, where `len` is the callee's own parameter.
const BELOW: &str = "fn below(len: Nat, i: { v: Nat | v < len }) -> Int { return i; }\n";

/// Checks `body` as the body of `main`, with `below` in scope.
fn with_below(body: &str) -> String {
    format!("{BELOW}fn main(k: Nat, m: Nat) -> Int {{ {body} }}")
}

#[test]
fn parameters_stand_for_arguments() {
    accepts(&with_below("return below(4, 3);"));
    accepts(&with_below("let n: Nat = 4; return below(n, 3);"));
    accepts(&with_below("return below(k + 1, k);"));
    rejects(REFINEMENT, &with_below("return below(4, 4);"));
    rejects(REFINEMENT, &with_below("return below(k, k);"));
}

#[test]
fn caller_variable_with_the_parameter_name_is_unrelated() {
    rejects(REFINEMENT, &with_below("let len: Nat = 100; return below(4, 9);"));
    accepts(&with_below("let len: Nat = 1; return below(4, 3);"));
}

#[test]
fn swapped_names_are_substituted_simultaneously() {
    let f = "fn lt(a: Int, b: { v: Int | v > a }) -> Int { return b; }\n";
    accepts(&format!("{f}fn main() -> Int {{ let a: Int = 2; let b: Int = 1; return lt(b, a); }}"));
    rejects(
        REFINEMENT,
        &format!("{f}fn main() -> Int {{ let a: Int = 1; let b: Int = 2; return lt(b, a); }}"),
    );
}

#[test]
fn binder_does_not_capture_the_argument() {
    // The argument `v` must not become the refinement's own `v`, as in `v <= v`.
    let f = "fn at_most(hi: Int, i: { v: Int | v <= hi }) -> Int { return i; }\n";
    rejects(REFINEMENT, &format!("{f}fn main(v: Int) -> Int {{ return at_most(v, 9); }}"));
    accepts(&format!("{f}fn main(v: Int) -> Int {{ return at_most(v, v - 1); }}"));
}

#[test]
fn nonlinear_argument_is_known_only_by_its_type() {
    rejects(REFINEMENT, &with_below("let len: Nat = 100; return below(k * m, 9);"));
    let f = "fn above(lo: { l: Int | l >= 10 }, i: { v: Int | v < lo }) -> Int { return i; }
             fn ten(x: Int) -> { r: Int | r >= 10 } { return 10; }\n";
    accepts(&format!("{f}fn main(k: Int) -> Int {{ return above(ten(k), 9); }}"));
    rejects(REFINEMENT, &format!("{f}fn main(k: Int) -> Int {{ return above(ten(k), 10); }}"));
}

#[test]
fn array_length_argument_is_checked() {
    let f = "fn first(n: Nat, xs: local Array<Int, n>) -> Int { return 0; }\n";
    let main = |n: u32| {
        format!(
            "{f}fn main() -> Int {{
               let a: unique Array<Int, 4> = Array::fill(4, 7); return first({n}, a); }}"
        )
    };
    accepts(&main(4));
    rejects("E-Type-Mismatch", &main(5));
}

#[test]
fn unbound_array_length_means_some_length() {
    accepts(
        "fn same(xs: unique Array<Int, n>) -> unique Array<Int, n> { return xs; }
         fn main() -> Int {
           let n: Nat = 1;
           let a = same(Array::fill(4, 7));
           return a[3];
         }",
    );
}

#[test]
fn generic_call_is_instantiated_too() {
    let f = "fn pick<T>(x: T, len: Nat, i: { v: Nat | v < len }) -> T { return x; }\n";
    accepts(&format!("{f}fn main() -> Int {{ return pick(7, 4, 3); }}"));
    rejects(
        REFINEMENT,
        &format!("{f}fn main() -> Int {{ let len: Nat = 100; return pick(7, 4, 9); }}"),
    );
}

#[test]
fn result_refinement_is_about_the_arguments() {
    let f = "fn up(lo: Int) -> { v: Int | v >= lo } { return lo; }
             fn big(x: { v: Int | v >= 100 }) -> Int { return x; }\n";
    accepts(&format!("{f}fn main() -> Int {{ return big(up(100)); }}"));
    rejects(
        REFINEMENT,
        &format!("{f}fn main() -> Int {{ let lo: Int = 100; return big(up(1)); }}"),
    );
    // A mutable argument can change after the call, so nothing is remembered about it.
    rejects(
        REFINEMENT,
        &format!(
            "{f}fn main() -> Int {{
               let mut n: Int = 1; let r = up(n); n = 100; return big(r); }}"
        ),
    );
}

#[test]
fn effect_operations_follow_the_same_rule() {
    let program = |arg: &str, resumed: &str| {
        format!(
            "effect Ask : LinearOneShot {{
               op ask(lo: Int, i: {{ v: Int | v >= lo }}) -> {{ r: Int | r >= lo }} }}
             fn main() -> Int {{
               let lo: Int = 0;
               return provide a : Cap<Ask> with {{
                 op ask(x: Int, y: Int) -> {{ r: Int | r >= x }} {{ return {resumed}; }}
               }} in {{ return perform a.ask(5, {arg}); }};
             }}"
        )
    };
    accepts(&program("5", "x"));
    rejects(REFINEMENT, &program("3", "x"));
    rejects(REFINEMENT, &program("5", "x - 1"));
}

#[test]
fn closure_parameters_do_not_resolve_in_the_caller() {
    rejects(
        REFINEMENT,
        "fn main() -> Int {
           let f = |a: Int, b: { v: Int | v < a }| b;
           let a: Int = 100;
           return f(4, 9);
         }",
    );
    accepts(
        "fn main() -> Int {
           let hi: Int = 10;
           let f = |b: { v: Int | v < hi }| b;
           return f(9);
         }",
    );
}

#[test]
fn undefined_names_are_reported_where_they_are_written() {
    for src in [
        "fn f(x: { v: Int | zzz }) -> Int { return x; }",
        "fn f(len: Nat, i: { v: Nat | v < lne }) -> Int { return i; }",
        "extern fn f(x: Int) -> { v: Int | v <= y };",
        "fn f(i: { v: Nat | v < len }, len: Nat) -> Int { return i; }",
        "struct S { n: Int, i: { v: Int | v < n } }",
        "effect E : LinearOneShot { op ask(i: { v: Int | v < zzz }) -> Int }",
        "extern fn f(x: { v: Int | v < zzz }) -> Int;",
    ] {
        rejects(SCOPE, src);
    }
}
