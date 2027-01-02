//! A variable keeps its identity when another one takes its name (issue #28, ADR-040).

use qme_core::lang::checker::check_source;

fn codes(src: &str) -> Vec<String> {
    check_source(src)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

#[track_caller]
fn accepts(src: &str) {
    assert_eq!(
        codes(src),
        Vec::<String>::new(),
        "should be accepted:\n{src}"
    );
}

#[track_caller]
fn rejects(code: &str, src: &str) {
    let codes = codes(src);
    assert!(
        codes.iter().any(|c| c == code),
        "want {code}, got {codes:?}:\n{src}"
    );
}

const REFINEMENT: &str = "E-SMT-RefinementFailed";
const NEED: &str = "fn need(x: { v: Int | v >= 100 }) -> Int { return x; }\n";

#[test]
fn shadowing_does_not_change_an_existing_type() {
    let main = |second: &str| {
        format!(
            "{NEED}fn main() -> Int {{
               let n: Int = 1;
               let i: {{ v: Int | v >= n }} = 1;
               let {second}: Int = 100;
               return need(i); }}"
        )
    };
    rejects(REFINEMENT, &main("n"));
    rejects(REFINEMENT, &main("m"));
}

#[test]
fn shadowing_a_parameter_does_not_change_the_result_type() {
    let f = |body: &str| format!("fn f(len: Int) -> {{ v: Int | v >= len }} {{ {body} }}");
    rejects(REFINEMENT, &f("let len: Int = 0; return 0;"));
    rejects(REFINEMENT, &f("let len: Int = 0; 0"));
    accepts(&f("let keep: Int = len; let len: Int = 0; return keep;"));
}

#[test]
fn a_type_outlives_the_block_it_mentions() {
    rejects(
        REFINEMENT,
        &format!(
            "{NEED}fn up(lo: Int) -> {{ v: Int | v >= lo }} {{ return lo; }}
             fn main() -> Int {{
               let r = {{ let k: Int = 1; up(k) }};
               let k: Int = 100;
               return need(r); }}"
        ),
    );
}

#[test]
fn an_inner_block_does_not_remove_an_outer_variable() {
    accepts(
        "fn main() -> Int { let n: Int = 1; let m: Int = { let n: Int = 2; n }; return n + m; }",
    );
}

#[test]
fn an_unbound_length_is_not_captured_by_a_later_local() {
    accepts("fn f(xs: local Array<Int, m>) -> Int { let m: Nat = 1; return xs[3]; }");
}

#[test]
fn a_field_length_is_not_captured_by_a_local() {
    accepts(
        "struct S { buf: Array<Int, cap>, cap: Nat }
         fn f(s: S) -> Int { let cap: Int = 1; return s.buf[3]; }",
    );
    accepts(
        "enum E { Full(Array<Int, cap>), Empty }
         fn f(e: E) -> Int {
           let cap: Int = 1;
           return match e { E::Full(xs) => xs[3], E::Empty => cap }; }",
    );
}

#[test]
fn a_constant_field_length_is_still_checked() {
    rejects(
        "E-SMT-BoundsViolation",
        "struct S { buf: Array<Int, 2> } fn f(s: S) -> Int { return s.buf[3]; }",
    );
}

#[test]
fn shadowing_does_not_hide_a_dropped_linear_value() {
    let open = "fn open(x: Int) -> 1 once Int { return x; }\n";
    let main = |second: &str| {
        format!(
            "{open}fn main() -> Int {{ let t: 1 once Int = open(1); let {second}: Int = 2; return {second}; }}"
        )
    };
    rejects("E-QTT-LinearDrop", &main("t"));
    rejects("E-QTT-LinearDrop", &main("u"));
}

#[test]
fn no_variable_can_impersonate_a_solver_symbol() {
    for name in ["__qme_ref_v", "__qme_ref_v'", "__qme_ref_v0"] {
        let src = format!("{NEED}fn main() -> Int {{ let {name}: Int = 200; return need(1); }}");
        rejects(REFINEMENT, &src);
    }
}

#[test]
fn a_shadowed_closure_is_the_one_called() {
    let main = |arg: i32| {
        format!(
            "fn main() -> Int {{
               let f = |x: Int| x;
               let f = |x: {{ v: Int | v > 5 }}| x;
               return f({arg}); }}"
        )
    };
    accepts(&main(6));
    rejects(REFINEMENT, &main(1));
}

#[test]
fn diagnostics_show_source_names() {
    let src = "fn main() -> Int { let n: Int = 1; let n: Bool = true; return n; }";
    let report = check_source(src);
    let message = &report.diagnostics[0].message;
    assert!(message.is_ascii(), "{message:?}");
}
