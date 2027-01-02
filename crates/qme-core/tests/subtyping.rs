//! A value may be used at a type only if that type is a supertype of its own (issue #28, ADR-042).
//!
//! `lang/subtype.rs` tests the judgment itself. These tests cover where it is used and what the
//! solver is asked.

use qme_core::lang::checker::check_source;
use qme_core::lang::{build_fn_tables, eval_fn_call_in_program, parse_program};

const DECLS: &str = "
fn need(x: { v: Int | v >= 100 }) -> Int { return x; }
fn big() -> { v: Int | v >= 100 } { return 100; }
fn any() -> Int { return 1; }
fn id(x: Int) -> Int { return x; }
fn show(x: Int) -> Int ! IO { print_int(x); return x; }
fn need4(xs: local Array<Int, 4>) -> Int { return xs[3]; }
enum Box<T> { Of(T) }
struct Pair { p: ({ v: Int | v >= 100 }, Int) }
effect Ask : LinearOneShot { op ask(x: Int) -> Int }
";

const TYPE: &str = "E-Type-Mismatch";
const PROOF: &str = "E-SMT-RefinementFailed";

fn errors(body: &str) -> Vec<String> {
    let report = check_source(&format!("{DECLS}{body}"));
    report.diagnostics.into_iter().map(|d| d.code).collect()
}

#[track_caller]
fn accepts(body: &str) {
    assert_eq!(errors(body), Vec::<String>::new(), "should be accepted:\n{body}");
}

#[track_caller]
fn rejects(code: &str, body: &str) {
    let errors = errors(body);
    assert!(errors.iter().any(|e| e == code), "should report {code}, got {errors:?}:\n{body}");
}

fn main_fn(body: &str) -> String {
    format!("fn main() -> Int {{ {body} }}")
}

/// Checks `let to: TO = from;` for a `from` that the checker knows only by its type.
fn assign(from: &str, to: &str) -> String {
    format!("fn f(x: {from}) -> Int {{ let y: {to} = x; return 0; }}")
}

#[test]
fn a_refinement_inside_a_type_must_follow() {
    for former in ["(T, Int)", "Array<T, 2>", "Array<T>", "Box<T>", "Lazy<T>", "((Int, T), Int)"] {
        let ty = |t: &str| former.replace('T', t);
        rejects(PROOF, &assign(&ty("Int"), &ty("{ v: Int | v >= 100 }")));
        rejects(PROOF, &assign(&ty("{ v: Int | v >= 99 }"), &ty("{ v: Int | v >= 100 }")));
        accepts(&assign(&ty("{ v: Int | v >= 101 }"), &ty("{ v: Int | v >= 100 }")));
        accepts(&assign(&ty("{ v: Int | v >= 100 }"), &ty("Nat")));
        rejects(TYPE, &assign(&ty("Int"), &ty("Nat")));
    }
}

#[test]
fn a_nested_refinement_may_use_facts_in_scope() {
    let f = |given: i32| {
        format!(
            "fn f(n: {{ v: Int | v >= {given} }}, x: ({{ v: Int | v >= n }}, Int)) -> Int {{
               let y: ({{ v: Int | v >= 100 }}, Int) = x; return need(y.0); }}"
        )
    };
    accepts(&f(100));
    rejects(PROOF, &f(99));
}

#[test]
fn literals_are_checked_part_by_part() {
    let big = "{ v: Int | v >= 100 }";
    for (ty, bad, good) in [
        (format!("({big}, Int)"), "(1, 2)", "(100, 2)"),
        (format!("Array<{big}, 2>"), "[100, 1]", "[100, 101]"),
        (format!("Array<{big}, 2>"), "Array::fill(2, 1)", "Array::fill(2, 100)"),
        (format!("Box<{big}>"), "Box::Of(1)", "Box::Of(100)"),
        (format!("Box<({big}, Int)>"), "Box::Of((1, 2))", "Box::Of((100, 2))"),
        ("Pair".into(), "Pair { p: (1, 2) }", "Pair { p: (100, 2) }"),
    ] {
        rejects(PROOF, &main_fn(&format!("let x: {ty} = {bad}; return 0;")));
        accepts(&main_fn(&format!("let x: {ty} = {good}; return 0;")));
    }
}

#[test]
fn a_literal_part_keeps_its_own_type() {
    let f = |part: &str| main_fn(&format!("let x: Array<{{ v: Int | v >= 100 }}, 2> = [big(), {part}]; return 0;"));
    accepts(&f("big()"));
    rejects(PROOF, &f("any()"));
}

#[test]
fn functions_are_contravariant_in_parameters_and_covariant_in_results() {
    let pass = |ty: &str, f: &str| format!("fn app(f: {ty}) -> Int {{ return 0; }} {}", main_fn(&format!("return app({f});")));
    rejects(PROOF, &pass("fn(Int) -> Int", "need"));
    rejects(PROOF, &pass("fn({ v: Int | v >= 99 }) -> Int", "need"));
    accepts(&pass("fn({ v: Int | v >= 101 }) -> Int", "need"));
    accepts(&pass("fn(Nat) -> Int", "id"));
    rejects(PROOF, &pass("fn(Int) -> { v: Int | v >= 100 }", "id"));
    accepts(&pass("fn() -> Int", "big"));
    accepts(&pass("fn() -> { v: Int | v >= 99 }", "big"));
}

#[test]
fn function_types_state_their_effects() {
    let app = "fn app(f: fn(Int) -> Int) -> Int { return f(1); }";
    rejects(TYPE, &format!("{app} {}", main_fn("return app(show);")));
    // An unannotated closure is `local`, so its parameter type has to be as well.
    let app_local = "fn app(f: local fn(Int) -> Int) -> Int { return f(1); }";
    rejects(TYPE, &format!("{app_local} fn main() -> Int ! IO {{ return app(|x: Int| show(x)); }}"));
    accepts(&format!("{app_local} fn main() -> Int ! IO {{ return show(app(|x: Int| x)); }}"));
    accepts(&format!("{app} fn main() -> Int ! IO {{ return show(app(id)); }}"));

    let app_io = "fn app(f: fn(Int) -> Int ! IO) -> Int ! IO { return f(1); }";
    accepts(&format!("{app_io} fn main() -> Int ! IO {{ return app(show) + app(id); }}"));
    rejects(
        "E-Effect-Undeclared",
        "fn app(f: fn(Int) -> Int ! IO) -> Int { return f(1); } fn main() -> Int { return 0; }",
    );
}

#[test]
fn function_types_state_modes_and_closure_mode() {
    let twice = "fn twice(f: fn(Array<Int, 2>) -> Int, a: Array<Int, 2>) -> Int { return f(a) + f(a); }";
    let call = |param: &str| {
        format!("{twice} fn g(a: {param} Array<Int, 2>) -> Int {{ return a[0]; }} {}", main_fn("return twice(g, [1, 2]);"))
    };
    rejects(TYPE, &call("unique"));
    accepts(&call("local"));

    let app = |f: &str| format!("fn app(f: fn(Int) -> Int) -> Int {{ return f(1) + f(2); }} {}", main_fn(f));
    rejects(TYPE, &app("let g = fn[once](x: Int) => x; return app(g);"));
    accepts(&app("let g = fn[many](x: Int) => x; return app(g);"));
}

/// An aliased array must not become `unique` by passing through a container.
#[test]
fn a_component_keeps_its_mode() {
    for (former, make) in [("(T, Int)", "(E, 0)"), ("Array<T, 1>", "[E]"), ("Box<T>", "Box::Of(E)")] {
        let ty = |mode: &str| former.replace('T', &format!("{mode} Array<Int, 2> "));
        rejects(TYPE, &assign(&ty(""), &ty("unique")));
        accepts(&assign(&ty("unique"), &ty("")));

        let build = |param: &str| {
            let value = make.replace('E', "a");
            format!("fn f(a: {param} Array<Int, 2>) -> Int {{ let x: {} = {value}; return 0; }}", ty("unique"))
        };
        rejects(TYPE, &build(""));
        accepts(&build("unique"));
    }
    rejects(TYPE, &assign("Box<once fn(Int) -> Int>", "Box<fn(Int) -> Int>"));
    rejects(TYPE, &assign("Box<once Int>", "Box<Int>"));
}

#[test]
fn a_secret_component_stays_secret() {
    let pass = |from: &str, to: &str| {
        format!("fn g(y: {to}) -> Int {{ return 0; }} fn f(x: {from}) -> Int {{ return g(x); }}")
    };
    for (former, code) in [
        ("(T, Int)", TYPE),
        ("Box<T>", TYPE),
        ("Lazy<T>", TYPE),
        ("(Array<T, 2>, Int)", TYPE),
        // Hiding every element is the same as hiding the array.
        ("Array<T, 2>", "E-CT-SecretFlow"),
    ] {
        let ty = |t: &str| former.replace('T', t);
        rejects(code, &pass(&ty("secret Int"), &ty("Int")));
        accepts(&pass(&ty("Int"), &ty("secret Int")));
        accepts(&assign(&ty("Int"), &ty("secret Int")));
    }
    // A local may leave out `secret`, but stays secret.
    rejects(
        "E-CT-SecretBranch",
        "fn f(x: Array<secret Int, 2>) -> Int {
           let y: Array<Int, 2> = x; if y[0] > 0 { return 1; } return 0; }",
    );
    let app = "fn app(f: fn(Int) -> Int) -> Int { return f(1); } fn hide(x: Int) -> secret Int { return x; }";
    rejects(TYPE, &format!("{app} {}", main_fn("return app(hide);")));
    let capture = |k: &str| {
        format!(
            "fn app(f: local fn(Int) -> Int) -> Int {{ return f(1); }}
             fn g(k: {k}) -> secret Int {{ return app(|x: Int| x + k); }}"
        )
    };
    accepts(&capture("Int"));
    rejects(TYPE, &capture("secret Int"));
    rejects(
        "E-CT-SecretBranch",
        "fn app(f: fn(Int) -> secret Int) -> Int { if f(1) > 0 { return 1; } return 0; }",
    );
}

#[test]
fn integers_must_fit_the_width_they_are_used_at() {
    for (ty, max) in [("U8", 255_u128), ("U32", 4_294_967_295), ("U64", u128::from(u64::MAX))] {
        let lit = |n: u128| main_fn(&format!("let x: {ty} = {n}; return 0;"));
        accepts(&lit(max));
        rejects(TYPE, &lit(max + 1));
        rejects(TYPE, &main_fn(&format!("let x: {ty} = 0 - 1; return 0;")));
        rejects(TYPE, &assign("Nat", ty));
        accepts(&assign("{ v: Nat | v <= 200 }", ty));
    }
    accepts(&assign("U8", "U32"));
    rejects(TYPE, &assign("U32", "U8"));
    accepts("fn f(n: Nat) -> Int { if n < 256 { let x: U8 = n; } return 0; }");
    rejects(TYPE, "fn f(n: Nat) -> Int { if n < 257 { let x: U8 = n; } return 0; }");
    accepts("fn f(n: Int) -> Int { let x: U8 = n & 255; return 0; }");
    rejects(TYPE, "fn f(n: Int) -> Int { let x: U8 = n & 256; return 0; }");
}

/// Arithmetic on `U8` is typed `U8` without proving that it fits, so that type proves no bound.
#[test]
fn a_fixed_width_type_is_not_evidence_of_an_upper_bound() {
    rejects(PROOF, &main_fn("let x: U8 = 255; let y: { v: Int | v <= 255 } = x + 1; return y;"));
}

#[test]
fn array_lengths_must_be_equal() {
    let f = |given: &str, n: &str| format!("fn f(n: {given}, xs: local Array<Int, {n}>) -> Int {{ return need4(xs); }}");
    accepts(&f("Int", "4"));
    rejects(TYPE, &f("Int", "3"));
    rejects(PROOF, &f("Nat", "n"));
    accepts(&f("{ v: Int | v == 4 }", "n"));
    accepts(&f("{ v: Int | v == 3 }", "n + 1"));
    rejects(PROOF, &f("{ v: Int | v == 4 }", "n + 1"));
}

#[test]
fn a_length_that_names_nothing_is_some_length() {
    accepts(&assign("Array<Int, 3>", "Array<Int, some>"));
    accepts(&assign("Array<Int>", "Array<Int, some>"));
    rejects(PROOF, "fn f(xs: local Array<Int, some>) -> Int { return need4(xs); }");
    rejects(PROOF, "fn f(xs: local Array<Int>) -> Int { return need4(xs); }");
}

/// The `n` in a callee's signature is not the caller's, and a local `n` is not the signature's.
#[test]
fn an_unnamed_length_is_not_captured() {
    let make = "fn make() -> unique Array<Int, n> { return Array::fill(1, 0); }";
    rejects(PROOF, &format!("{make} fn f(n: {{ v: Int | v == 4 }}) -> Int {{ return need4(make()); }}"));
    rejects(PROOF, "fn f(xs: local Array<Int, n>) -> Int { let n: Int = 4; return need4(xs); }");
    accepts("fn any_len(xs: local Array<Int, n>) -> Int { return 0; } fn f(n: Int, xs: local Array<Int>) -> Int { return any_len(xs); }");
}

#[test]
fn a_length_can_be_learned_from_the_array() {
    let f = |cond: &str| format!("fn f(xs: local Array<Int>) -> Int {{ let n: Int = xs.len(); if {cond} {{ return need4(xs); }} return 0; }}");
    accepts(&f("n == 4"));
    rejects(PROOF, &f("n >= 4"));
    let pair = |len: &str| {
        format!(
            "fn make(n: Nat) -> unique Array<Int, n> {{ return Array::fill(n, 0); }}
             fn same(n: Nat, a: local Array<Int, n>, b: local Array<Int, n>) -> Int {{ return 0; }}
             fn f(xs: local Array<Int>, k: Nat) -> Int {{
               let ys = make({len}); return same(xs.len(), xs, ys); }}"
        )
    };
    accepts(&pair("xs.len()"));
    rejects(PROOF, &pair("k"));
}

#[test]
fn a_reassigned_array_may_have_another_length() {
    let f = |then: &str| {
        main_fn(&format!(
            "let mut xs: Array<Int> = [1, 2, 3, 4]; let n: Int = xs.len();
             if n == 4 {{ {then} return need4(xs); }} return 0;"
        ))
    };
    rejects(PROOF, &f("xs = [1];"));
    // A mutable array's length is not tracked at all, which is stricter than it has to be.
    rejects(PROOF, &f(""));
}

#[test]
fn a_filled_array_keeps_the_length_it_was_made_with() {
    let f = |make: &str, then: &str| main_fn(&format!("let mut m: Int = {make}; let xs = Array::fill(m, 0); m = {then}; return need4(xs);"));
    accepts(&f("4", "1"));
    rejects(TYPE, &f("1", "4"));
}

#[test]
fn branches_and_elements_are_joined() {
    let use_it = |expr: &str| main_fn(&format!("let t = {expr}; return need(t);"));
    rejects(PROOF, &use_it("match 2 { 1 => big(), _ => any() }"));
    rejects(PROOF, &main_fn("let xs = [big(), any()]; return need(xs[1]);"));
    accepts(&use_it("match 2 { 1 => big(), _ => big() }"));
    accepts(&main_fn("let t: { v: Int | v >= 99 } = match 2 { 1 => big(), _ => big() }; return t;"));
    rejects(TYPE, &use_it("match 2 { 1 => big(), _ => true }"));
}

/// Inferred type arguments keep no refinement, and every argument must fit the result.
#[test]
fn type_arguments_satisfy_every_argument() {
    let same = "fn same<T>(a: T, b: T) -> Box<T> { return Box::Of(b); }";
    accepts(&format!("{same} {}", main_fn("let b = same(big(), any()); return 0;")));
    rejects(TYPE, &format!("{same} {}", main_fn("let b = same(any(), true); return 0;")));
    rejects(
        PROOF,
        &format!("{same} {}", main_fn("return match same(big(), any()) { Box::Of(x) => need(x) };")),
    );
    let apply = "fn apply<T>(f: fn(T) -> Int, x: T) -> Int { return f(x); } fn nat(x: Nat) -> Int { return x; }";
    accepts(&format!("{apply} {}", main_fn("return apply(id, any());")));
    rejects(TYPE, &format!("{apply} {}", main_fn("return apply(nat, any());")));
}

#[test]
fn a_clause_accepts_everything_the_operation_passes() {
    let f = |x: &str, ret: &str| {
        format!(
            "fn main() -> Int {{ return provide a : Cap<Ask> with {{
               op ask(x: {x}) -> {ret} {{ return resume(1); }}
             }} in {{ perform a.ask(1) }}; }}"
        )
    };
    accepts(&f("Int", "Int"));
    rejects(PROOF, &f("{ v: Int | v >= 100 }", "Int"));
    rejects(TYPE, &f("Nat", "Int"));
    rejects(TYPE, &f("Int", "{ v: Int | v >= 0 }"));

    let secret = |param: &str| {
        format!(
            "effect Put : LinearOneShot {{ op put(k: secret Int) -> Int }}
             fn main() -> Int {{ return provide a : Cap<Put> with {{
               op put(k: {param}) -> Int {{ return resume(1); }}
             }} in {{ perform a.put(1) }}; }}"
        )
    };
    accepts(&secret("secret Int"));
    rejects(TYPE, &secret("Int"));
}

#[test]
fn stream_callables_accept_what_the_stream_yields() {
    let f = |rest: &str| format!("fn f(xs: Stream<Int>) -> Int {{ return xs |> {rest}; }}");
    accepts(&f("map(id) |> sum()"));
    rejects(PROOF, &f("map(need) |> sum()"));
    rejects(PROOF, &f("fold(100, |acc: { v: Int | v >= 100 }, x: Int| x)"));
    rejects(PROOF, &f("fold(1, |acc: { v: Int | v >= 100 }, x: Int| acc)"));
    accepts(&f("fold(100, |acc: { v: Int | v >= 100 }, x: Int| acc)"));
}

#[test]
fn messages_say_which_part_differs() {
    let report = check_source(&assign("(Int, (Int, Nat))", "(Int, (Int, { v: Int | v >= 100 }))"));
    let messages: Vec<&str> = report.diagnostics.iter().map(|d| d.message.as_str()).collect();
    assert!(
        matches!(messages[..], [m] if m.contains("tuple field 1, tuple field 1") && m.contains("v >= 100")),
        "{messages:?}"
    );
}

/// Every accepted program keeps its contracts when run. Each one moves an integer through a value
/// of one type into another and hands it to `need`, which traps if it is below 100.
#[test]
fn accepted_programs_keep_their_contracts() {
    let types = ["Int", "Nat", "{ v: Int | v >= 99 }", "{ v: Int | v >= 100 }", "{ v: Int | v == 100 }", "{ v: Int | v == 1 }"];
    // How to build a container from `E`, and how to take the value out of `c`.
    let formers = [
        ("T", "E", "c"),
        ("(T, Int)", "(E, 0)", "c.0"),
        ("Array<T, 2>", "[E, E]", "c[1]"),
        ("Array<T, 2>", "Array::fill(2, E)", "c[1]"),
        ("Box<T>", "Box::Of(E)", "match c { Box::Of(x) => x }"),
        ("Box<(Int, T)>", "Box::Of((0, E))", "match c { Box::Of(p) => p.1 }"),
    ];
    let mut programs = Vec::new();
    for (ty, make, take) in formers {
        for (a, b) in types.iter().flat_map(|a| types.iter().map(move |b| (a, b))) {
            for value in ["1", "99", "100"] {
                let (from, to) = (ty.replace('T', a), ty.replace('T', b));
                let make = make.replace('E', value);
                programs.push(format!("let d: {from} = {make}; let c: {to} = d; need({take})"));
                programs.push(format!("let d = {make}; let c: {to} = d; need({take})"));
                programs.push(format!("let c = match {value} {{ 1 => low(), _ => {value} }}; need(c)"));
                programs.push(format!(
                    "provide a : Cap<Ask> with {{ op ask(x: {b}) -> Int {{ return resume(need(x)); }} }}
                     in {{ let c: {a} = {value}; perform a.ask(c) }}"
                ));
            }
        }
    }
    programs.sort();
    programs.dedup();
    let (mut accepted, mut rejected) = (0, 0);
    for body in programs {
        let source = format!(
            "enum Box<T> {{ Of(T) }}
             effect Ask : LinearOneShot {{ op ask(x: {{ v: Int | v >= 99 }}) -> Int }}
             fn trap() -> Int {{ let z: Int = 0; return 1 / z; }}
             fn low() -> {{ v: Int | v == 1 }} {{ return 1; }}
             fn need(x: {{ v: Int | v >= 100 }}) -> Int {{
               if x < 100 {{ return trap(); }} return x; }}
             fn main() -> Int {{ {body} }}"
        );
        if !check_source(&source).diagnostics.is_empty() {
            rejected += 1;
            continue;
        }
        accepted += 1;
        let (fns, _) = build_fn_tables(&parse_program(&source).expect("parse"));
        let result = eval_fn_call_in_program("main", Vec::new(), &fns);
        assert!(result.is_ok(), "{result:?}\n{body}");
    }
    assert!(accepted >= 30 && rejected >= 300, "accepted {accepted}, rejected {rejected}");
}

/// A body that ends in `if` has no tail expression of its own; the branches hold its result.
#[test]
fn every_branch_of_a_final_if_is_the_result() {
    let f = |ret: &str, body: &str| format!("fn f(c: Bool) -> {ret} {{ {body} }}");
    let big = "{ v: Int | v >= 100 }";
    accepts(&f(big, "if c { 100 } else { if c { 200 } else { return 300; } }"));
    rejects(PROOF, &f(big, "if c { 1 } else { 100 }"));
    rejects(PROOF, &f(big, "if c { 100 } else { 1 }"));
    rejects(PROOF, &f(big, "if c { 100 } else { if c { 1 } else { 100 } }"));
    rejects(PROOF, &f(big, "if c { return 100; } else { 1 }"));
    rejects(TYPE, &f("Int", "if c { 1 } else { true }"));
    // A closure has no declared result, so its branches are joined.
    let closure = |a: &str, b: &str| {
        f(big, &format!("let g = |d: Bool| {{ if d {{ {a} }} else {{ {b} }} }}; return g(c);"))
    };
    rejects(PROOF, &closure("100", "1"));
    rejects(PROOF, &closure("big(1)", "1").replacen("fn f", "fn big(x: Int) -> { v: Int | v >= 100 } { return 100; } fn f", 1));
    rejects(TYPE, &closure("1", "true"));
}
