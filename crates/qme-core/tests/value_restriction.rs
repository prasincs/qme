//! Types and operands mean the values they had when written (issue #28, ADR-041).

use qme_core::lang::checker::check_source;
use qme_core::lang::{build_fn_tables, eval_fn_call_in_program, parse_program};

const CONTRACTS: &str = "
fn need(x: { v: Int | v >= 100 }) -> Int { return x; }
fn first(x: { v: Int | v >= 100 }, y: Int) -> Int { return x; }
";

fn errors(body: &str) -> Vec<String> {
    let report = check_source(&format!("{CONTRACTS}{body}"));
    report.diagnostics.into_iter().map(|d| d.code).collect()
}

#[track_caller]
fn accepts(body: &str) {
    assert_eq!(errors(body), Vec::<String>::new(), "should be accepted:\n{body}");
}

#[track_caller]
fn rejects(body: &str) {
    let errors = errors(body);
    assert!(
        errors.iter().any(|e| e == "E-SMT-RefinementFailed"),
        "should break a refinement, got {errors:?}:\n{body}"
    );
}

/// `n` starts at 1 and a later operand sets it to 100.
#[test]
fn an_operand_keeps_the_value_it_was_read_with() {
    let main = |expr: &str| format!("fn main() -> Int {{ let mut n: Int = 1; return {expr}; }}");
    rejects(&main("first(n, { n = 100; 1 })"));
    rejects(&main("first(n + 1, { n = 100; 1 })"));
    accepts(&main("first(n + 99, { n = 0; 1 })"));
}

#[test]
fn every_kind_of_call_keeps_operand_values() {
    rejects(
        "enum E { K({ v: Int | v >= 100 }, Int) }
         fn main() -> Int {
           let mut n: Int = 1;
           let e: E = E::K(n, { n = 100; 1 });
           return match e { E::K(a, b) => a }; }",
    );
    rejects(
        "fn main() -> Int {
           let f = |x: { v: Int | v >= 100 }, y: Int| x;
           let mut n: Int = 1;
           return f(n, { n = 100; 1 }); }",
    );
    rejects(
        "effect Ask : LinearOneShot { op ask(x: { v: Int | v >= 100 }, y: Int) -> Int }
         fn main() -> Int {
           let mut n: Int = 1;
           return provide a : Cap<Ask> with {
             op ask(x: Int, y: Int) -> Int { return resume(x); }
           } in { perform a.ask(n, { n = 100; 1 }) }; }",
    );
}

#[test]
fn an_operand_survives_a_handler_that_assigns_it() {
    let main = |start: i32| {
        format!(
            "effect Tick : LinearOneShot {{ op tick() -> Int }}
             fn main() -> Int {{
               let mut n: Int = {start};
               return provide t : Cap<Tick> with {{
                 op tick() -> Int {{ n = 100; return resume(1); }}
               }} in {{ first(n, perform t.tick()) }}; }}"
        )
    };
    rejects(&main(1));
}

#[test]
fn a_type_keeps_the_value_it_was_written_with() {
    let main = |start: i32, then: &str| {
        format!(
            "fn main() -> Int {{
               let mut m: Int = {start};
               let i: {{ v: Int | v >= m }} = {start};
               {then}
               return need(i); }}"
        )
    };
    rejects(&main(1, "m = 100;"));
    rejects(&main(1, "while m < 100 { m = m + 1; }"));
    accepts(&main(100, "m = 1;"));
}

#[test]
fn a_signature_means_the_parameters_as_passed() {
    let f = |body: &str| format!("fn f(len: Int) -> {{ v: Int | v >= len }} {{ {body} }}");
    rejects(&f("len = 0; return 0;"));
    rejects(&f("len = 0; 0"));
    accepts(&f("let k: Int = len; len = 0; return k;"));
}

#[test]
fn a_reassigned_parameter_keeps_its_own_type() {
    let errors = errors("fn f(len: Nat) -> { v: Int | v >= len } { let k: Int = len; len = 0 - 1; return k; }");
    assert_eq!(errors, ["E-Type-Mismatch"]);
}

#[test]
fn handler_and_closure_parameters_are_covered_too() {
    rejects(
        "effect T : LinearOneShot { op t(lim: Int, x: { v: Int | v >= lim }) -> Int }
         fn main() -> Int {
           return provide h : Cap<T> with {
             op t(lim: Int, x: { v: Int | v >= lim }) -> Int { lim = 100; return resume(need(x)); }
           } in { perform h.t(1, 1) }; }",
    );
    rejects(
        "fn main() -> Int {
           let f = |lim: Int, x: { v: Int | v >= lim }| { lim = 100; need(x) };
           return f(1, 1); }",
    );
}

#[test]
fn a_condition_that_changes_what_it_read_states_no_fact() {
    let main = |rest: &str| format!("fn main() -> Int {{ let mut n: Int = 100; {rest} }}");
    rejects(&main("if n >= 100 && { n = 1; true } { return need(n); } return 100;"));
    rejects(&main("while n >= 100 && { n = 1; true } { return need(n); } return 100;"));
    rejects(&main("return match 1 { x if n >= 100 && { n = 1; true } => need(n), _ => 100 };"));
    accepts(&main("if { n = 200; true } && n >= 150 { return need(n); } return 100;"));
    accepts(&main("if n >= 100 && { let m: Int = 1; m >= 1 } { return need(n); } return 100;"));
}

#[test]
fn the_right_side_of_a_short_circuit_may_not_run() {
    let main = |cond: &str| {
        format!("fn main() -> Int {{ let mut n: Int = 1; let c: Bool = {cond}; return need(n); }}")
    };
    rejects(&main("n >= 100 && { n = 100; true }"));
    rejects(&main("n < 100 || { n = 100; true }"));

    let errors = errors(
        "fn open(x: Int) -> 1 once Int { return x; }
         fn close(x: 1 once Int) -> Int { return x; }
         fn main() -> Int {
           let t: 1 once Int = open(1);
           let c: Bool = false && close(t) >= 0;
           return 0; }",
    );
    assert!(errors.iter().any(|e| e == "E-QTT-LinearDrop"), "{errors:?}");
}

#[test]
fn introduced_names_stay_out_of_reports() {
    let report = check_source(&format!(
        "{CONTRACTS}fn main() -> Int {{
           let mut n: Int = 1;
           let i: {{ v: Int | v >= n }} = 1;
           return first(n + i, {{ n = 2; 1 }}); }}"
    ));
    let main = report.functions.iter().find(|f| f.name == "main").expect("main");
    let bindings: Vec<&str> = main.bindings.iter().map(|(name, ..)| name.as_str()).collect();
    assert_eq!(bindings, ["n", "i"]);
    let message = &report.diagnostics[0].message;
    assert!(message.contains("violated by `(n + i)`") && message.is_ascii(), "{message:?}");
}

const VARIABLES: [&str; 2] = ["a", "b"];
const VALUES: [&str; 4] = ["1", "100", "a", "b"];

/// Every small expression whose last operand assigns a variable, directly or through a handler.
fn expressions() -> Vec<String> {
    let mut effects = vec!["perform t.tick()".to_string()];
    for v in VARIABLES {
        for x in VALUES {
            effects.extend(["1", "100"].map(|y| format!("{{ {v} = {x}; {y} }}")));
        }
    }
    let mut out = VALUES.map(String::from).to_vec();
    for x in VALUES {
        for e in &effects {
            out.push(format!("({x} + {e})"));
            out.push(format!("first({x}, {e})"));
            out.push(format!("pick({x}, {e})"));
        }
    }
    out
}

fn statements() -> Vec<String> {
    let mut out = Vec::new();
    for e in expressions() {
        out.push(format!("let _e: Int = {e};"));
        out.extend(VARIABLES.map(|v| format!("let k: {{ v: Int | v >= {v} }} = {e};")));
    }
    for v in VARIABLES {
        for x in VALUES {
            for op in ["&&", "||"] {
                let cond = format!("{v} >= 100 {op} {{ {v} = {x}; true }}");
                out.push(format!("if {cond} {{ let _e: Int = need({v}); }}"));
                out.push(format!("if {cond} {{ }} let _e: Int = need({v});"));
            }
        }
    }
    out
}

/// Every accepted program keeps its contracts when run. `need` and `first` check theirs again at
/// run time and trap on a violation.
#[test]
fn accepted_programs_keep_their_contracts() {
    let (mut accepted, mut rejected) = (0, 0);
    for statement in statements() {
        let source = format!(
            "effect Tick : LinearOneShot {{ op tick() -> Int }}
             fn trap() -> Int {{ let z: Int = 0; return 1 / z; }}
             fn need(x: {{ v: Int | v >= 100 }}) -> Int {{
               if x < 100 {{ return trap(); }} return x; }}
             fn first(x: {{ v: Int | v >= 100 }}, y: Int) -> Int {{ return need(x); }}
             fn pick(lo: Int, x: Int) -> {{ v: Int | v >= lo }} {{
               if x >= lo {{ return x; }} return lo; }}
             fn main() -> Int {{
               let mut a: Int = 100;
               let mut b: Int = 1;
               let k: Int = 100;
               return provide t : Cap<Tick> with {{
                 op tick() -> Int {{ a = 1; return resume(1); }}
               }} in {{ {statement} b = 100; need(k) }}; }}"
        );
        if !check_source(&source).diagnostics.is_empty() {
            rejected += 1;
            continue;
        }
        accepted += 1;
        let (fns, _) = build_fn_tables(&parse_program(&source).expect("parse"));
        let result = eval_fn_call_in_program("main", Vec::new(), &fns);
        assert!(result.is_ok(), "{result:?}\n{statement}");
    }
    assert!(accepted >= 100 && rejected >= 100, "accepted {accepted}, rejected {rejected}");
}
