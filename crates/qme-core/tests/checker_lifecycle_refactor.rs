//! Lifecycle of a resource binding (live, deferred, consumed, frozen) and the scopes that must not
//! outlive their bodies (loops, regions, handlers), pinned as exact diagnostic-code sequences.

use qme_core::lang::checker::check_source;

const PRELUDE: &str = "
effect Abort : AbortiveOneShot { op fail(code: Int) -> () }
effect Ask : LinearOneShot { op ask() -> Int }
extern fn close(h: 1 once Int) -> ();
extern fn eat(a: unique Array<Int>) -> ();
";

const LINEARITY: &str = "E-QTT-Linearity";
const DROP: &str = "E-QTT-LinearDrop";
const LOOP: &str = "E-QTT-LinearLoop";
const CFL: &str = "E-CFL-Violation";
const CAPTURE: &str = "E-Mode-Capture";
const MOVED: &str = "E-Mode-UniqueViolation";
const FROZEN: &str = "E-Mode-BorrowFrozen";
const NO_LOOP: &str = "E-Control-OutsideLoop";

/// Checks `fn f<sig> { <body> }` for each case against the exact codes, in order.
fn expect(cases: &[(&str, &str, &[&str])]) {
    for (sig, body, want) in cases {
        let report = check_source(&format!("{PRELUDE}fn f{sig} {{ {body} }}"));
        let got: Vec<&str> = report.diagnostics.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(&got, want, "fn f{sig} {{ {body} }}\n{:#?}", report.diagnostics);
    }
}

#[test]
fn linear_binding_is_consumed_exactly_once() {
    let one = "(h: 1 once Int) -> ()";
    let cond = "(h: 1 once Int, c: Bool) -> ()";
    expect(&[
        (one, "close(h); return ();", &[]),
        (one, "close(h); close(h); return ();", &[LINEARITY]),
        (one, "", &[LINEARITY]),
        (one, "return ();", &[DROP, LINEARITY]),
        ("(h: Aff Int) -> ()", "return ();", &[]),
        ("(h: Aff Int) -> ()", "let a = h; let b = h; return ();", &[LINEARITY]),
        ("(h: Rel Int) -> ()", "let a = h; let b = h; return ();", &[]),
        ("(h: Rel Int) -> ()", "", &[LINEARITY]),
        (cond, "if c { close(h); } else { close(h); } return ();", &[]),
        (cond, "if c { close(h); } else { close(h); } close(h); return ();", &[LINEARITY]),
        (cond, "if c { close(h); return (); } close(h); return ();", &[]),
        (cond, "if c { close(h); } return ();", &[DROP, LINEARITY]),
        (cond, "match c { true => { close(h) } false => { close(h) } }", &[]),
        (cond, "match c { true => { close(h) } false => { () } }", &[LINEARITY]),
    ]);
}

#[test]
fn assignment_makes_a_consumed_binding_live_again() {
    expect(&[
        (
            "(a: 1 once Int, b: 1 once Int) -> ()",
            "let mut h: 1 once Int = a; close(h); h = b; close(h); return ();",
            &[],
        ),
        (
            "(a: 1 once Int) -> ()",
            "let mut h: 1 once Int = a; close(h); close(h); return ();",
            &[LINEARITY],
        ),
    ]);
}

#[test]
fn defer_covers_a_live_binding_only_inside_its_body() {
    let sig = "(h: 1 once Int, a: Cap<Abort>) -> () ! Abort";
    expect(&[
        (sig, "defer h => close(h) { let _ = perform a.fail(1); close(h); return (); }", &[]),
        (sig, "defer h => close(h) { close(h); let _ = perform a.fail(1); return (); }", &[CFL]),
        (
            sig,
            "defer h => close(h) { let x = 1; } let _ = perform a.fail(1); close(h); return ();",
            &[CFL],
        ),
        (sig, "let _ = perform a.fail(1); close(h); return ();", &[CFL]),
        (sig, "close(h); let _ = perform a.fail(1); return ();", &[]),
        (sig, "defer h => close(h) { return (); }", &[DROP, LINEARITY]),
    ]);
}

#[test]
fn local_provide_consumes_what_its_abort_path_cleaned_up() {
    let sig = "(h: 1 once Int) -> ()";
    expect(&[
        (
            sig,
            "provide a : Cap<Abort> { defer h => close(h) { let _ = perform a.fail(1); close(h); } }; return ();",
            &[],
        ),
        (
            sig,
            "provide a : Cap<Abort> { defer h => close(h) { let _ = perform a.fail(1); } }; close(h); return ();",
            &[CFL, LINEARITY],
        ),
    ]);
}

#[test]
fn once_thunks_and_closures_consume_their_captures() {
    let sig = "(h: 1 once Int) -> ()";
    let arr = "() -> ()";
    expect(&[
        (sig, "let t: 1 once Lazy<()> = lazy { close(h) }; force(t); return ();", &[]),
        (
            sig,
            "let t: 1 once Lazy<()> = lazy { close(h) }; force(t); close(h); return ();",
            &[LINEARITY],
        ),
        (sig, "let t = lazy { close(h) }; close(h); return ();", &[CAPTURE]),
        (
            arr,
            "let a: unique Array<Int, 4> = Array::fill(4, 0); let t: 1 once Lazy<()> = lazy { eat(a) }; force(t); eat(a); return ();",
            &[MOVED, MOVED],
        ),
    ]);
}

#[test]
fn loops_cannot_consume_outer_resources() {
    let sig = "(h: 1 once Int, c: Bool) -> ()";
    let arr = "(c: Bool) -> ()";
    for head in ["for i in 0..2", "while c", "loop"] {
        let body = format!("{head} {{ close(h); }} return ();");
        expect(&[(sig, &body, &[LOOP, DROP, LINEARITY])]);
        let fill = "let mut a: unique Array<Int, 4> = Array::fill(4, 0);";
        let body = format!("{fill} {head} {{ eat(a); }} return ();");
        expect(&[(arr, &body, &[MOVED])]);
        let body = format!("{fill} {head} {{ eat(a); a = Array::fill(4, 0); }} eat(a); return ();");
        expect(&[(arr, &body, &[])]);
    }
}

#[test]
fn leaving_an_iteration_early_drops_only_body_local_resources() {
    let sig = "(n: Int, h: 1 once Int) -> ()";
    expect(&[
        (
            sig,
            "for i in 0..n { let k: 1 once Int = i; if i == 2 { close(k); break; } close(k); } close(h); return ();",
            &[],
        ),
        (
            sig,
            "for i in 0..n { let k: 1 once Int = i; if i == 2 { break; } close(k); } close(h); return ();",
            &[DROP],
        ),
        // The inner loop's scope is gone by the time the outer loop's `continue` is checked.
        (
            sig,
            "while true { let k: 1 once Int = n; for i in 0..n { let z = i; } continue; } close(h); return ();",
            &[DROP, LINEARITY],
        ),
    ]);
}

#[test]
fn early_exits_leave_no_scope_behind() {
    let fill = "let mut b: unique Array<Int, 4> = Array::fill(4, 0);";
    let borrow = "let v: local Array<Int> = b.borrow(r);";
    let sig = "(c: Bool) -> ()";
    let cases: [(String, &[&str]); 6] = [
        (format!("{fill} region r {{ {borrow} }} b[0] = 1; return ();"), &[]),
        (format!("{fill} region r {{ {borrow} b[0] = 1; }} return ();"), &[FROZEN]),
        (
            format!(
                "{fill} region r {{ {borrow} region s {{ let w: local Array<Int> = b.borrow(s); }} b[0] = 1; }} return ();"
            ),
            &[FROZEN],
        ),
        (
            format!(
                "{fill} for i in 0..3 {{ region r {{ {borrow} if c {{ return (); }} if i == 1 {{ break; }} }} b[0] = 1; }} return ();"
            ),
            &[],
        ),
        ("for i in 0..3 { for j in 0..3 { break; } break; } continue;".into(), &[NO_LOOP]),
        ("loop { region r { if c { return (); } } } break;".into(), &[NO_LOOP]),
    ];
    for (body, want) in &cases {
        expect(&[(sig, body, want)]);
    }
}

#[test]
fn resume_is_counted_per_handler_path() {
    let clause = |body: &str| {
        format!(
            "return provide a : Cap<Ask> with {{ op ask() -> Int {{ {body} }} }} in {{ perform a.ask() }};"
        )
    };
    let cases: [(String, &[&str]); 5] = [
        (clause("resume(1)"), &[]),
        (clause("for i in 0..2 { let k = i; } resume(1)"), &[]),
        (clause("for i in 0..2 { resume(1); } 1"), &[CFL]),
        (clause("resume(1); resume(2)"), &[CFL]),
        (clause("if c { resume(1) } else { resume(2) }"), &[]),
    ];
    for (body, want) in &cases {
        expect(&[("(c: Bool) -> Int", body, want)]);
    }
}
