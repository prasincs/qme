//! Linearity, uniqueness and scope tracking across branches, shadowing, reassignment, deferred
//! bodies and regions (`specs/core_qme_calculus.md` §2.3, §3.1, §4.3). Every unsound program sits
//! next to the sound neighbour that must stay accepted.

use qme_core::lang::checker::check_source;

const PRELUDE: &str = "
effect Abort : AbortiveOneShot { op fail(code: Int) -> () }
effect Ask : LinearOneShot { op ask() -> Int }
effect Pick : Multishot { op pick() -> Bool }
enum H { Open(Int), Shut }
extern fn close(h: 1 once Int) -> ();
extern fn closes(h: 1 once Int) -> Bool;
extern fn eat(a: unique Array<Int>) -> ();
extern fn see(a: Array<Int>) -> ();
";

const LINEARITY: &str = "E-QTT-Linearity";
const DROP: &str = "E-QTT-LinearDrop";
const LOOP: &str = "E-QTT-LinearLoop";
const CFL: &str = "E-CFL-Violation";
const CAPTURE: &str = "E-Mode-Capture";
const MOVED: &str = "E-Mode-UniqueViolation";
const ALIASED: &str = "E-Mode-AliasedMutation";
const FROZEN: &str = "E-Mode-BorrowFrozen";
const NO_LOOP: &str = "E-Control-OutsideLoop";
const REFUTED: &str = "E-SMT-Refuted";

const ONE: &str = "(h: 1 once Int, c: Bool) -> ()";
const AFF: &str = "(h: Aff Int, c: Bool) -> Int";
const TWO: &str = "(a: 1 once Int, b: 1 once Int, c: Bool) -> ()";
const ABORT: &str = "(h: 1 once Int, c: Bool, a: Cap<Abort>) -> () ! Abort";
const PICK: &str = "(h: 1 once Int, p: Cap<Pick>) -> () ! Pick";
const FILL: &str = "let mut b: unique Array<Int, 4> = Array::fill(4, 0);";

fn codes(sig: &str, body: &str) -> Vec<String> {
    let report = check_source(&format!("{PRELUDE}fn f{sig} {{ {body} }}"));
    report.diagnostics.into_iter().map(|d| d.code).collect()
}

/// `want == None` means accepted; otherwise the code must be reported. All cases are evaluated
/// before failing, so one run shows every disagreement.
fn expect(cases: &[(&str, &str, Option<&str>)]) {
    let mut wrong = Vec::new();
    for (sig, body, want) in cases {
        let got = codes(sig, body);
        let ok = match want {
            None => got.is_empty(),
            Some(code) => got.iter().any(|c| c == code),
        };
        if !ok {
            wrong.push(format!("want {want:?}, got {got:?}: fn f{sig} {{ {body} }}"));
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

#[test]
fn a_use_after_a_conditional_use_is_rejected() {
    expect(&[
        (ONE, "if c { close(h); } close(h); return ();", Some(LINEARITY)),
        (ONE, "if c { close(h); } else { } close(h); return ();", Some(LINEARITY)),
        (ONE, "if c { } else { close(h); } close(h); return ();", Some(LINEARITY)),
        (ONE, "match c { true => { close(h) } false => { () } } close(h); return ();", Some(LINEARITY)),
        (ONE, "if c { if c { close(h); } } else { close(h); } close(h); return ();", Some(LINEARITY)),
        (ONE, "if c { return close(h); } else { close(h); } close(h); return ();", Some(LINEARITY)),
        (ONE, "if c { close(h); } else { close(h); return (); } close(h); return ();", Some(LINEARITY)),
        (ONE, "if c { close(h); } return ();", Some(DROP)),
        (ONE, "if c { return (); } close(h); return ();", Some(DROP)),
        (AFF, "if c { let a = h; } let b = h; return 0;", Some(LINEARITY)),
        (AFF, "if c { return 1; } else { let a = h; } let b = h; return 0;", Some(LINEARITY)),
        // Sound neighbours.
        (ONE, "if c { close(h); } else { close(h); } return ();", None),
        (ONE, "if c { close(h); return (); } close(h); return ();", None),
        (ONE, "if c { close(h); return (); } else { close(h); } return ();", None),
        (ONE, "if c { close(h); return (); } else { close(h); return (); }", None),
        (ONE, "if c { close(h); return (); } else { } close(h); return ();", None),
        (ONE, "match c { true => { close(h); return (); } false => { () } } close(h); return ();", None),
        (ONE, "if c { region r { close(h); return (); } } close(h); return ();", None),
        (AFF, "if c { let a = h; } return 0;", None),
        (AFF, "if c { let a = h; return 1; } let b = h; return 0;", None),
    ]);
}

#[test]
fn short_circuit_and_guards_consume_only_on_some_paths() {
    let b = "(h: 1 once Int, c: Bool) -> Bool";
    expect(&[
        (b, "let x = c && closes(h); return x;", Some(DROP)),
        (b, "let x = c || closes(h); close(h); return x;", Some(LINEARITY)),
        (b, "return match c { true if closes(h) => { true } _ => { close(h); false } };", Some(LINEARITY)),
        (b, "let x = closes(h) && c; return x;", None),
        (b, "return match closes(h) { true if c => { true } _ => { false } };", None),
    ]);
}

#[test]
fn abort_after_a_conditional_use_is_rejected() {
    expect(&[
        (
            ABORT,
            "defer h => close(h) { if c { close(h); } let _ = perform a.fail(1); close(h); return (); }",
            Some(CFL),
        ),
        (ABORT, "if c { close(h); } let _ = perform a.fail(1); return ();", Some(CFL)),
        (
            ABORT,
            "defer h => close(h) { if c { let _ = perform a.fail(1); } close(h); return (); }",
            None,
        ),
        (
            ABORT,
            "defer h => close(h) { if c { close(h); return (); } let _ = perform a.fail(1); close(h); return (); }",
            None,
        ),
    ]);
}

#[test]
fn a_local_abort_handler_sees_the_state_at_the_perform() {
    let sig = "(h: Aff Int, c: Bool) -> ()";
    expect(&[
        // The abort path skips `h = 5`, so `h` is still consumed when the handler resumes.
        (
            sig,
            "let mut k: Aff Int = h; let x = k; provide a : Cap<Abort> { let _ = perform a.fail(1); k = 5; }; let y = k; return ();",
            Some(LINEARITY),
        ),
        // The abort path reaches the code after `provide` even though the body always returns.
        (
            ONE,
            "if c { provide a : Cap<Abort> { defer h => close(h) { let _ = perform a.fail(1); close(h); return (); } }; } close(h); return ();",
            Some(LINEARITY),
        ),
        (
            ONE,
            "provide a : Cap<Abort> { defer h => close(h) { let _ = perform a.fail(1); close(h); } }; return ();",
            None,
        ),
    ]);
}

#[test]
fn loops_must_leave_outer_resources_as_they_found_them() {
    expect(&[
        (ONE, "for i in 0..2 { if c { close(h); } } return ();", Some(LOOP)),
        (ONE, "while closes(h) { let x = 1; } return ();", Some(LOOP)),
        (ONE, "loop { if c { close(h); break; } } close(h); return ();", Some(LOOP)),
        (ONE, "for i in 0..2 { if c { close(h); continue; } } return ();", Some(LOOP)),
        (ONE, "let mut k: 1 once Int = h; close(k); for i in 0..2 { k = i; } close(k); return ();", Some(LOOP)),
        // Aliased on the way out of the loop only.
        ("(c: Bool) -> ()", &format!("{FILL} loop {{ if c {{ see(b); break; }} }} b[0] = 1; return ();"), Some(ALIASED)),
        // Zero iterations leave `b` moved.
        ("(n: Int) -> ()", &format!("{FILL} eat(b); for i in 0..n {{ b = Array::fill(4, 0); }} eat(b); return ();"), Some(MOVED)),
        // Sound neighbours.
        (ONE, "for i in 0..2 { if c { close(h); return (); } } close(h); return ();", None),
        (ONE, "for i in 0..3 { if i == 1 { break; } } close(h); return ();", None),
        (ONE, "for i in 0..3 { let k: 1 once Int = i; if c { close(k); continue; } close(k); } close(h); return ();", None),
        (ONE, "let mut k: 1 once Int = h; for i in 0..2 { close(k); k = i; } close(k); return ();", None),
        ("(c: Bool) -> ()", &format!("{FILL} eat(b); loop {{ b = Array::fill(4, 0); if c {{ break; }} }} eat(b); return ();"), None),
    ]);
}

#[test]
fn shadowing_neither_discharges_nor_revives_the_outer_binding() {
    let none = "() -> ()";
    expect(&[
        (ONE, "let h = 3; return ();", Some(LINEARITY)),
        (ONE, "region r { let h = 3; } return ();", Some(LINEARITY)),
        (ONE, "for i in 0..2 { let h = 3; } return ();", Some(LINEARITY)),
        (ONE, "for h in 0..2 { let x = h; } return ();", Some(LINEARITY)),
        (ONE, "if c { let h = 3; return (); } close(h); return ();", Some(DROP)),
        (ONE, "close(h); region r { let h = 3; } close(h); return ();", Some(LINEARITY)),
        (ONE, "close(h); if c { let h = 3; } else { let h = 4; } close(h); return ();", Some(LINEARITY)),
        (ONE, "if c { let h = 3; } else { close(h); } return ();", Some(DROP)),
        (ONE, "let (h, k) = (1, 2); return ();", Some(LINEARITY)),
        (ABORT, "let h = 3; let _ = perform a.fail(1); return ();", Some(CFL)),
        (
            none,
            "let a: Array<Int, 4> = Array::fill(4, 0); region r { let a = 1; } a[0] = 1; return ();",
            Some(ALIASED),
        ),
        // A shadowed resource is still live across a multishot `perform`; a moved one is not.
        (PICK, "region r { let h = 3; let x = perform p.pick(); } close(h); return ();", Some(CFL)),
        (
            PICK,
            "close(h); let a: unique Array<Int, 4> = Array::fill(4, 0); eat(a); let a = 3; let x = perform p.pick(); return ();",
            None,
        ),
        // `x` still aliases the shadowed `a`.
        (
            none,
            "let a: unique Array<Int, 4> = Array::fill(4, 0); let x = a; region r { let a = 1; eat(x); } eat(a); return ();",
            Some(MOVED),
        ),
        // Sound neighbours.
        (ONE, "let c = 3; close(h); return ();", None),
        (ONE, "region r { let c = 3; } if c { close(h); } else { close(h); } return ();", None),
        (ONE, "close(h); region r { let h = 3; let x = h; } return ();", None),
        (ONE, "close(h); let h: 1 once Int = 4; close(h); return ();", None),
        (ONE, "region r { let h = 3; let x = h; } close(h); return ();", None),
        (ONE, "let h: 1 once Int = h; close(h); return ();", None),
        (
            none,
            "let a: unique Array<Int, 4> = Array::fill(4, 0); region r { let a = 1; } a[0] = 1; return ();",
            None,
        ),
    ]);
}

#[test]
fn solver_facts_do_not_survive_a_change_of_binding() {
    let none = "() -> ()";
    let n = "(n: H) -> ()";
    expect(&[
        (none, "let x = 3; region r { let x = 5; } proof { assert x == 5; } return ();", Some(REFUTED)),
        (none, "let x: Nat = 3; let x: Int = 0 - 5; proof { assert x >= 0; } return ();", Some(REFUTED)),
        (none, "let x = 3; let x = x + 1; proof { assert x == 100; } return ();", Some(REFUTED)),
        ("(x: Int) -> ()", "for x in 0..x { proof { assert 1 == 2; } } return ();", Some(REFUTED)),
        (n, "let x = 3; match n { H::Open(x) => { proof { assert x == 3; } } _ => { () } } return ();", Some(REFUTED)),
        (none, "let x = 3; let g = |x: Int| { proof { assert x == 3; } x }; return ();", Some(REFUTED)),
        // Sound neighbours.
        (none, "let x = 3; region r { let x = 5; proof { assert x == 5; } } return ();", None),
        ("(n: Nat) -> ()", "region r { let n: Int = 0 - 1; } proof { assert n >= 0; } return ();", None),
        (n, "let x = 3; match n { H::Open(y) => { proof { assert x == 3; } } _ => { () } } return ();", None),
    ]);
}

#[test]
fn pattern_variables_do_not_stand_in_for_outer_bindings() {
    let sig = "(h: 1 once Int, n: H) -> ()";
    expect(&[
        (sig, "match n { H::Open(h) => { let x = h; } H::Shut => { close(h); } } return ();", Some(DROP)),
        (sig, "match n { H::Open(h) => { let x = h; } _ => { let y = 1; } } return ();", Some(DROP)),
        (sig, "close(h); match n { H::Open(h) => { let x = h; } _ => { () } } close(h); return ();", Some(LINEARITY)),
        (sig, "match n { H::Open(h) => { let x = h; } _ => { () } } close(h); return ();", None),
        (sig, "match n { H::Open(k) => { close(h); } H::Shut => { close(h); } } return ();", None),
    ]);
}

#[test]
fn reassignment_keeps_every_value_accounted_for() {
    expect(&[
        (TWO, "let mut h: 1 once Int = a; h = b; close(h); return ();", Some(DROP)),
        (TWO, "let mut h: 1 once Int = a; if c { close(h); } h = b; close(h); return ();", Some(DROP)),
        (TWO, "let mut h: 1 once Int = a; close(h); h = b; return ();", Some(DROP)),
        (TWO, "let mut h: 1 once Int = a; close(h); if c { h = b; } else { close(b); } return ();", Some(DROP)),
        (
            TWO,
            "let mut h: 1 once Int = a; close(h); let t: 1 once Lazy<()> = lazy { h = b; }; force(t); return ();",
            Some(CAPTURE),
        ),
        // Sound neighbours.
        (TWO, "let mut h: 1 once Int = a; close(h); h = b; close(h); return ();", None),
        (TWO, "let mut h: 1 once Int = a; close(h); if c { h = b; close(h); } else { close(b); } return ();", None),
        (TWO, "let mut h: 1 once Int = a; if c { close(h); h = b; } else { close(b); } close(h); return ();", None),
        ("(a: Aff Int) -> ()", "let mut h: Aff Int = a; h = 2; return ();", None),
        ("(a: Int) -> ()", "let mut h = a; h = 2; h = 3; return ();", None),
    ]);
}

#[test]
fn once_bodies_consume_their_captures_on_every_path() {
    expect(&[
        (
            ONE,
            "let t: 1 once Lazy<()> = lazy { if c { close(h); } }; force(t); return ();",
            Some(LINEARITY),
        ),
        (
            ONE,
            "let t: 1 once Lazy<()> = lazy { if c { close(h); } else { close(h); } }; force(t); return ();",
            None,
        ),
    ]);
}

#[test]
fn break_and_continue_stop_at_a_deferred_body() {
    let none = "() -> ()";
    let handler = |clause: &str| {
        format!(
            "for i in 0..3 {{ let x = provide a : Cap<Ask> with {{ op ask() -> Int {{ {clause} }} }} in {{ perform a.ask() }}; }} return ();"
        )
    };
    expect(&[
        (none, "for i in 0..3 { let t = lazy { break; 1 }; } return ();", Some(NO_LOOP)),
        (none, "for i in 0..3 { let t = lazy { continue; 1 }; } return ();", Some(NO_LOOP)),
        (none, "for i in 0..3 { let t = thunk({ break; 1 }); } return ();", Some(NO_LOOP)),
        (none, "while true { let g = |x: Int| { break; x }; } return ();", Some(NO_LOOP)),
        (none, &handler("break; resume(1)"), Some(NO_LOOP)),
        (none, &handler("break; 7"), Some(NO_LOOP)),
        (
            ABORT,
            "for i in 0..3 { defer h => { close(h); break; } { let x = 1; } } close(h); return ();",
            Some(NO_LOOP),
        ),
        // Sound neighbours.
        (none, "for i in 0..3 { break; } return ();", None),
        (none, "for i in 0..3 { region r { if i == 1 { break; } } } return ();", None),
        (none, "for i in 0..3 { let t = lazy { for j in 0..2 { break; } 1 }; } return ();", None),
        (none, &handler("for j in 0..2 { break; } resume(1)"), None),
        // A deferred body that leaves does not make the code after it unreachable.
        (ONE, "if c { let g = |x: Int| { x }; close(h); } else { close(h); } return ();", None),
    ]);
}

#[test]
fn a_region_freezes_until_that_region_ends() {
    let sig = "(c: Bool) -> ()";
    let region = |inner: &str, after: &str| {
        format!("{FILL} region r {{ let v: local Array<Int> = b.borrow(r); {inner} }} {after} return ();")
    };
    let inner_if = "if c { let w: local Array<Int> = b.borrow(s); }";
    expect(&[
        (sig, &region(&format!("region s {{ {inner_if} }} b[0] = 1;"), ""), Some(FROZEN)),
        (sig, &region(&format!("region s {{ {inner_if} b[0] = 1; }}"), ""), Some(FROZEN)),
        (
            sig,
            &format!("{FILL} region r {{ let v: local Array<Int> = match c {{ true => {{ b.borrow(r) }} false => {{ b.borrow(r) }} }}; b[0] = 1; }} return ();"),
            Some(FROZEN),
        ),
        (sig, &region("let b = 1;", "region q { let u: local Array<Int> = b.borrow(q); b[0] = 1; }"), Some(FROZEN)),
        // The borrow names the outer region, so the inner one does not release it.
        (
            sig,
            &format!("{FILL} region r {{ region s {{ let v: local Array<Int> = b.borrow(r); }} b[0] = 1; }} return ();"),
            Some(FROZEN),
        ),
        // Sound neighbours.
        (sig, &region(&format!("region s {{ {inner_if} }}"), "b[0] = 1;"), None),
        (sig, &region("let b = 1;", "b[0] = 1;"), None),
        (
            sig,
            &format!("{FILL} region r {{ region s {{ let v: local Array<Int> = b.borrow(s); }} b[0] = 1; }} return ();"),
            None,
        ),
        (
            sig,
            &format!("{FILL} for i in 0..3 {{ region r {{ let v: local Array<Int> = b.borrow(r); if c {{ break; }} }} }} b[0] = 1; return ();"),
            None,
        ),
    ]);
}
