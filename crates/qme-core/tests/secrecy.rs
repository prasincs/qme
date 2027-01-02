//! A `secret` value reaches only places declared `secret` (issue #33, ADR-043).

use qme_core::lang::check_source;

const PRELUDE: &str = "
struct Session { id: Int, key: secret Int }
struct Public { v: Int }
enum Opt<T> { Some(T), None }
effect Ask : LinearOneShot { op ask(x: Int) -> Int }
fn public(x: Int) -> Int { return x; }
fn hidden(x: secret Int) -> secret Int { return x; }
fn release(x: secret Int) -> Int { return declassify_ct(x); }
fn id<T>(x: T) -> T { return x; }
";

fn codes(src: &str) -> Vec<String> {
    let report = check_source(&format!("{PRELUDE}{src}"));
    report.diagnostics.iter().map(|d| d.code.to_string()).collect()
}

#[track_caller]
fn accepts(src: &str) {
    assert_eq!(codes(src), Vec::<String>::new(), "should be accepted:\n{src}");
}

/// Every diagnostic must be about secrecy, so that nothing else hides a missing one.
#[track_caller]
fn leaks(src: &str) {
    let codes = codes(src);
    let about_secrecy = !codes.is_empty() && codes.iter().all(|c| c.starts_with("E-CT-"));
    assert!(about_secrecy, "should be reported as a leak, got {codes:?}:\n{src}");
}

/// As [`leaks`], for programs that other rules may reject too.
#[track_caller]
fn leaks_somewhere(src: &str) {
    assert!(codes(src).iter().any(|c| c.starts_with("E-CT-")), "should be reported as a leak:\n{src}");
}

/// Ways to bring the parameter `k` into a local `x`.
const ROUTES: &[&str] = &[
    "let x = k;",
    "let x: Int = k;",
    "let x = k + 0;",
    "let mut x = 0; x = k;",
    "let mut x = 0; if true { x = k; }",
    "let p = (1, k); let x = p.1;",
    "let (one, x) = (1, k);",
    "let a = [1, k]; let x = a[0];",
    "let a = Array::fill(2, k); let x = a[0];",
    "let a = Array::clone([k]); let x = a[0];",
    "let a: Array<Int, 1> = [k]; let x = a[0];",
    "let mut a: unique Array<Int, 1> = [0]; a[0] = k; let x = a[0];",
    "let a: unique Array<Int, 1> = [0]; let b = a.set_inplace(0, k); let x = b[0];",
    "let x = match Opt::Some(k) { Opt::Some(y) => y, Opt::None => 0 };",
    "let h = |y: Int| y + k; let x = h(1);",
    "let g = |d: Bool| { if d { 1 } else { k } }; let x = g(true);",
    "let g = |d: Bool| { if d { 1 } else { if d { k } else { 2 } } }; let x = g(true);",
    "let t = lazy { k }; let x = force(t);",
    "let x = id(k);",
    "let x = sum(map(range(0, 2), |y: Int| y + k));",
    "let x = vec_get(vec_push(vec_new(), k), 0);",
];

/// Uses of `x` whose effect or running time shows it.
const LEAKS: &[&str] = &[
    "return x;",
    "return public(x);",
    "if x > 0 { return 1; } return 0;",
    "if (x, 1) == (2, 1) { return 1; } return 0;",
    "return t[x];",
    "return 7 / x;",
    "for i in 0..x { public(i); } return 0;",
    "return match x { 0 => 1, _ => 2 };",
    "return match (x, 1) { (0, y) => y, _ => 2 };",
    "let s = Public { v: x }; return s.v;",
    "let g = |y: Int| public(y); return g(x);",
    "let s = sum(filter(range(0, 3), |y: Int| y < x)); return 0;",
    "let a = Array::fill(x, 0); return 0;",
    "print_int(x); return 0;",
    "return provide a : Cap<Ask> with { op ask(y: Int) -> Int { return resume(0); } }
       in { perform a.ask(x) };",
    "return provide a : Cap<Ask> with { op ask(y: Int) -> Int { return resume(x); } }
       in { perform a.ask(1) };",
];

fn program(param: &str, route: &str, usage: &str) -> String {
    format!("fn f(k: {param}, t: local Array<Int, 4>) -> Int ! IO {{ {route} {usage} }}")
}

/// Making `k` secret must add a secrecy error and change nothing else.
#[test]
fn no_route_lets_a_secret_reach_a_public_use() {
    for route in ROUTES {
        for usage in LEAKS {
            let public = codes(&program("Int", route, usage));
            let (secrecy, other): (Vec<_>, Vec<_>) = codes(&program("secret Int", route, usage))
                .into_iter()
                .partition(|c| c.starts_with("E-CT-"));
            assert!(!secrecy.is_empty(), "not reported as a leak: {route} {usage}");
            assert_eq!(other, public, "{route} {usage}");
            assert!(public.iter().all(|c| !c.starts_with("E-CT-")), "{route} {usage}");
        }
    }
}

/// Moving a leak into a helper does not hide it, whichever way the helper's parameter is declared.
#[test]
fn extracting_a_helper_keeps_the_leak() {
    for usage in LEAKS {
        for param in ["Int", "secret Int"] {
            let helper = format!(
                "fn helper(x: {param}, t: local Array<Int, 4>) -> Int ! IO {{ {usage} }}"
            );
            for route in ROUTES {
                let caller = program("secret Int", route, "return helper(x, t);");
                leaks_somewhere(&format!("{helper} {caller}"));
            }
        }
    }
}

#[test]
fn every_route_works_when_the_uses_are_marked() {
    for route in ROUTES {
        accepts(&format!("fn f(k: secret Int) -> secret Int {{ {route} return hidden(x) ^ 1; }}"));
        accepts(&format!("fn f(k: secret Int) -> Int {{ {route} return public(release(x)); }}"));
    }
}

/// A `secret` part is secret whoever reads it, and does not make the other parts secret.
#[test]
fn parts_are_secret_on_their_own() {
    accepts("fn f(s: Session) -> Int { return public(s.id); }");
    leaks("fn f(s: Session) -> Int { return public(s.key); }");
    accepts("fn g(s: Session) -> Int { return s.id; }
             fn f(k: secret Int) -> Int { let s = Session { id: 1, key: k }; return g(s); }");
    accepts("fn f(p: (secret Int, Int)) -> Int { let (a, b) = p; return public(b); }");
    leaks("fn f(p: (secret Int, Int)) -> Int { let (a, b) = p; return public(a); }");
    leaks("fn f(p: Session, q: Session) -> Int { if p == q { return 1; } return 0; }");
    accepts("fn f(o: Opt<secret Int>) -> Int { return match o { Opt::Some(x) => 1, Opt::None => 0 }; }");
    leaks("fn f(o: Opt<secret Int>) -> Int { return match o { Opt::Some(3) => 1, _ => 0 }; }");
    leaks("fn f(a: local secret Array<(Int, Int), 2>) -> Int { return a[0].0; }");
    accepts("fn f(k: secret Int) -> Int { let p = (1, k); return public(p.0); }");
    accepts("fn g(s: Session) -> Int { return s.id; }
             fn f(k: secret Int) -> Int {
               let mut s: unique Session = Session { id: 1, key: 2 }; s.key = k; return g(s); }");
    // Everything inside a secret part is secret, however it is taken out.
    leaks("fn f(o: Opt<secret (Int, Int)>) -> Int {
             return match o { Opt::Some(p) => public(p.0), Opt::None => 0 }; }");
    leaks("fn f(q: (secret (Int, Int), Int)) -> Int { let (p, n) = q; return public(p.0); }");
}

/// An assignment replaces the secret that a variable held.
#[test]
fn a_local_is_secret_while_it_holds_a_secret() {
    accepts("fn f(k: secret Int) -> Int { let mut x = k; x = 0; return public(x); }");
    accepts("fn f(k: secret Int) -> Int { let mut x = 0; x = k; x = 0; return public(x); }");
    leaks("fn f(k: secret Int) -> Int { let mut x: secret Int = k; x = 0; return public(x); }");
}

/// The length of an array is public, so both spellings of a secret array mean the same.
#[test]
fn a_secret_array_is_an_array_of_secrets() {
    for (param, arg) in [
        ("secret Array<Int, 2>", "Array<secret Int, 2>"),
        ("Array<secret Int, 2>", "secret Array<Int, 2>"),
    ] {
        accepts(&format!(
            "fn g(a: local {param}) -> Int {{ return a.len(); }}
             fn f(a: local {arg}) -> Int {{ return g(a); }}"
        ));
        accepts(&format!(
            "fn f(k: secret Int) -> Int {{
               let mut a: unique {param} = [1, 2]; for i in 0..2 {{ a[i] = k; }} return 0; }}"
        ));
        let pairs = param.replace("Int", "(Int, Int)");
        accepts(&format!(
            "fn f(k: secret Int, a: unique {pairs}) -> unique {pairs} {{ a[0] = (k, 1); return a; }}"
        ));
        leaks(&format!(
            "fn g(a: local Array<Int, 2>) -> Int {{ return 0; }}
             fn f(a: local {arg}) -> Int {{ return g(a); }}"
        ));
    }
}

/// `T` may stand for a `secret` type, so a generic function cannot branch on what a `T` holds.
#[test]
fn a_generic_function_learns_nothing_about_its_type_parameter() {
    leaks("fn same<T>(a: T, b: T) -> Int { if a == b { return 1; } return 0; }");
    leaks("fn zero<T>(a: T) -> Int { return match a { 0 => 1, _ => 2 }; }");
    accepts("fn first<T>(a: T, b: T) -> T { return a; }");
}

/// A loop body is checked once, in the order written, but runs again after its own assignments.
#[test]
fn a_loop_cannot_store_a_secret_in_a_public_variable() {
    for loop_ in ["for i in 0..2", "let mut i = 0; while i < 2"] {
        let body = |ty: &str, usage: &str| {
            format!(
                "fn f(k: secret Int) -> secret Int {{
                   let mut x: {ty} = 0; {loop_} {{ {usage} x = k; }} return x; }}"
            )
        };
        leaks(&body("Int", "public(x);"));
        leaks(&body("Int", ""));
        leaks(&body("secret Int", "public(x);"));
        accepts(&body("secret Int", "hidden(x);"));
    }
}

#[test]
fn a_result_is_as_secret_as_declared() {
    leaks("fn f(k: secret Int) -> Int { k }");
    leaks("fn f(k: secret Int) -> Int { if true { 1 } else { if false { k } else { 2 } } }");
    leaks("fn f(k: secret Int) -> Opt<Int> { return Opt::Some(k); }");
    leaks("fn f() -> Int { return public(hidden(1)); }");
    // The result of `release` is public although its argument is not.
    accepts("fn f(k: secret Int) -> Int { return public(release(k)); }");
}

/// The local closure would run, but the declared function's type would be checked.
#[test]
fn a_call_cannot_name_both_a_local_and_a_function() {
    let ambiguous = ["E-Scope-Ambiguous"];
    let apply = |f: &str| {
        format!("fn apply({f}: local fn(Int) -> Int, k: secret Int) -> Int {{ return {f}(k); }}")
    };
    assert_eq!(codes(&apply("release")), ambiguous);
    leaks(&apply("other"));
    let shadowed = "let release = |y: Int| 2;";
    assert_eq!(codes(&format!("fn f() -> Int {{ {shadowed} return release(1); }}")), ambiguous);
    // The second `release` has an internal name of its own.
    let twice = format!("fn f() -> Int {{ {shadowed} {shadowed} return release(1); }}");
    assert_eq!(codes(&twice), ambiguous);
    accepts("fn f() -> Int { if true { let release = 1; } return release(1); }");
    let inner = format!("fn f() -> Int {{ if true {{ {shadowed} }} {shadowed} return release(1); }}");
    assert_eq!(codes(&inner), ambiguous);
    accepts("fn f() -> Int { let release = 1; return release + public(1); }");
}

/// Comparing one integer or `Bool` takes one step. Anything larger may stop at a difference.
#[test]
fn a_comparison_of_secrets_must_not_stop_early() {
    let compare = |decl: &str, secret: &str, public: &str, how: &str| {
        format!(
            "{decl} fn f(k: local {secret}, g: local {public}) -> Bool {{ return declassify_ct({how}); }}"
        )
    };
    for (decl, secret, public) in [
        ("", "secret String", "String"),
        ("", "(secret Int, Int)", "(Int, Int)"),
        ("", "secret (Int, Int)", "(Int, Int)"),
        ("", "secret Array<Int, 4>", "Array<Int, 4>"),
        ("", "Array<secret Int, 4>", "Array<Int, 4>"),
        ("", "Session", "Session"),
        ("", "secret Public", "Public"),
        ("", "Opt<secret Int>", "Opt<Int>"),
    ] {
        for how in ["k == g", "g == k", "k != g"] {
            assert_eq!(codes(&compare(decl, secret, public, how)), ["E-CT-VarTimeOp"], "{secret} {how}");
        }
    }
    for how in ["str_eq(k, g)", "str_eq(g, k)"] {
        assert_eq!(codes(&compare("", "secret String", "String", how)), ["E-CT-VarTimeOp"]);
        accepts(&compare("", "String", "String", how));
    }
    // `T` may stand for `secret String`.
    assert_eq!(
        codes("fn f<T>(a: T, b: T) -> Bool { return declassify_ct(a == b); }"),
        ["E-CT-VarTimeOp"]
    );
    for ty in ["Int", "U8", "Bool", "{ v: Int | v >= 0 }"] {
        accepts(&compare("", &format!("secret {ty}"), ty, "k == g"));
    }
    accepts(&compare("", "(Int, Int)", "(Int, Int)", "k == g"));
}

#[test]
fn ct_eq_compares_secrets_and_gives_a_secret() {
    let compare = |a: &str, b: &str, ret: &str| {
        format!("fn f(a: local {a}, b: local {b}) -> {ret} {{ return ct_eq(a, b); }}")
    };
    for (secret, public) in [
        ("secret Int", "Int"),
        ("secret Int", "Nat"),
        ("secret U8", "U8"),
        ("secret String", "String"),
        ("Array<secret Int, 4>", "Array<Int, 4>"),
        ("secret Array<U8>", "Array<U8>"),
        ("(secret Int, String)", "(Int, String)"),
        ("Array<(secret Int, Bool)>", "Array<(Int, Bool)>"),
    ] {
        accepts(&compare(secret, public, "secret Bool"));
        accepts(&compare(public, secret, "secret Bool"));
        accepts(&compare(public, public, "Bool"));
        leaks(&compare(secret, public, "Bool"));
        leaks(&compare(public, secret, "Bool"));
    }
    // It borrows both sides.
    accepts("fn f(a: unique Array<Int, 2>) -> unique Array<Int, 2> { let same = ct_eq(a, a); return a; }");
}

/// These have no comparison without a branch, or are stored in different ways.
#[test]
fn ct_eq_rejects_what_it_cannot_compare() {
    for (a, b) in [
        ("Float", "Float"),
        ("Public", "Public"),
        ("Opt<Int>", "Opt<Int>"),
        ("fn(Int) -> Int", "fn(Int) -> Int"),
        ("Int", "Bool"),
        ("Int", "U8"),
        ("String", "Array<U8>"),
        ("(Int, Int)", "(Int, Int, Int)"),
        ("(Int, U8)", "(Int, Int)"),
        ("Array<U8>", "Array<U32>"),
        ("Array<Float>", "Array<Float>"),
    ] {
        let src = format!("fn f(a: local {a}, b: local {b}) -> Bool {{ return ct_eq(a, b); }}");
        assert_eq!(codes(&src), ["E-Type-Mismatch"], "{a} and {b}");
    }
    assert!(codes("fn f<T>(a: T, b: T) -> secret Bool { return ct_eq(a, b); }")
        .contains(&"E-Type-Mismatch".to_string()));
    assert_eq!(codes("fn f() -> Bool { return ct_eq(1); }"), ["E-Arity-Mismatch"]);
}
