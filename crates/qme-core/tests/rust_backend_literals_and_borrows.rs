//! Rust backend: integer literals take the width their context declares, and parameters that
//! are only read are passed by reference without changing the signatures of the `pub fn`s.
//! Each program must print from its compiled form what the interpreter returns.

use qme_core::codegen_rust::{RustCodegenOptions, emit_rust_binary_source, emit_rust_from_source};
use qme_core::lang::checker::check_source;
use qme_core::lang::eval::{EvalValue, eval_program_fn_with_hooks};
use qme_core::lang::parser::parse_program;
use std::collections::BTreeMap;
use std::fs;
use std::process::Command;

fn interpreted(src: &str) -> String {
    let program = parse_program(src).expect("parse");
    let value = eval_program_fn_with_hooks(&program, "run", vec![], BTreeMap::new(), true)
        .expect("evaluate")
        .result
        .expect("no abort");
    match value {
        EvalValue::Int(n) => n.to_string(),
        other => panic!("`run` must return an integer, got {other:?}"),
    }
}

/// Compiles `src` with `main_body` as the host program and returns what it prints.
fn compiled_stdout(src: &str, tag: &str, main_body: &str) -> String {
    let diagnostics = check_source(src).diagnostics;
    assert!(diagnostics.is_empty(), "{tag}: {diagnostics:?}");
    let emitted =
        emit_rust_binary_source(src, main_body, &RustCodegenOptions::default()).expect("emit");
    let dir = std::env::temp_dir().join(format!("qme_litborrow_{tag}_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("temp dir");
    let (rs, bin) = (dir.join("m.rs"), dir.join("m"));
    fs::write(&rs, &emitted.rust_source).expect("write rs");
    let rustc = Command::new("rustc")
        .args(["--edition=2024", "-o"])
        .arg(&bin)
        .arg(&rs)
        .output()
        .expect("spawn rustc");
    assert!(
        rustc.status.success(),
        "{tag}: rustc: {}",
        String::from_utf8_lossy(&rustc.stderr)
    );
    let out = Command::new(&bin).output().expect("run");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "{tag}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout)
        .expect("utf8")
        .trim()
        .to_string()
}

fn assert_compiled_matches_interpreter(src: &str, tag: &str) {
    let compiled = compiled_stdout(src, tag, "println!(\"{}\", run());");
    assert_eq!(compiled, interpreted(src), "{tag}");
}

const WIDTHS: [&str; 5] = ["U8", "U32", "U64", "I64", "Usize"];

/// Checks `template`, with `W` replaced by each fixed-width type in turn.
fn assert_for_every_width(template: &str, tag: &str) {
    for width in WIDTHS {
        let src = template.replace('W', width);
        assert_compiled_matches_interpreter(&src, &format!("{tag}_{width}"));
    }
}

// ---------------------------------------------------------------------------------------------
// Literal widths.
// ---------------------------------------------------------------------------------------------

#[test]
fn literals_in_enum_constructors_and_patterns() {
    assert_for_every_width(
        r#"
enum Cell { Empty, Val(Int), Tagged(W, Int), Pair((W, W)) }
fn weight(c: Cell) -> Int {
    match c {
        Cell::Empty => 0,
        Cell::Val(v) => v,
        Cell::Tagged(a, b) => match a { 3 => b, _ => 0 },
        Cell::Pair((a, b)) => match b { 5 => 7, _ => 0 }
    }
}
fn run() -> Int { weight(Cell::Tagged(3, 100)) + weight(Cell::Pair((4, 5))) }
"#,
        "ctor",
    );
}

#[test]
fn literals_in_struct_literals_updates_and_field_assignment() {
    assert_for_every_width(
        r#"
struct S { a: W, t: (W, Int) }
fn run() -> Int {
    let mut s: unique S = S { a: 3, t: (4, 5) };
    s.a = 6;
    let u: S = S { ..s, t: (8, 9) };
    if u.a == 6 && u.t == (8, 9) { u.t.1 } else { 0 }
}
"#,
        "struct",
    );
}

#[test]
fn literals_in_calls_returns_lets_assignments_and_operators() {
    assert_for_every_width(
        r#"
fn plus(x: W, t: (W, W)) -> W { x + t.0 + 1 }
fn give(b: Bool, x: W) -> W { if b { x } else { 7 } }
fn early(x: W) -> W { return 9; }
fn arm(k: Int, x: W) -> W { match k { 0 => { 1 }, 5 => x, _ => 2 } }
fn pair() -> (W, W) { (1, 2) }
fn run() -> Int {
    let t: (W, W) = (1, 2);
    let (p, q): (W, W) = pair();
    let mut x: W = 1;
    x = 2;
    x = x + 3;
    let y: W = match 1 { 0 => 3, _ => 4 };
    let h = |v: W, w: W| w;
    let sum: W = plus(2, (3, 4)) + give(false, y) + early(x) + arm(1, x) + h(x, 7) + p + q + t.1;
    if sum > 2 && x == 5 && y < 5 && y != 300 { 1 } else { 0 }
}
"#,
        "calls",
    );
}

#[test]
fn literals_stored_into_fixed_width_arrays() {
    // The checker rejects `[1, 2]` and `Array::fill(n, 0)` at a fixed element type, so the
    // elements start out from typed values and the literals arrive by index assignment.
    assert_for_every_width(
        r#"
fn fill(x: W) -> W {
    let mut a: unique Array<W, 3> = Array::fill(3, x);
    a[0] = 9;
    a[1] = 4;
    a[0] + a[1] + a[2]
}
fn run() -> Int { if fill(1) == 14 { 1 } else { 0 } }
"#,
        "arrays",
    );
}

#[test]
fn literals_in_effect_operations_and_handler_clauses() {
    for width in WIDTHS {
        let linear = r#"
effect Ask: LinearOneShot { op ask(k: W) -> W; }
fn run() -> Int {
    provide h : Cap<Ask> with { op ask(k: W) -> W { resume(7) } } in {
        let v: W = perform h.ask(3);
        if v == 7 { 1 } else { 0 }
    }
}
"#;
        let abortive = r#"
effect Fail: AbortiveOneShot { op fail(code: W) -> W; }
fn run() -> Int {
    let k: W = 4;
    let r: W = provide h : Cap<Fail> with { op fail(c: W) -> W { 2 } } in {
        let z: W = perform h.fail(1);
        k
    };
    if r == 2 { 1 } else { 0 }
}
"#;
        let multishot = r#"
effect St: Multishot { op pick(k: W) -> W; }
fn run() -> Int {
    let r: W = provide h : Cap<St> with { op pick(k: W) -> W { let a: W = resume(5); a } } in {
        let v: W = perform h.pick(3);
        v
    };
    if r == 5 { 1 } else { 0 }
}
"#;
        for (kind, template) in [
            ("linear", linear),
            ("abortive", abortive),
            ("multishot", multishot),
        ] {
            assert_compiled_matches_interpreter(
                &template.replace('W', width),
                &format!("{kind}_{width}"),
            );
        }
    }
}

#[test]
fn comparing_with_a_wider_int_does_not_truncate_it() {
    // `261 as u8 == 5`, so the comparison must be done at the wider width.
    assert_for_every_width(
        r#"
fn run() -> Int {
    let x: W = 5;
    let n: Int = 261;
    let m: Int = 0 - 251;
    if x == n || x == m || n < x { 1 } else { 0 }
}
"#,
        "compare",
    );
}

// ---------------------------------------------------------------------------------------------
// Borrowed parameters.
// ---------------------------------------------------------------------------------------------

const BORROW_SRC: &str = r#"
enum Box_ { Full(Int, unique Array<Int, n>), Empty }
struct Named { size: Int, items: Array<Int, n> }
fn card(c: local Box_) -> Int {
    match c {
        Box_::Full(len, vals) => { return len; }
        Box_::Empty => { return 0; }
    }
}
fn size_of(s: local Named) -> Int { return s.size; }
fn both(a: local Box_, b: local Box_) -> Int {
    match (a, b) {
        (Box_::Full(x, u), Box_::Full(y, v)) => x + y + u[0] + v[0],
        (l, r) => card(l) + card(r)
    }
}
fn keep(c: Box_) -> Box_ { return c; }
fn wrap(s: Named) -> Named { s }
fn run() -> Int {
    let c: Box_ = Box_::Full(3, [10, 20, 30]);
    let first: Int = card(c);
    let twice: Int = card(c) + both(c, c) + both(c, Box_::Empty);
    let s: Named = Named { size: 2, items: [5, 6] };
    let n: Int = size_of(s) + size_of(s);
    let kept: Box_ = keep(c);
    let w: Named = wrap(s);
    first + twice + n + card(kept) + w.items[1]
}
"#;

#[test]
fn a_borrowed_value_is_still_intact_after_the_calls() {
    assert_compiled_matches_interpreter(BORROW_SRC, "borrow");
}

#[test]
fn read_only_enum_parameters_are_borrowed_and_public_signatures_keep_taking_values() {
    let rust = emit_rust_from_source(BORROW_SRC, &RustCodegenOptions::default())
        .expect("emit")
        .rust_source;
    assert!(
        rust.contains("fn __qme_ref_card(c: &Box_) -> i64"),
        "{rust}"
    );
    assert!(rust.contains("pub fn card(c: Box_) -> i64"), "{rust}");
    assert!(rust.contains("__qme_ref_size_of(&"), "{rust}");
    // Returned parameters stay owned, with no second entry point.
    assert!(rust.contains("pub fn keep(c: Box_) -> Box_"), "{rust}");
    assert!(!rust.contains("__qme_ref_keep"), "{rust}");
    assert!(!rust.contains("__qme_ref_wrap"), "{rust}");

    // Hand-written Rust can go on passing values to the public functions.
    let host = "println!(\"{}\", card(Box_::Full(4, vec![1])) + size_of(Named { size: 1, items: vec![] }));";
    assert_eq!(compiled_stdout(BORROW_SRC, "host", host), "5");
}
