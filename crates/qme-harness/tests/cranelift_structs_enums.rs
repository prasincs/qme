//! Structs and enums in the Cranelift backend (ADR-038): every program must print exactly what
//! the evaluator computes, at both integer widths, with no leaked or prematurely freed array.

use qme_core::codegen_rust::IntWidth;
use qme_core::lang::eval::eval_program_fn_with_hooks;
use qme_core::lang::parser::parse_program;
use qme_harness::codegen_cranelift::{CraneliftOptions, compile_and_run_cranelift_with_opts};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

fn evaluated(src: &str, entry: &str) -> String {
    let program = parse_program(src).expect("parse");
    let outcome = eval_program_fn_with_hooks(&program, entry, Vec::new(), BTreeMap::new(), true)
        .expect("eval");
    outcome.result.expect("no abort").to_string()
}

fn compiled(src: &str, entry: &str, int_width: IntWidth) -> Result<String, String> {
    let opts = CraneliftOptions {
        entry: Some(entry.to_string()),
        int_width,
        ..CraneliftOptions::default()
    };
    let run = compile_and_run_cranelift_with_opts(src, &opts, &[("QME_CHECK_LEAKS", "1")])?;
    assert_eq!(run.signal, None, "signal; stderr: {}", run.stderr);
    assert_eq!(run.exit_code, 0, "stdout: {} stderr: {}", run.stdout, run.stderr);
    Ok(run.stdout.trim().to_string())
}

/// Cranelift at both widths must print what the evaluator computes, and that must be `expected`.
fn assert_matches_eval(src: &str, entry: &str, expected: &str) {
    assert_eq!(evaluated(src, entry), expected, "evaluator");
    for width in [IntWidth::I64, IntWidth::I128] {
        assert_eq!(compiled(src, entry, width).expect("compile"), expected, "{width:?}");
    }
}

const ADTS: &str = r#"
enum Monoid { Sum, Max, Xor }
enum Shape { Circle(Int), Rect(Int, Int), Dot }
struct Point { x: Int, y: Int }
struct Wide { a: Int, b: Int, c: Int, d: Int, e: Bool }
struct Pair<A, B> { a: A, b: B }
enum Maybe<T> { Some(T), None }

fn combine(m: Monoid, a: Int, b: Int) -> Int {
  match m { Monoid::Sum => a + b, Monoid::Max => { if a > b { a } else { b } }, Monoid::Xor => a ^ b }
}
fn area(s: Shape) -> Int {
  match s { Shape::Circle(r) => 3 * r * r, Shape::Rect(w, h) => w * h, Shape::Dot => 0 }
}
fn shift(p: Point, d: Int) -> Point { Point { ..p, x: p.x + d } }
fn widen(p: Point) -> Wide { Wide { a: p.x, b: p.y, c: p.x + p.y, d: p.x * p.y, e: p.x < p.y } }
fn pick(s: Shape, flip: Bool) -> Shape {
  match s { Shape::Rect(w, h) => { if flip { Shape::Rect(h, w) } else { Shape::Circle(w) } }, _ => Shape::Dot }
}
fn unwrap_or(m: Maybe<Int>, d: Int) -> Int { match m { Maybe::Some(v) => v, Maybe::None => d } }
fn classify(a: Monoid, n: Int) -> Int {
  match (a, n) { (Monoid::Sum, 0) => 1, (Monoid::Sum, _) => 2, (_, k) if k > 5 => 3, _ => 4 }
}
fn early(s: Shape) -> Int {
  match s {
    Shape::Circle(r) => { return r; }
    Shape::Rect(w, h) => { return w + h; }
    Shape::Dot => { return 0 - 1; }
  }
}
"#;

#[test]
fn unit_and_payload_variants_dispatch_to_the_right_arm() {
    let src = format!(
        "{ADTS}fn demo() -> (Int, Int, Int, Int, Int, Int) {{
  (combine(Monoid::Sum, 2, 5), combine(Monoid::Max, 2, 5), combine(Monoid::Xor, 6, 3),
   area(Shape::Circle(2)), area(Shape::Rect(3, 4)), area(Shape::Dot))
}}"
    );
    assert_matches_eval(&src, "demo", "(7, 5, 5, 12, 12, 0)");
}

#[test]
fn nested_patterns_literals_guards_and_arm_order() {
    let src = format!(
        "{ADTS}fn demo() -> (Int, Int, Int, Int, Int, Int) {{
  (classify(Monoid::Sum, 0), classify(Monoid::Sum, 9), classify(Monoid::Max, 9),
   classify(Monoid::Xor, 1), early(Shape::Rect(5, 6)), early(Shape::Dot))
}}"
    );
    assert_matches_eval(&src, "demo", "(1, 2, 3, 4, 11, -1)");
}

#[test]
fn struct_literal_update_field_read_and_field_assignment() {
    let src = format!(
        "{ADTS}fn demo() -> (Int, Int, Int, Int, Int, Bool) {{
  let mut p: unique Point = Point {{ x: 3, y: 4 }};
  p.y = 10;
  let q: Point = shift(p, 100);
  let w: Wide = widen(q);
  (q.x, q.y, w.a, w.c, w.d, w.e)
}}"
    );
    // `Wide` is returned through a hidden pointer (five scalars); `Point` in registers.
    assert_matches_eval(&src, "demo", "(103, 10, 103, 113, 1030, false)");
}

#[test]
fn enums_returned_and_passed_keep_the_active_variant() {
    let src = format!(
        "{ADTS}fn demo() -> (Int, Int, Int) {{
  (area(pick(Shape::Rect(2, 7), true)), area(pick(Shape::Rect(2, 7), false)), area(pick(Shape::Dot, true)))
}}"
    );
    assert_matches_eval(&src, "demo", "(14, 12, 0)");
}

#[test]
fn generic_struct_and_enum_are_instantiated_from_annotations() {
    let src = format!(
        "{ADTS}fn demo() -> (Int, Bool, Int, Int) {{
  let pr: Pair<Int, Bool> = Pair {{ a: 7, b: true }};
  let some: Maybe<Int> = Maybe::Some(41);
  let none: Maybe<Int> = Maybe::None;
  (pr.a, pr.b, unwrap_or(some, 0), unwrap_or(none, 1))
}}"
    );
    assert_matches_eval(&src, "demo", "(7, true, 41, 1)");
}

#[test]
fn arrays_of_structs_enums_and_tuples_store_every_field() {
    // Mixed field widths (U32, Int, Bool, U8) exercise the inline element layout.
    let src = r#"
struct Node { left: U32, right: U32, w: Int, ok: Bool }
enum Cell { Empty, Val(Int), Tagged(U8, Int) }
fn weight(c: Cell) -> Int { match c { Cell::Empty => 0, Cell::Val(v) => v, Cell::Tagged(a, b) => b } }
fn demo() -> (Int, Int, Int, Int, U32) {
  let mut ns: unique Array<Node, 5> = Array::fill(5, Node { left: 1, right: 2, w: 7, ok: true });
  ns[3] = Node { left: 9, right: 8, w: 0 - 40, ok: false };
  let mut s: Int = 0;
  for i in 0..5 { let n: Node = ns[i]; s = s + n.w; if n.ok { s = s + 1; } }
  let cs: Array<Cell, 3> = [Cell::Val(5), Cell::Empty, Cell::Tagged(3, 100)];
  let mut t: Int = 0;
  for i in 0..3 { t = t + weight(cs[i]); }
  let ps: Array<(Int, Bool), 2> = [(4, true), (6, false)];
  let p1: (Int, Bool) = ps[1];
  let copy = Array::clone(ns);
  let last: Node = copy[3];
  (s, t, p1.0, last.w, last.left)
}
"#;
    assert_matches_eval(src, "demo", "(-8, 105, 6, -40, 9)");
}

#[test]
fn array_payload_survives_scope_release_and_is_not_leaked() {
    // The array inside the enum is allocated in a callee and read after it returns.
    let src = r#"
enum Buf { Empty, Data(Int, Array<Int, 4>) }
fn make(n: Int) -> Buf {
  if n == 0 { return Buf::Empty; }
  let mut a: unique Array<Int, 4> = Array::fill(4, n);
  a[2] = n * 10;
  Buf::Data(4, a)
}
fn total(b: local Buf) -> Int {
  match b { Buf::Empty => 0 - 1, Buf::Data(len, xs) => { let mut s: Int = 0; for i in 0..len { s = s + xs[i]; } s } }
}
fn demo() -> (Int, Int, Int) {
  let mut acc: Int = 0;
  for k in 1..50 { acc = acc + total(make(k)); }
  (total(make(0)), total(make(3)), acc)
}
"#;
    assert_matches_eval(src, "demo", "(-1, 39, 15925)");
}

#[test]
fn enum_based_examples_run_and_match_the_evaluator() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    for name in [
        "scan_and_bitonic",
        "tree_layout_poly",
        "graph_semiring",
        "ntt_kyber",
        "clbg_binary_trees_arena",
        "ct_secret_audit",
    ] {
        let src = fs::read_to_string(root.join(format!("{name}.qme"))).expect("read example");
        let opts = CraneliftOptions::default();
        let entry = qme_harness::codegen_cranelift::select_entry_fn(
            &parse_program(&src).expect("parse"),
            None,
        )
        .expect("entry")
        .name
        .clone();
        let run = compile_and_run_cranelift_with_opts(&src, &opts, &[("QME_CHECK_LEAKS", "1")])
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!((run.signal, run.exit_code), (None, 0), "{name}: {}", run.stderr);
        assert_eq!(run.stdout.trim(), evaluated(&src, &entry), "{name}");
    }
}

#[test]
fn unsupported_shapes_are_rejected_with_a_reason_not_miscompiled() {
    let recursive = "enum List { Nil, Cons(Int, List) }\nfn demo() -> Int { match List::Nil { List::Nil => 0, List::Cons(h, t) => h } }";
    let err = compiled(recursive, "demo", IntWidth::I64).expect_err("recursive enum");
    assert!(err.contains("recursive type `List`"), "{err}");

    let nested = "enum Buf { Empty, Data(Array<Int, 2>) }\nfn demo() -> Int { let bs: Array<Buf, 1> = [Buf::Empty]; 0 }";
    let err = compiled(nested, "demo", IntWidth::I64).expect_err("array of array-holding enum");
    assert!(err.contains("elements contain arrays"), "{err}");

    let printed = "struct P { x: Int }\nfn demo() -> P { P { x: 1 } }";
    let err = compiled(printed, "demo", IntWidth::I64).expect_err("struct entry result");
    assert!(err.contains("cannot print"), "{err}");
}
