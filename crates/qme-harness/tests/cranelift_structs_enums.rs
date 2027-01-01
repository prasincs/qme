//! Structs and enums in the Cranelift backend (ADR-038): every program must print exactly what
//! the evaluator computes, at both integer widths, with no leaked or prematurely freed block.
//! Covers recursive types, arrays nested in aggregates, generic functions and vectors.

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

/// Runs with leak checking on and freed memory overwritten, so that a use after free shows up as
/// a wrong result. Returns stdout and the peak number of live heap bytes.
fn run(src: &str, entry: &str, int_width: IntWidth) -> Result<(String, i64), String> {
    let opts = CraneliftOptions {
        entry: Some(entry.to_string()),
        int_width,
        ..CraneliftOptions::default()
    };
    let env = [("QME_CHECK_LEAKS", "1"), ("QME_REPORT_MEM", "1"), ("MALLOC_PERTURB_", "165")];
    let run = compile_and_run_cranelift_with_opts(src, &opts, &env)?;
    assert_eq!(run.signal, None, "signal; stderr: {}", run.stderr);
    assert_eq!(run.exit_code, 0, "stdout: {} stderr: {}", run.stdout, run.stderr);
    let peak = run
        .stderr
        .split_whitespace()
        .find_map(|t| t.strip_prefix("peak_bytes="))
        .and_then(|t| t.parse().ok())
        .expect("QME_MEM report");
    Ok((run.stdout.trim().to_string(), peak))
}

fn compiled(src: &str, entry: &str, int_width: IntWidth) -> Result<String, String> {
    run(src, entry, int_width).map(|(out, _)| out)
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
fn generic_functions_are_instantiated_per_type_and_call_each_other() {
    let src = r#"
struct Pair<A, B> { a: A, b: B }
enum Maybe<T> { No, Yes(T) }
enum L<T> { Nil, Cons(T, L<T>) }
fn first<A, B>(p: Pair<A, B>) -> A { p.a }
fn swap<A, B>(p: Pair<A, B>) -> Pair<B, A> { Pair { a: p.b, b: p.a } }
fn second<A, B>(p: Pair<A, B>) -> B { first(swap(p)) }
fn or_else<T>(m: Maybe<T>, d: T) -> T { match m { Maybe::No => d, Maybe::Yes(x) => x } }
fn count<T>(l: L<T>) -> Int { match l { L::Nil => 0, L::Cons(_, t) => 1 + count(t) } }
fn repeat<T>(x: T, n: Int) -> L<T> { let mut l: L<T> = L::Nil; for i in 0..n { l = L::Cons(x, l); } l }
fn head<T>(l: L<T>, d: T) -> T { match l { L::Nil => d, L::Cons(x, _) => x } }
fn demo() -> (Int, Bool, Bool, Float, Int, Int, Int, Int) {
  let p: Pair<Int, Bool> = Pair { a: 3, b: true };
  let q: Pair<Bool, Float> = Pair { a: false, b: 2.5 };
  let arrays: L<Array<Int, 2> > = repeat([4, 5], 7);
  let h: Array<Int, 2> = head(arrays, [0, 0]);
  (first(p), second(p), first(q), second(q), count(arrays), count(repeat(1.5, 4)), h[1],
   or_else(Maybe::Yes(8), 1) + or_else(Maybe::No, 2))
}
"#;
    assert_matches_eval(src, "demo", "(3, true, false, 2.5, 7, 4, 5, 10)");
}

const LIST: &str = r#"
enum List { Nil, Cons(Int, List) }
fn add_up(l: List) -> Int { match l { List::Nil => 0, List::Cons(h, t) => h + add_up(t) } }
fn reverse(l: List, acc: List) -> List {
  match l { List::Nil => acc, List::Cons(h, t) => reverse(t, List::Cons(h, acc)) }
}
fn build(n: Int) -> List { let mut l: List = List::Nil; for i in 0..n { l = List::Cons(i, l); } l }
fn first_two(l: List) -> Int {
  match l {
    List::Cons(a, List::Cons(b, _)) => a * 1000 + b,
    List::Cons(a, List::Nil) => a,
    List::Nil => 0 - 1
  }
}
"#;

#[test]
fn recursive_list_is_built_traversed_returned_and_dropped() {
    let src = format!(
        "{LIST}fn demo() -> (Int, Int, Int, Int, Int, Int) {{
  let l: List = build(300);
  let r: List = reverse(l, List::Nil);
  let mut dropped: Int = 0;
  for k in 0..50 {{ let t: List = build(k); dropped = dropped + add_up(t); }}
  (add_up(l), first_two(l), first_two(r), first_two(List::Cons(7, List::Nil)), first_two(List::Nil), dropped)
}}"
    );
    assert_matches_eval(&src, "demo", "(44850, 299298, 1, 7, -1, 19600)");
}

#[test]
fn recursive_tree_insert_lookup_and_persistence() {
    // `old` shares cells with every later version of the tree and must survive them.
    let src = r#"
enum Tree { Leaf, Node(Tree, Int, Int, Tree) }
struct Found { yes: Bool, v: Int }
fn insert(t: Tree, k: Int, v: Int) -> Tree {
  match t {
    Tree::Leaf => Tree::Node(Tree::Leaf, k, v, Tree::Leaf),
    Tree::Node(l, k2, v2, r) => {
      if k < k2 { Tree::Node(insert(l, k, v), k2, v2, r) }
      else if k > k2 { Tree::Node(l, k2, v2, insert(r, k, v)) }
      else { Tree::Node(l, k, v, r) }
    }
  }
}
fn lookup(t: Tree, k: Int) -> Found {
  match t {
    Tree::Leaf => Found { yes: false, v: 0 },
    Tree::Node(l, k2, v, r) => {
      if k < k2 { lookup(l, k) } else if k > k2 { lookup(r, k) } else { Found { yes: true, v: v } }
    }
  }
}
fn size(t: Tree) -> Int { match t { Tree::Leaf => 0, Tree::Node(l, _, _, r) => 1 + size(l) + size(r) } }
fn demo() -> (Int, Int, Bool, Int) {
  let mut t: Tree = Tree::Leaf;
  let mut old: Tree = Tree::Leaf;
  let mut x: Int = 1;
  for i in 0..500 {
    x = (x * 73 + 41) % 1009;
    t = insert(t, x, i);
    if i == 100 { old = t; }
  }
  let hit: Found = lookup(t, x);
  let miss: Found = lookup(t, 5000);
  (size(t), hit.v, miss.yes, size(old))
}
"#;
    assert_matches_eval(src, "demo", "(336, 499, false, 101)");
}

#[test]
fn recursive_struct_through_an_array_field_keeps_value_semantics() {
    let src = r#"
struct Dir { size: Int, subs: Array<Dir, n> }
fn usage(d: local Dir) -> Int { let mut s: Int = d.size; for i in 0..d.subs.len() { s = s * 2 + usage(d.subs[i]); } s }
fn demo() -> (Int, Int, Int) {
  let mut root: unique Dir =
    Dir { size: 1, subs: [Dir { size: 3, subs: [] }, Dir { size: 4, subs: [Dir { size: 3, subs: [] }] }] };
  let spare: Dir = Dir { size: 3, subs: [Dir { size: 2, subs: [] }] };
  let before: Int = usage(root);
  root.size = 50;
  root.subs = vec_push(root.subs, Dir { ..spare, size: 9 });
  (before, usage(root), usage(spare))
}
"#;
    assert_matches_eval(src, "demo", "(21, 454, 8)");
}

const CONTAINERS: &str = r#"
enum C { Empty, One(Int, Array<Int, n>), Two(Array<Int, n>, Array<Int, m>) }
struct Shelf { cs: Array<C, n>, tag: Int }
fn total(c: local C) -> Int {
  match c {
    C::Empty => 1,
    C::One(len, xs) => { let mut s: Int = 0; for i in 0..len { s = s + xs[i]; } s },
    C::Two(a, b) => a[0] * 1000 + b[0]
  }
}
fn all(cs: local Array<C, n>) -> Int { let mut s: Int = 0; for i in 0..cs.len() { s = s * 3 + total(cs[i]); } s }
fn make(k: Int) -> C {
  let a = Array::fill(3, k);
  if k % 3 == 0 { C::One(3, a) } else if k % 3 == 1 { C::Two(a, [k, k]) } else { C::Empty }
}
"#;

#[test]
fn array_of_array_holding_enums_is_mutated_by_index_cloned_and_read_back() {
    let src = format!(
        "{CONTAINERS}fn demo() -> (Int, Int, Int, Int, Int) {{
  let mut cs: unique Array<C, 6> = Array::fill(6, C::One(2, [5, 6]));
  let filled: Int = all(cs);
  for round in 0..40 {{ for i in 0..6 {{ cs[i] = make(round + i); }} }}
  let copy = Array::clone(cs);
  cs[2] = C::One(1, [999]);
  let shelf: Shelf = Shelf {{ cs: cs, tag: 4 }};
  let relabelled: Shelf = Shelf {{ ..shelf, tag: 5 }};
  (filled, all(copy), all(relabelled.cs), relabelled.tag, copy.len())
}}"
    );
    assert_matches_eval(&src, "demo", "(4004, 3401962, 3428908, 5, 6)");
}

#[test]
fn array_of_arrays_keeps_rows_stored_by_a_loop() {
    let src = r#"
fn demo() -> (Int, Int) {
  let mut rows: unique Array<Array<Int, 2>, 3> = Array::fill(3, [1, 2]);
  let start: Int = rows[2][1];
  for i in 0..3 { rows[i] = [i, 7]; }
  let mut s: Int = 0;
  for i in 0..3 { let noise = Array::fill(2, 55); let row: Array<Int, 2> = rows[i]; s = s + row[0] * 10 + row[1]; }
  (start, s)
}
"#;
    assert_matches_eval(src, "demo", "(2, 51)");
}

#[test]
fn writes_never_show_through_another_reference_to_the_same_array() {
    // `c` is matched twice; `v` is borrowed by one argument and consumed by the next; the
    // functional updates must leave their operand alone.
    let src = r#"
enum Buf { Empty, Data(Int, Array<Int, 2>) }
fn consume(a: unique Array<Int, 2>) -> Int { let mut b: unique Array<Int, 2> = a; b[0] = 9; b[0] }
fn peek(a: local Array<Int, 2>, k: Int) -> Int { a[0] * 10 + k }
fn updates(a: Array<Int, n>) -> Int {
  let b = vec_push(a, 1);
  let mut c = a;
  c = vec_push(c, 4);
  c = vec_set(c, 0, 70);
  vec_len(a) * 100 + vec_len(b) * 10 + vec_len(c) + a[0]
}
fn demo() -> (Int, Int, Int, Int, Int, Int, Int) {
  let c: unique Buf = Buf::Data(1, [1, 2]);
  let first: Int = match c { Buf::Empty => 0, Buf::Data(n, xs) => { let mut ys: unique Array<Int, 2> = xs; ys[0] = 9; ys[0] } };
  let again: Int = match c { Buf::Empty => 0, Buf::Data(n, xs) => xs[0] };
  let v: unique Array<Int, 2> = [1, 2];
  let seen: Int = peek(v, consume(v));
  let mut a: unique Array<Int, 2> = [1, 2];
  a.set_inplace(0, 9);
  let p = vec_push(a, 5);
  let q = vec_push(a, 6);
  (first, again, seen, a[0], updates([3, 4]), p[2], q[2])
}
"#;
    assert_matches_eval(src, "demo", "(9, 1, 19, 1, 236, 5, 6)");
}

#[test]
fn a_variable_bound_to_a_place_keeps_its_value_when_the_place_changes() {
    let src = r#"
enum Buf { Empty, Data(Int, Array<Int, 2>) }
struct Pair { xs: Array<Int, 2>, b: Buf }
fn first(b: local Buf) -> Int { match b { Buf::Empty => 0 - 1, Buf::Data(n, xs) => xs[0] } }
fn poke(b: Buf, v: Int) -> Buf { match b { Buf::Empty => Buf::Empty, Buf::Data(n, xs) => Buf::Data(n, vec_set(xs, 0, v)) } }
fn fields(p: Pair) -> Int {
  let field = p.xs;
  let changed = vec_set(p.xs, 0, 77);
  field[0] * 100 + changed[0]
}
fn demo() -> (Int, Int, Int) {
  let mut bs: unique Array<Buf, 2> = [Buf::Data(1, [10, 11]), Buf::Data(2, [20, 21])];
  let element = bs[0];
  bs[0] = poke(bs[0], 99);
  (first(element), first(bs[0]), fields(Pair { xs: [5, 6], b: Buf::Empty }))
}
"#;
    assert_matches_eval(src, "demo", "(10, 99, 577)");
}

#[test]
fn vectors_of_enums_grow_shrink_and_do_not_disturb_older_versions() {
    let src = r#"
enum Buf { Empty, Data(Int, Array<Int, 2>) }
fn read(b: Buf) -> Int { match b { Buf::Empty => 0 - 1, Buf::Data(n, xs) => xs[0] * 100 + n } }
fn poke(b: Buf, v: Int) -> Buf { match b { Buf::Empty => Buf::Empty, Buf::Data(n, xs) => Buf::Data(n, vec_set(xs, 0, v)) } }
fn demo() -> (Int, Int, Int, Int, Int, Int) {
  let mut squares = vec_new();
  let mut w: Array<Buf, n> = [Buf::Empty];
  for i in 0..20 { squares = vec_push(squares, i * i); w = vec_push(w, Buf::Data(i, [i, i])); }
  let longer = vec_push(w, Buf::Empty);
  let (shorter, last) = vec_pop(w);
  let poked: Buf = poke(last, 777);
  let (shortest, before_last) = vec_pop(shorter);
  (squares[19] + vec_len(squares), read(poked), read(vec_get(w, 20)), vec_len(shortest), vec_len(longer), read(before_last))
}
"#;
    assert_matches_eval(src, "demo", "(381, 77719, 1919, 19, 22, 1818)");
}

#[test]
fn discarding_many_boxes_and_nested_arrays_in_a_loop_keeps_peak_memory_bounded() {
    let src = format!(
        "{CONTAINERS}{LIST}fn demo() -> Int {{
  let mut cs: unique Array<C, 16> = Array::fill(16, C::Empty);
  let mut l: List = List::Nil;
  let mut s: Int = 0;
  for i in 0..20000 {{
    cs[i % 16] = C::One(4, Array::fill(64, i));
    l = List::Cons(i, l);
    if i % 50 == 0 {{ s = s + first_two(reverse(l, List::Nil)); l = List::Nil; }}
  }}
  s + total(cs[3]) + add_up(l)
}}"
    );
    // 20000 arrays of 64 integers are 10 MB (20 MB at 128 bits); at most 16 are live at a time.
    for (width, limit) in [(IntWidth::I64, 64_000), (IntWidth::I128, 128_000)] {
        let (out, peak) = run(&src, "demo", width).expect("compile");
        assert_eq!(out, evaluated(&src, "demo"), "{width:?}");
        assert!(peak < limit, "{width:?}: peak {peak} B");
    }
}

#[test]
fn a_long_list_costs_time_proportional_to_its_length() {
    // Releasing after each iteration must not retrace the whole list: 200k cells would then take
    // minutes. Dropping it must not recurse once per cell either.
    let src = r#"
enum List { Nil, Cons(Int, List) }
fn demo() -> Int {
  let mut l: List = List::Nil;
  for i in 0..200000 { l = List::Cons(i, l); }
  match l { List::Nil => 0, List::Cons(h, _) => h }
}
"#;
    for width in [IntWidth::I64, IntWidth::I128] {
        assert_eq!(compiled(src, "demo", width).expect("compile"), "199999");
    }
}

fn example(name: &str) -> (String, String) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let src = fs::read_to_string(root.join(format!("{name}.qme"))).expect("read example");
    let program = parse_program(&src).expect("parse");
    let entry = qme_harness::codegen_cranelift::select_entry_fn(&program, None).expect("entry");
    let name = entry.name.clone();
    (src, name)
}

#[test]
fn recursive_and_generic_examples_match_the_evaluator() {
    let (src, entry) = example("fbip_rbtree");
    assert_matches_eval(&src, &entry, "(8, true, false)");
    let (src, entry) = example("generic_collections");
    assert_matches_eval(&src, &entry, "(117, true)");
}

#[test]
fn roaring_bitmap_example_runs_at_128_bits_and_traps_at_64() {
    let (src, entry) = example("roaring_bitmap");
    assert_eq!(evaluated(&src, &entry), "(true, true, true)");
    assert_eq!(compiled(&src, &entry, IntWidth::I128).expect("compile"), "(true, true, true)");
    // `1 << 64` does not fit: the program must stop rather than print something else.
    let opts = CraneliftOptions { entry: Some(entry), ..CraneliftOptions::default() };
    let run = compile_and_run_cranelift_with_opts(&src, &opts, &[]).expect("compile");
    assert_eq!((run.exit_code, run.stdout.as_str()), (101, ""), "{}", run.stderr);
    assert!(run.stderr.contains("integer overflow"), "{}", run.stderr);
}

#[test]
fn roaring_bitmap_workload_matches_the_evaluator() {
    let (src, _) = example("roaring_bitmap");
    let src = format!(
        "{src}
fn workload() -> (Int, Int, Int, Int, Int, Bool) {{
  let mut a: unique RoaringBitmap = rb_new();
  let mut b: unique RoaringBitmap = rb_new();
  let mut x: Int = 5;
  for i in 0..200 {{
    x = (x * 1103 + 12345) % 1000003;
    let (fresh, more) = rb_insert(a, (x * 7) % 400000);
    a = more;
    if i % 3 == 0 {{ let (g, b2) = rb_insert(b, (x * 7) % 400000); b = b2; }}
    if i % 5 == 0 {{ let (h, fewer) = rb_remove(a, (x * 7) % 400000); a = fewer; }}
  }}
  let snapshot: unique RoaringBitmap = rb_clone(a);
  let (ok, grown) = rb_insert(a, 399999);
  let u: unique RoaringBitmap = rb_or(grown, b);
  let n: unique RoaringBitmap = rb_and(grown, b);
  let d: unique RoaringBitmap = rb_xor(grown, b);
  let (size, bytes) = rb_serialize(u);
  let (good, back) = rb_deserialize(size, bytes);
  (rb_len(u), rb_len(n), rb_len(d), rb_len(snapshot), size, good && rb_eq(back, u))
}}"
    );
    let out = compiled(&src, "workload", IntWidth::I128).expect("compile");
    assert_eq!(out, evaluated(&src, "workload"));
}

#[test]
fn unsupported_shapes_are_rejected_with_a_reason_not_miscompiled() {
    let printed = "struct P { x: Int }\nfn demo() -> P { P { x: 1 } }";
    let err = compiled(printed, "demo", IntWidth::I64).expect_err("struct entry result");
    assert!(err.contains("cannot print"), "{err}");

    let printed = "enum List { Nil, Cons(Int, List) }\nfn demo() -> List { List::Nil }";
    let err = compiled(printed, "demo", IntWidth::I64).expect_err("recursive entry result");
    assert!(err.contains("cannot print"), "{err}");

    // Each call is at a larger type than the last, so there is no finite set of instances.
    let growing = "struct Two<T> { a: T, b: T }
fn grow<T>(x: T, n: Int) -> Int { if n == 0 { 0 } else { grow(Two { a: x, b: x }, n - 1) } }
fn demo() -> Int { grow(1, 3) }";
    let err = compiled(growing, "demo", IntWidth::I64).expect_err("polymorphic recursion");
    assert!(err.contains("too many or too large types"), "{err}");

    let open = "enum Maybe<T> { No, Yes(T) }
fn is_no<T>(m: Maybe<T>) -> Bool { match m { Maybe::No => true, Maybe::Yes(_) => false } }
fn demo() -> Bool { is_no(Maybe::No) }";
    let err = compiled(open, "demo", IntWidth::I64).expect_err("undetermined type parameter");
    assert!(err.contains("cannot infer"), "{err}");
}
