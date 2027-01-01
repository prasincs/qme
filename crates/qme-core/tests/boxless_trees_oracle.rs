//! Differential & Structural-Invariant Oracles for Boxless Tree Prototypes:
//!   1. `examples/splay_tree_arena.qme` — Bottom-Up Sleator-Tarjan Splay Tree in a flat `unique` arena
//!   2. `examples/tree_layout_poly.qme` — Layout-Polymorphic Search Trees (Sorted / Eytzinger / 4-ary B-Tree)

use proptest::prelude::*;
use qme_core::lang::{
    build_fn_tables, check_source, eval_fn_call_in_program, eval_zero_arg_in_program,
    parse_program, EvalValue, FnDecl,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

fn load_example(filename: &str) -> (BTreeMap<String, FnDecl>, BTreeMap<String, FnDecl>) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(filename);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {filename}: {e}"));
    let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {filename}: {e}"));
    let report = check_source(&src);
    assert!(
        report.is_ok(),
        "{filename} failed static check: {:?}",
        report.diagnostics
    );
    build_fn_tables(&prog)
}

fn eval_both(
    orig: &BTreeMap<String, FnDecl>,
    erased: &BTreeMap<String, FnDecl>,
    fn_name: &str,
    args: Vec<EvalValue>,
) -> EvalValue {
    let v_orig = eval_fn_call_in_program(fn_name, args.clone(), orig)
        .unwrap_or_else(|e| panic!("eval orig {fn_name}: {e}"));
    let v_erased = eval_fn_call_in_program(fn_name, args, erased)
        .unwrap_or_else(|e| panic!("eval erased {fn_name}: {e}"));
    assert_eq!(
        v_orig, v_erased,
        "Grade-0 erasure changed semantics of {fn_name}"
    );
    v_orig
}

fn tree_layout(variant: &str) -> EvalValue {
    EvalValue::Enum {
        enum_name: "TreeLayout".to_string(),
        variant: variant.to_string(),
        fields: Vec::new(),
    }
}

fn to_qme_ints(xs: &[i128]) -> EvalValue {
    EvalValue::Array(xs.iter().copied().map(EvalValue::Int).collect())
}

fn expect_ints(val: &EvalValue) -> Vec<i128> {
    match val {
        EvalValue::Array(elems) => elems
            .iter()
            .map(|e| match e {
                EvalValue::Int(n) => *n,
                other => panic!("expected Int, got {other}"),
            })
            .collect(),
        other => panic!("expected Array, got {other}"),
    }
}

// ============================================================================
// 1. Splay Tree Arena Bidirectional Link + BST Invariant Verifier
// ============================================================================

/// Exhaustively verifies EVERY structural invariant of the flat `splay_tree_arena`:
///   - root has `parent == -1`
///   - zero cycles (strict tree acyclicity)
///   - exact bidirectional `left[u]=v <=> parent[v]=u` and `right[u]=v <=> parent[v]=u`
///   - strict BST ordering `(lo < key < hi)` at every node
///
/// Returns the collected sorted in-order keys.
fn verify_splay_arena_invariants(arena: &[i128]) -> Vec<i128> {
    assert!(arena.len() >= 3);
    let root = arena[0];
    let alloc_count = arena[1];
    let cap = arena[2];
    assert!(alloc_count >= 0 && alloc_count <= cap);
    assert_eq!(arena.len(), 3 + 4 * (cap as usize));

    if root == -1 {
        return Vec::new();
    }
    assert!(root >= 0 && root < alloc_count, "OOB root {root}");
    assert_eq!(
        arena[3 + 4 * (root as usize) + 3],
        -1,
        "root node {root} must have parent == -1"
    );

    struct DfsCtx<'a> {
        arena: &'a [i128],
        alloc_count: i128,
        visited: BTreeSet<i128>,
        inorder: Vec<i128>,
    }

    fn dfs(ctx: &mut DfsCtx<'_>, u: i128, expected_parent: i128, lo: Option<i128>, hi: Option<i128>) {
        assert!(u >= 0 && u < ctx.alloc_count, "OOB node idx {u}");
        assert!(ctx.visited.insert(u), "CYCLE detected at node {u}!");

        let base = 3 + 4 * (u as usize);
        let key = ctx.arena[base];
        let left = ctx.arena[base + 1];
        let right = ctx.arena[base + 2];
        let parent = ctx.arena[base + 3];

        assert_eq!(
            parent, expected_parent,
            "broken parent link at node {u}: expected {expected_parent}, got {parent}"
        );
        if let Some(l) = lo {
            assert!(key > l, "BST violation at node {u}: key {key} <= lower bound {l}");
        }
        if let Some(h) = hi {
            assert!(key < h, "BST violation at node {u}: key {key} >= upper bound {h}");
        }

        if left != -1 {
            dfs(ctx, left, u, lo, Some(key));
        }
        ctx.inorder.push(key);
        if right != -1 {
            dfs(ctx, right, u, Some(key), hi);
        }
    }

    let mut ctx = DfsCtx {
        arena,
        alloc_count,
        visited: BTreeSet::new(),
        inorder: Vec::new(),
    };
    dfs(&mut ctx, root, -1, None, None);
    ctx.inorder
}

#[derive(Debug, Clone)]
enum SplayOp {
    Insert(i128),
    Find(i128),
    Delete(i128),
}

fn splay_op_strategy() -> impl Strategy<Value = SplayOp> {
    prop_oneof![
        3 => (-30i128..30).prop_map(SplayOp::Insert),
        2 => (-30i128..30).prop_map(SplayOp::Find),
        2 => (-30i128..30).prop_map(SplayOp::Delete),
    ]
}

#[test]
fn splay_tree_arena_demo_smoke() {
    let (orig, erased) = load_example("splay_tree_arena.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_splay_tree_arena"], &orig)
        .expect("eval splay demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_splay_tree_arena"], &erased)
        .expect("eval erased splay demo");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![
            EvalValue::Bool(true),
            EvalValue::Bool(true),
            EvalValue::Bool(true)
        ])
    );
}

#[test]
fn tree_layout_poly_demo_smoke() {
    let (orig, erased) = load_example("tree_layout_poly.qme");
    let v_orig = eval_zero_arg_in_program(&orig["demo_boxless_tree_layouts"], &orig)
        .expect("eval tree layout demo");
    let v_erased = eval_zero_arg_in_program(&erased["demo_boxless_tree_layouts"], &erased)
        .expect("eval erased tree layout demo");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Bool(true), EvalValue::Bool(true)])
    );
}

// ============================================================================
// 2. Differential `proptest` Fuzzing: Splay Arena & Layout-Polymorphic Trees
// ============================================================================

const EMPTY_SLOT: i128 = 1_000_000_000_000;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// Fuzzes random sequences of `insert`, `find`, and `delete` on the bottom-up Arena Splay Tree,
    /// verifying bidirectional parent/child pointers, BST invariants, splay-to-root property,
    /// in-order traversal, and exact `BTreeSet` equivalence after EVERY operation!
    #[test]
    fn prop_splay_tree_arena_matches_btreeset_and_preserves_parent_links(
        ops in prop::collection::vec(splay_op_strategy(), 1..=25),
    ) {
        let (orig, erased) = load_example("splay_tree_arena.qme");
        let cap = (ops.len() + 2) as i128;
        let mut arena_val = eval_both(&orig, &erased, "splay_new", vec![EvalValue::Int(cap)]);
        let mut model: BTreeSet<i128> = BTreeSet::new();

        for op in ops {
            match op {
                SplayOp::Insert(k) => {
                    arena_val = eval_both(
                        &orig,
                        &erased,
                        "splay_insert",
                        vec![arena_val, EvalValue::Int(k)],
                    );
                    model.insert(k);
                    let raw = expect_ints(&arena_val);
                    // Newly inserted / found key MUST be splayed to root!
                    let root = raw[0] as usize;
                    prop_assert_eq!(raw[3 + 4 * root], k, "splay_insert did not splay key to root");
                }
                SplayOp::Find(k) => {
                    let res = eval_both(
                        &orig,
                        &erased,
                        "splay_find",
                        vec![arena_val, EvalValue::Int(k)],
                    );
                    let (new_arena, found) = match res {
                        EvalValue::Tuple(mut elems) => {
                            let f = match elems.pop().unwrap() {
                                EvalValue::Bool(b) => b,
                                other => panic!("expected Bool, got {other}"),
                            };
                            (elems.pop().unwrap(), f)
                        }
                        other => panic!("expected Tuple, got {other}"),
                    };
                    arena_val = new_arena;
                    prop_assert_eq!(found, model.contains(&k));
                    if found {
                        let raw = expect_ints(&arena_val);
                        let root = raw[0] as usize;
                        prop_assert_eq!(raw[3 + 4 * root], k, "splay_find did not splay found key to root");
                    }
                }
                SplayOp::Delete(k) => {
                    arena_val = eval_both(
                        &orig,
                        &erased,
                        "splay_delete",
                        vec![arena_val, EvalValue::Int(k)],
                    );
                    model.remove(&k);
                }
            }

            // Exhaustive structural + bidirectional parent-link + BST check after EVERY op!
            let raw = expect_ints(&arena_val);
            let verified_inorder = verify_splay_arena_invariants(&raw);
            let expected: Vec<i128> = model.iter().copied().collect();
            prop_assert_eq!(verified_inorder, expected.clone());

            // Also verify `.qme` iterative `splay_inorder` matches!
            let qme_order_raw = expect_ints(&eval_both(
                &orig,
                &erased,
                "splay_inorder",
                vec![arena_val.clone()],
            ));
            prop_assert_eq!(qme_order_raw[0] as usize, expected.len());
            prop_assert_eq!(&qme_order_raw[1..], expected.as_slice());
        }
    }

    /// Fuzzes Sorted Array vs Eytzinger BFS vs 4-ary SIMD Flat B-Tree across arbitrary sorted arrays
    /// (including empty, singleton, power-of-2, duplicates, negatives) and random/boundary probes!
    #[test]
    fn prop_boxless_tree_layouts_agree_on_all_lower_bounds(
        mut xs in prop::collection::vec(-500i128..500, 0..=45),
        probes in prop::collection::vec(-520i128..520, 8..=8),
    ) {
        xs.sort();
        let (orig, erased) = load_example("tree_layout_poly.qme");
        let n = xs.len() as i128;
        let qme_xs = to_qme_ints(&xs);

        let eytz = eval_both(&orig, &erased, "build_eytzinger", vec![qme_xs.clone()]);
        let b4 = eval_both(&orig, &erased, "build_btree4", vec![qme_xs.clone()]);

        // Include exact boundary probes (min-1, min, mid, max, max+1) plus random probes
        let mut all_probes = probes;
        if let Some(&first) = xs.first() {
            all_probes.push(first - 1);
            all_probes.push(first);
        }
        if let Some(&last) = xs.last() {
            all_probes.push(last);
            all_probes.push(last + 1);
        }

        for target in all_probes {
            let idx = xs.partition_point(|&v| v < target);
            let expected = if idx < xs.len() { xs[idx] } else { EMPTY_SLOT };

            let r_sorted = eval_both(
                &orig,
                &erased,
                "lookup_tree_poly",
                vec![
                    tree_layout("Sorted"),
                    qme_xs.clone(),
                    EvalValue::Int(n),
                    EvalValue::Int(target),
                ],
            );
            let r_eytz = eval_both(
                &orig,
                &erased,
                "lookup_tree_poly",
                vec![
                    tree_layout("Eytzinger"),
                    eytz.clone(),
                    EvalValue::Int(n),
                    EvalValue::Int(target),
                ],
            );
            let r_b4 = eval_both(
                &orig,
                &erased,
                "lookup_tree_poly",
                vec![
                    tree_layout("Btree4"),
                    b4.clone(),
                    EvalValue::Int(n),
                    EvalValue::Int(target),
                ],
            );

            prop_assert_eq!(r_sorted, EvalValue::Int(expected), "Sorted mismatch for target={}", target);
            prop_assert_eq!(r_eytz, EvalValue::Int(expected), "Eytzinger mismatch for target={}", target);
            prop_assert_eq!(r_b4, EvalValue::Int(expected), "BTree4 mismatch for target={}", target);
        }
    }
}
