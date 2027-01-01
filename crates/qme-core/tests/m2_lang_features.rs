//! M2 Core Language Features Test Suite & Differential Oracles (`ADR-016`, `ADR-018`).
//!
//! Validates:
//!   1. `examples/fbip_rbtree.qme` — `proptest` differential oracle against Rust `BTreeSet`
//!      + full Red-Black structural invariants (root black, no red-red, uniform black-height, strict BST)
//!   2. `struct`, tagged `enum`, and `match` (exhaustive/wildcard, nested patterns, guards, mode/CFL/Obs_0 safety)
//!   3. Surface ergonomics: `[a, b, c]` array literals, `let (a, b) = ...` tuple destructuring,
//!      `arr[i] = v` `unique` index assignment (`E-Mode-AliasedMutation`, `E-Mode-BorrowFrozen`, `E-CT-SecretIndex`),
//!      and contextual `omega` keyword
//!   4. Pure `TS` `comptime` folding pass (`fold_comptime_program`) + `ADR-016` purity/termination checks
//!   5. `examples/ct_secret_audit.qme` + all 3 `E-CT-*` adversarial regressions + anti-laundering + Grade-0 erasure

use proptest::prelude::*;
use qme_core::lang::{
    EvalValue, Expr, FnDecl, Item, Stmt, build_fn_tables, check_program, check_source,
    eval_fn_call_in_program, eval_zero_arg_in_program, fold_comptime_program, parse_program,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

fn load_and_check_example(rel_path: &str) -> (String, BTreeMap<String, FnDecl>, BTreeMap<String, FnDecl>) {
    let path = examples_dir().join(rel_path);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
    let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {rel_path}: {e}"));
    let report = check_program(&prog);
    assert!(
        report.is_ok(),
        "{rel_path} failed static check: {:?}",
        report.diagnostics
    );
    let (orig, erased) = build_fn_tables(&prog);
    (src, orig, erased)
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

// ============================================================================
// 1. FBIP Red-Black Tree Structural Invariant Verifier & Proptest Oracle
// ============================================================================

/// Recursively verifies EVERY Red-Black Tree invariant on a `.qme` `RBTree` [`EvalValue`]:
///   - Root is Black (`0`) or `Leaf`
///   - Valid colors (`0` = Black, `1` = Red)
///   - Red-Red property: no Red node has a Red child
///   - Black-Height uniformity: every root-to-Leaf path has identical black node count
///   - Strict BST ordering (`lo < key < hi`)
///
/// Returns `(black_height, sorted_inorder_keys)`.
fn verify_rb_tree_invariants(tree: &EvalValue) -> (usize, Vec<i128>) {
    fn dfs(
        node: &EvalValue,
        parent_is_red: bool,
        lo: Option<i128>,
        hi: Option<i128>,
        inorder: &mut Vec<i128>,
    ) -> usize {
        let EvalValue::Enum {
            enum_name,
            variant,
            fields,
        } = node
        else {
            panic!("expected RBTree enum value, got {node}");
        };
        assert_eq!(enum_name, "RBTree");
        match variant.as_str() {
            "Leaf" => {
                assert!(fields.is_empty(), "RBTree::Leaf must have 0 fields");
                1 // Leaf counts as black nil sentinel
            }
            "Node" => {
                assert_eq!(fields.len(), 4, "RBTree::Node must have 4 fields");
                let EvalValue::Enum {
                    enum_name: color_enum,
                    variant: color_variant,
                    fields: color_fields,
                } = &fields[0]
                else {
                    panic!("expected Color enum, got {}", fields[0]);
                };
                assert_eq!(color_enum, "Color");
                assert!(color_fields.is_empty(), "Color variant must be unit");
                let is_red = match color_variant.as_str() {
                    "Black" => false,
                    "Red" => true,
                    other => panic!("invalid Color variant `{other}` (expected Black or Red)"),
                };
                assert!(
                    !(parent_is_red && is_red),
                    "Red-Red invariant violated: Red node has Red child!"
                );
                let EvalValue::Int(key) = fields[2] else {
                    panic!("expected Int key, got {}", fields[2]);
                };
                if let Some(l) = lo {
                    assert!(key > l, "BST violation: key {key} <= lower bound {l}");
                }
                if let Some(h) = hi {
                    assert!(key < h, "BST violation: key {key} >= upper bound {h}");
                }

                let left_bh = dfs(&fields[1], is_red, lo, Some(key), inorder);
                inorder.push(key);
                let right_bh = dfs(&fields[3], is_red, Some(key), hi, inorder);
                assert_eq!(
                    left_bh, right_bh,
                    "Black-Height invariant violated at key {key}: left={left_bh}, right={right_bh}"
                );
                left_bh + usize::from(!is_red)
            }
            other => panic!("unexpected RBTree variant `{other}`"),
        }
    }

    // Root must be Color::Black or RBTree::Leaf
    if let EvalValue::Enum {
        variant, fields, ..
    } = tree
        && variant == "Node"
    {
        assert_eq!(
            fields[0],
            EvalValue::Enum {
                enum_name: "Color".to_string(),
                variant: "Black".to_string(),
                fields: Vec::new(),
            },
            "RBTree root must be Color::Black, got {}",
            fields[0]
        );
    }
    let mut inorder = Vec::new();
    let bh = dfs(tree, false, None, None, &mut inorder);
    (bh, inorder)
}

#[test]
fn fbip_rbtree_demo_smoke_zoom_and_comptime_fold() {
    let (src, orig, erased) = load_and_check_example("fbip_rbtree.qme");
    let prog = parse_program(&src).expect("parse fbip_rbtree");
    let report = check_program(&prog);
    assert!(report.is_ok());
    assert_eq!(report.verified_edges.len(), 1);
    assert_eq!(
        report.verified_edges[0].edge().proven_badge,
        qme_core::zoom::LivenessBadge::Ts
    );

    // Demo smoke + Grade-0 erasure equivalence
    let v_orig = eval_zero_arg_in_program(&orig["demo_fbip_rbtree"], &orig).expect("eval orig");
    let v_erased =
        eval_zero_arg_in_program(&erased["demo_fbip_rbtree"], &erased).expect("eval erased");
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![
            EvalValue::Int(8), // 9 inputs with 1 duplicate (31) -> 8 unique keys
            EvalValue::Bool(true),
            EvalValue::Bool(false),
        ])
    );
    assert_eq!(v_orig, v_erased);

    // Comptime folding of `color_black()` and `color_red()` preserves exact semantics
    let folded = fold_comptime_program(&prog);
    assert!(folded.is_ok(), "comptime fold failed: {:?}", folded.diagnostics);
    assert!(
        folded.folded_calls.len() >= 2,
        "expected color_red()/color_black() to fold, got {:?}",
        folded.folded_calls
    );
    let (fold_orig, _) = build_fn_tables(&folded.program);
    let v_folded = eval_zero_arg_in_program(&fold_orig["demo_fbip_rbtree"], &fold_orig)
        .expect("eval folded");
    assert_eq!(v_orig, v_folded);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn prop_fbip_rbtree_matches_btreeset_and_preserves_rb_invariants(
        keys in prop::collection::vec(-100i128..=100, 0..=35),
        queries in prop::collection::vec(-110i128..=110, 0..=20),
    ) {
        let (_, orig, erased) = load_and_check_example("fbip_rbtree.qme");
        let mut ref_set = BTreeSet::new();
        let mut tree = EvalValue::Enum {
            enum_name: "RBTree".to_string(),
            variant: "Leaf".to_string(),
            fields: Vec::new(),
        };

        for k in &keys {
            ref_set.insert(*k);
            tree = eval_both(&orig, &erased, "rb_insert", vec![tree, EvalValue::Int(*k)]);
            let (_bh, inorder) = verify_rb_tree_invariants(&tree);
            let expected: Vec<i128> = ref_set.iter().copied().collect();
            prop_assert_eq!(inorder, expected);
        }

        let sz = eval_both(&orig, &erased, "rb_size", vec![tree.clone()]);
        prop_assert_eq!(sz, EvalValue::Int(ref_set.len() as i128));

        for q in keys.iter().chain(queries.iter()) {
            let got = eval_both(&orig, &erased, "rb_contains", vec![tree.clone(), EvalValue::Int(*q)]);
            prop_assert_eq!(got, EvalValue::Bool(ref_set.contains(q)));
        }
    }
}

// ============================================================================
// 2. Structs, Tagged Enums, and Match (Positive + Exhaustiveness + Safety)
// ============================================================================

#[test]
fn struct_enum_and_match_eval_and_erasure() {
    let src = r#"
        struct Point {
          x: Int,
          y: Int,
        }

        enum Container {
          Empty,
          Single(Int),
          Array(Array<Int, 3>),
          Located(Point, Int),
        }

        fn sum_container(c: Container) -> Int {
          obs { #probe(c); }
          return match c {
            Container::Empty => 0,
            Container::Single(v) => v,
            Container::Array(arr) => arr[0] + arr[1] + arr[2],
            Container::Located(Point { x, y }, w) => (x + y) * w,
          };
        }

        fn demo_adt() -> Int {
          let p: Point = Point { x: 3, y: 4 };
          let c1: Container = Container::Empty;
          let c2: Container = Container::Single(10);
          let c3: Container = Container::Array([5, 6, 7]);
          let c4: Container = Container::Located(p, 2);
          let direct: Int = p.x * 10 + p.y;
          return sum_container(c1) + sum_container(c2) + sum_container(c3) + sum_container(c4) + direct;
        }
    "#;

    let prog = parse_program(src).expect("parse adt");
    let report = check_program(&prog);
    assert!(report.is_ok(), "unexpected errors: {:?}", report.diagnostics);
    let (orig, erased) = build_fn_tables(&prog);
    let v_orig = eval_zero_arg_in_program(&orig["demo_adt"], &orig).expect("eval orig");
    let v_erased = eval_zero_arg_in_program(&erased["demo_adt"], &erased).expect("eval erased");
    // 0 + 10 + (5+6+7=18) + ((3+4)*2=14) + 34 = 76
    assert_eq!(v_orig, EvalValue::Int(76));
    assert_eq!(v_orig, v_erased);
}

#[test]
fn match_rejects_non_exhaustive_obs0_and_cfl_violations() {
    // Non-exhaustive enum match (missing `Color::Blue`)
    let non_exh = r#"
        enum Color { Red, Green, Blue }
        fn bad_match(c: Color) -> Int {
          return match c {
            Color::Red => 1,
            Color::Green => 2,
          };
        }
    "#;
    let r1 = check_source(non_exh);
    assert!(
        r1.diagnostics.iter().any(|d| d.code == "E-Match-NonExhaustive"),
        "expected E-Match-NonExhaustive, got {:?}",
        r1.diagnostics
    );

    // Missing struct field
    let bad_struct = r#"
        struct Pair { a: Int, b: Int }
        fn bad_lit() -> Pair {
          return Pair { a: 1 };
        }
    "#;
    let r2 = check_source(bad_struct);
    assert!(
        r2.diagnostics.iter().any(|d| d.code == "E-Struct-Field"),
        "expected E-Struct-Field, got {:?}",
        r2.diagnostics
    );

    // Obs_0 view leaking into match scrutinee
    let obs_match = r#"
        fn bad_obs_match(x: Int) -> Int {
          let 0 v: View = #probe(x);
          return match v {
            _ => 1,
          };
        }
    "#;
    let r3 = check_source(obs_match);
    assert!(
        r3.diagnostics.iter().any(|d| d.code == "E-Obs0-Isolation"),
        "expected E-Obs0-Isolation, got {:?}",
        r3.diagnostics
    );

    // Multishot effect inside match arm with live `once` handle -> E-CFL-Violation
    let cfl_match = r#"
        effect Choice : Multishot { op flip() -> Bool }
        enum Tag { A, B }
        fn bad_cfl(t: Tag, h: 1 once Handle, ch: Cap<Choice>) -> Int ! Choice {
          return match t {
            Tag::A => {
              let _ = perform ch.flip();
              consume(h);
              1
            }
            Tag::B => {
              consume(h);
              2
            }
          };
        }
    "#;
    let r4 = check_source(cfl_match);
    assert!(
        r4.diagnostics.iter().any(|d| d.code == "E-CFL-Violation"),
        "expected E-CFL-Violation, got {:?}",
        r4.diagnostics
    );
}

// ============================================================================
// 3. Surface Ergonomics: Array Literals, Tuple Destructuring, Index Assign, Contextual `omega`
// ============================================================================

#[test]
fn ergonomics_array_lit_tuple_destructure_index_assign_and_contextual_omega() {
    let src = r#"
        fn split_pair(x: omega Int, omega: Int) -> (Int, Int) {
          let omega_shifted: Int = omega + 1;
          return (x + omega, x * omega_shifted);
        }

        fn demo_ergonomics() -> Int {
          let mut arr: unique Array<Int, 4> = [10, 20, 30, 40];
          arr[1] = 25;
          arr[3] = arr[0] + arr[2];

          let omega: Int = 3;
          let omega factor: Int = 2;
          let (sum_v, prod_v) = split_pair(arr[1], omega);
          let (lo, _) = carry_split(sum_v + prod_v, 16);
          obs { #probe(arr, lo, factor); }
          return arr[0] + arr[1] + arr[2] + arr[3] + lo + factor;
        }
    "#;

    let prog = parse_program(src).expect("parse ergonomics");
    let report = check_program(&prog);
    assert!(report.is_ok(), "unexpected errors: {:?}", report.diagnostics);
    let (orig, erased) = build_fn_tables(&prog);
    let v_orig = eval_zero_arg_in_program(&orig["demo_ergonomics"], &orig).expect("eval orig");
    let v_erased =
        eval_zero_arg_in_program(&erased["demo_ergonomics"], &erased).expect("eval erased");
    // arr = [10, 25, 30, 40], sum_v = 28, prod_v = 25 * 4 = 100, lo = 128, factor = 2
    // total = 10 + 25 + 30 + 40 + 128 + 2 = 235
    assert_eq!(v_orig, EvalValue::Int(235));
    assert_eq!(v_orig, v_erased);
}

#[test]
fn index_assign_enforces_unique_mode_and_region_borrow_freeze() {
    // Aliased array index assignment -> E-Mode-AliasedMutation
    let aliased_src = r#"
        fn bad_aliased_index_assign(arr: aliased Array<Int, 4>) -> Int {
          arr[0] = 99;
          return arr[0];
        }
    "#;
    let r1 = check_source(aliased_src);
    assert!(
        r1.diagnostics
            .iter()
            .any(|d| d.code == "E-Mode-AliasedMutation"),
        "expected E-Mode-AliasedMutation, got {:?}",
        r1.diagnostics
    );

    // Mutating parent via `buf[0] = 42;` while borrowed inside `region` -> E-Mode-BorrowFrozen
    let frozen_src = r#"
        fn bad_frozen_index_assign() -> Int {
          let mut buf: unique Array<Int, 3> = [1, 2, 3];
          let x: Int = region r {
            let view: local Array<Int, 3> = buf.borrow(r);
            buf[0] = 42;
            view.get(0)
          };
          return x;
        }
    "#;
    let r2 = check_source(frozen_src);
    assert!(
        r2.diagnostics
            .iter()
            .any(|d| d.code == "E-Mode-BorrowFrozen"),
        "expected E-Mode-BorrowFrozen, got {:?}",
        r2.diagnostics
    );
}

// ============================================================================
// 4. Pure `TS` `comptime` Folding Pass (`fold_comptime_program`)
// ============================================================================

#[test]
fn comptime_folding_evaluates_pure_ts_calls_and_rejects_impure_or_unbounded() {
    let valid_src = r#"
        comptime fn limb_count(bits: Int, radix_w: Int) -> Int {
          return (bits + radix_w - 1) / radix_w;
        }

        comptime fn make_weights(n: Int) -> Array<Int, 3> {
          let mut w: unique Array<Int, 3> = [1, 2, 4];
          for i in 0..3 {
            w[i] = w[i] * n;
          }
          return w;
        }

        fn compute_runtime(x: Int) -> Int {
          comptime let limbs: Int = limb_count(255, 51);
          let weights: Array<Int, 3> = make_weights(limbs);
          let spare: Array<Int, limb_count(255, 51)> = Array::fill(limb_count(255, 51), 0);
          return weights[0] + weights[1] + weights[2] + x;
        }

        fn demo_comptime() -> Int {
          return compute_runtime(7);
        }
    "#;

    let prog = parse_program(valid_src).expect("parse comptime");
    assert!(check_program(&prog).is_ok());

    let folded = fold_comptime_program(&prog);
    assert!(folded.is_ok(), "unexpected fold diagnostics: {:?}", folded.diagnostics);
    assert!(
        folded.folded_calls.len() >= 3,
        "expected >= 3 folded comptime calls, got {:?}",
        folded.folded_calls
    );

    // Verify `limbs` initializer in `compute_runtime` was folded directly to `Expr::Int(5, _)`
    let compute_fn = folded
        .program
        .items
        .iter()
        .find_map(|it| match it {
            Item::Fn(f) if f.name == "compute_runtime" => Some(f),
            _ => None,
        })
        .expect("compute_runtime present");
    match &compute_fn.body.stmts[0] {
        Stmt::Let {
            name,
            value: Expr::Int(5, _),
            ..
        } if name == "limbs" => {}
        other => panic!("expected `limbs` to fold to literal 5, got {other:?}"),
    }
    // Verify `make_weights(limbs)` folded directly to `Expr::ArrayLit([5, 10, 20])`
    match &compute_fn.body.stmts[1] {
        Stmt::Let {
            name,
            value: Expr::ArrayLit(elems, _),
            ..
        } if name == "weights" => {
            assert_eq!(elems.len(), 3);
            assert!(matches!(elems[0], Expr::Int(5, _)));
            assert!(matches!(elems[1], Expr::Int(10, _)));
            assert!(matches!(elems[2], Expr::Int(20, _)));
        }
        other => panic!("expected `weights` to fold to literal [5, 10, 20], got {other:?}"),
    }

    // Verify exact operational equivalence before and after comptime folding
    let (orig_fns, _) = build_fn_tables(&prog);
    let (fold_fns, fold_erased) = build_fn_tables(&folded.program);
    let v_orig = eval_zero_arg_in_program(&orig_fns["demo_comptime"], &orig_fns).expect("eval orig");
    let v_fold =
        eval_zero_arg_in_program(&fold_fns["demo_comptime"], &fold_fns).expect("eval folded");
    let v_erased = eval_zero_arg_in_program(&fold_erased["demo_comptime"], &fold_erased)
        .expect("eval folded erased");
    assert_eq!(v_orig, EvalValue::Int(42)); // 5 + 10 + 20 + 7
    assert_eq!(v_orig, v_fold);
    assert_eq!(v_orig, v_erased);

    // Reject effectful `comptime fn` (`E-Comptime-Pure`)
    let impure_eff = r#"
        effect Tick : LinearOneShot { op tick() -> () }
        comptime fn bad_eff(t: Cap<Tick>) -> Int ! Tick {
          perform t.tick();
          return 1;
        }
    "#;
    let f_eff = fold_comptime_program(&parse_program(impure_eff).unwrap());
    assert!(f_eff.diagnostics.iter().any(|d| d.code == "E-Comptime-Pure"));

    // Reject `Obs_0` in `comptime fn` (`E-Comptime-Pure`)
    let impure_obs = r#"
        comptime fn bad_obs(x: Int) -> Int {
          obs { #probe(x); }
          return x + 1;
        }
    "#;
    let f_obs = fold_comptime_program(&parse_program(impure_obs).unwrap());
    assert!(f_obs.diagnostics.iter().any(|d| d.code == "E-Comptime-Pure"));

    // Reject unbounded loop in `comptime fn` (`E-Comptime-Termination`)
    let non_ts = r#"
        comptime fn bad_loop(n: Int) -> Int {
          let mut x: Int = n;
          loop {
            x = x + 1;
          }
          return x;
        }
    "#;
    let f_loop = fold_comptime_program(&parse_program(non_ts).unwrap());
    assert!(
        f_loop
            .diagnostics
            .iter()
            .any(|d| d.code == "E-Comptime-Termination")
    );

    // Reject transitive unbounded helper called by `comptime fn`
    let trans_bad = r#"
        fn unbounded_helper(n: Int) -> Int {
          let mut i: Int = n;
          while i != 0 {
            i = i + 2;
          }
          return i;
        }
        comptime fn sneaky(n: Int) -> Int {
          return unbounded_helper(n);
        }
    "#;
    let f_trans = fold_comptime_program(&parse_program(trans_bad).unwrap());
    assert!(
        f_trans
            .diagnostics
            .iter()
            .any(|d| d.code == "E-Comptime-Termination")
    );
}

// ============================================================================
// 5. Constant-Time `secret` Audit Example & All 3 `E-CT-*` Adversarial Regressions
// ============================================================================

#[test]
fn ct_secret_audit_example_checks_evaluates_and_erases_cleanly() {
    let (src, orig, erased) = load_and_check_example("ct_secret_audit.qme");
    let prog = parse_program(&src).expect("parse ct_secret_audit");
    let report = check_program(&prog);
    assert!(report.is_ok());
    assert_eq!(report.verified_edges.len(), 1);

    let v_orig =
        eval_zero_arg_in_program(&orig["demo_ct_secret_audit"], &orig).expect("eval orig");
    let v_erased =
        eval_zero_arg_in_program(&erased["demo_ct_secret_audit"], &erased).expect("eval erased");
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Int(0x129D), EvalValue::Bool(true)])
    );
    assert_eq!(v_orig, v_erased);

    // Comptime folding of `ct_lane_count()` preserves exact output
    let folded = fold_comptime_program(&prog);
    assert!(folded.is_ok(), "fold failed: {:?}", folded.diagnostics);
    assert_eq!(folded.folded_calls.len(), 1);
    let (fold_orig, _) = build_fn_tables(&folded.program);
    let v_fold = eval_zero_arg_in_program(&fold_orig["demo_ct_secret_audit"], &fold_orig)
        .expect("eval folded");
    assert_eq!(v_orig, v_fold);
}

#[test]
fn adversarial_ct_secret_files_and_anti_laundering_regressions() {
    let cases = [
        ("adversarial/22_secret_branch_leak.qme", "E-CT-SecretBranch"),
        (
            "adversarial/23_secret_index_timing_leak.qme",
            "E-CT-SecretIndex",
        ),
        ("adversarial/24_secret_div_vartime.qme", "E-CT-VarTimeOp"),
    ];

    for (rel, expected_code) in cases {
        let src = fs::read_to_string(examples_dir().join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let report = check_source(&src);
        assert!(
            report.expected_errors.iter().any(|e| e == expected_code),
            "{rel} missing expect-error directive {expected_code}"
        );
        assert!(
            report.diagnostics.iter().any(|d| d.code == expected_code),
            "{rel} expected {expected_code}, got {:?}",
            report.diagnostics
        );
    }

    // `while` on secret -> E-CT-SecretBranch
    let secret_while = r#"
        fn bad_while(k: secret Int) -> Int {
          let mut n: secret Int = k;
          let mut steps: Int = 0;
          while n > 0 {
            n = n - 1;
            steps = steps + 1;
          }
          return steps;
        }
    "#;
    assert!(
        check_source(secret_while)
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CT-SecretBranch")
    );

    // `match` on secret -> E-CT-SecretBranch
    let secret_match = r#"
        fn bad_secret_match(k: secret Int) -> Int {
          return match k {
            0 => 1,
            _ => 2,
          };
        }
    "#;
    assert!(
        check_source(secret_match)
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CT-SecretBranch")
    );

    // `%` on secret -> E-CT-VarTimeOp
    let secret_rem = r#"
        fn bad_rem(k: secret Int) -> secret Int {
          return k % 7;
        }
    "#;
    assert!(
        check_source(secret_rem)
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CT-VarTimeOp")
    );

    // Index assignment with secret index -> E-CT-SecretIndex
    let secret_idx_assign = r#"
        fn bad_idx_assign(idx: secret Int) -> unique Array<Int, 4> {
          let mut a: unique Array<Int, 4> = [0, 0, 0, 0];
          a[idx] = 1;
          return a;
        }
    "#;
    assert!(
        check_source(secret_idx_assign)
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CT-SecretIndex")
    );

    // Secret laundering attempt via unannotated `let` + helper fn MUST still fail unless `declassify_ct` is used
    let launder_attempt = r#"
        fn identity(x: Int) -> Int {
          return x;
        }
        fn try_launder(k: secret Int) -> Int {
          let not_annotated: Int = identity(k);
          if not_annotated == 0 {
            return 1;
          }
          return 0;
        }
    "#;
    assert!(
        check_source(launder_attempt)
            .diagnostics
            .iter()
            .any(|d| d.code == "E-CT-SecretBranch")
    );

    // Explicit `declassify_ct` clears taint cleanly
    let valid_declassify = r#"
        fn ok_declassify(k: secret Int) -> Int {
          let pub_eq: Bool = declassify_ct(k == 0);
          if pub_eq {
            return 1;
          }
          return 0;
        }
    "#;
    let r_ok = check_source(valid_declassify);
    assert!(r_ok.is_ok(), "unexpected errors: {:?}", r_ok.diagnostics);
}
