#![forbid(unsafe_code)]
//! M4 Wave 2 Track A — Soundness & SMT Verification Tests (Roast #2 Section 3).
//!
//! Covers:
//! 1. Closing the `Nat`/`Int` Ex Falso soundness hole (`let x: Nat = -1; proof { assert 0 == 1; }`)
//! 2. Fail-closed `qme-smt` (`E-SMT-Unproved` on non-linear / unlowerable / `Unknown` asserts)
//! 3. Real `{ x: T | pred }` refinement predicate checking (`E-SMT-RefinementFailed`) and
//!    SMT array-bounds verification (`E-SMT-BoundsViolation`)
//! 4. Non-vacuous `check_zoom` context-local handler exclusion (`E-Zoom-UnusedEffect`)

use qme_core::lang::check_source;
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

// ============================================================================
// 1. `Nat` / `Int` Ex Falso Soundness Hole
// ============================================================================

#[test]
fn nat_rejects_negative_and_unproved_signed_int_and_blocks_ex_falso() {
    // 1a. Classic Roast #2 Ex Falso attack: `let x: Nat = -1; proof { assert 0 == 1; }`
    let ex_falso = r#"
        fn bad_ex_falso() -> Int {
          let x: Nat = -1;
          proof {
            assert 0 == 1;
          }
          return x;
        }
    "#;
    let rep = check_source(ex_falso);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for `let x: Nat = -1`, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Refuted"),
        "expected `proof {{ assert 0 == 1; }}` to STILL be refuted (no ex falso!), got: {:?}",
        rep.diagnostics
    );
    assert_eq!(
        rep.smt_discharged, 0,
        "contradictory Nat binding must never discharge `0 == 1`"
    );

    // 1b. Unconstrained signed `Int` cannot narrow to `Nat` in let, assign, return, or call arg
    let unproved_narrow = r#"
        fn take_nat(n: Nat) -> Nat { return n; }
        fn bad_narrow(y: Int) -> Nat {
          let a: Nat = y;
          let mut b: Nat = 0;
          b = y;
          let _c: Nat = take_nat(y);
          return y;
        }
    "#;
    let rep = check_source(unproved_narrow);
    let mismatches = rep
        .diagnostics
        .iter()
        .filter(|d| d.code == "E-Type-Mismatch")
        .count();
    assert!(
        mismatches >= 4,
        "expected >= 4 E-Type-Mismatch diagnostics for unproved Int -> Nat narrowing, got {mismatches}: {:?}",
        rep.diagnostics
    );

    // 1c. Unguarded `n - 1` on `n: Nat` MUST fail (counterexample n = 0)
    let unguarded_sub = r#"
        fn bad_dec(n: Nat) -> Nat {
          let m: Nat = n - 1;
          return m;
        }
    "#;
    let rep = check_source(unguarded_sub);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for unguarded `n - 1` into Nat, got: {:?}",
        rep.diagnostics
    );

    // 1d. Positive cases: `Nat -> Int` widening, literals >= 0, SMT-proven `if n > 0 { n - 1 }`,
    //     and `for i in 0..n` loop index passed to `Nat` parameter all PASS cleanly!
    let valid_nat = r#"
        fn take_nat(n: Nat) -> Nat { return n; }
        fn good_nat(n: Nat, x: Int) -> Int {
          let zero: Nat = 0;
          let pos: Nat = 42;
          let widened: Int = pos;
          let mut dec: Nat = zero;
          if n > 0 {
            dec = n - 1;
          }
          if x >= 0 {
            let x_nat: Nat = x;
            let _ = take_nat(x_nat);
          }
          for i in 0..n {
            let _ = take_nat(i);
          }
          return widened + dec;
        }
    "#;
    let rep = check_source(valid_nat);
    assert!(
        rep.is_ok(),
        "valid SMT-proven Nat operations must pass cleanly, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.smt_discharged >= 3,
        "expected qme-smt to discharge non-negativity proofs, got smt_discharged={}",
        rep.smt_discharged
    );
}

// ============================================================================
// 2. Fail-Closed `qme-smt` (`E-SMT-Unproved` + `E-SMT-Refuted`)
// ============================================================================

#[test]
fn smt_assert_fails_closed_on_nonlinear_and_unproved_formulas() {
    // 2a. Non-linear formula `x * y == 7` MUST fail closed with `E-SMT-Unproved`
    let nonlinear = r#"
        fn bad_nl(x: Int, y: Int) -> Int {
          proof {
            assert x * y == 7;
          }
          return x + y;
        }
    "#;
    let rep = check_source(nonlinear);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Unproved"),
        "expected E-SMT-Unproved for non-linear assert, got: {:?}",
        rep.diagnostics
    );
    assert_eq!(rep.smt_discharged, 0);

    // 2b. Uninterpreted function call in `proof { assert ...; }` MUST fail closed with `E-SMT-Unproved`
    let uninterpreted = r#"
        extern fn mystery(x: Int) -> Int;
        fn bad_uf(x: Int) -> Int {
          proof {
            assert mystery(x) == 0;
          }
          return x;
        }
    "#;
    let rep = check_source(uninterpreted);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Unproved"),
        "expected E-SMT-Unproved for uninterpreted assert, got: {:?}",
        rep.diagnostics
    );
    assert_eq!(rep.smt_discharged, 0);

    // 2c. Unconstrained linear formula `a + b == 10` MUST fail with `E-SMT-Refuted` + counterexample
    let unconstrained = r#"
        fn bad_lin(a: Int, b: Int) -> Int {
          proof {
            assert a + b == 10;
          }
          return a + b;
        }
    "#;
    let rep = check_source(unconstrained);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Refuted"),
        "expected E-SMT-Refuted for unconstrained linear assert, got: {:?}",
        rep.diagnostics
    );
    assert_eq!(rep.smt_discharged, 0);

    // 2d. Provable linear assertion STILL succeeds and discharges via kernel
    let valid = r#"
        fn good_lin(x: Nat) -> Nat {
          let y: Nat = x + 1;
          proof {
            assert y > x && y >= 1;
          }
          return y;
        }
    "#;
    let rep = check_source(valid);
    assert!(
        rep.is_ok(),
        "valid linear assert failed: {:?}",
        rep.diagnostics
    );
    assert!(rep.smt_discharged >= 1);
}

// ============================================================================
// 3. Real Refinement Type & Array-Bounds SMT Checking
// ============================================================================

#[test]
fn refinement_types_are_enforced_by_qme_smt() {
    // 3a. Violated refinement in `let`, call argument, and return MUST emit `E-SMT-RefinementFailed`
    let bad_let = r#"
        fn bad_ref_let() -> Int {
          let x: { i: Int | i > 10 } = 5;
          return x;
        }
    "#;
    let rep = check_source(bad_let);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "expected E-SMT-RefinementFailed on `let x: {{ i: Int | i > 10 }} = 5`, got: {:?}",
        rep.diagnostics
    );

    let bad_arg = r#"
        fn need_pos(p: { n: Int | n > 0 }) -> Int { return p; }
        fn caller(x: Int) -> Int {
          return need_pos(x);
        }
    "#;
    let rep = check_source(bad_arg);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "expected E-SMT-RefinementFailed on unguarded call arg, got: {:?}",
        rep.diagnostics
    );

    let bad_ret = r#"
        fn bad_ret_fn(x: Int) -> { r: Int | r > 0 } {
          return x;
        }
    "#;
    let rep = check_source(bad_ret);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "expected E-SMT-RefinementFailed on unguarded return, got: {:?}",
        rep.diagnostics
    );

    // 3b. Overly strong modulo refinement `{ i: Nat | i < cap - 1 }` for `head % cap` MUST fail!
    let bad_mod_ref = r#"
        fn bad_slot(head: Nat, cap: Nat) -> Int {
          if cap > 0 {
            let slot: { i: Nat | i < cap - 1 } = head % cap;
            return slot;
          }
          return 0;
        }
    "#;
    let rep = check_source(bad_mod_ref);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "expected E-SMT-RefinementFailed for `i < cap - 1` on `head % cap`, got: {:?}",
        rep.diagnostics
    );

    // 3c. Positive: guarded refinement binding, call arg, return, and `head % cap` -> `{ i: Nat | i < cap }`
    let valid_ref = r#"
        fn need_pos(p: { n: Int | n > 0 }) -> { r: Int | r >= 2 } {
          return p + 1;
        }
        fn good_ref(x: Int, head: Nat, cap: Nat) -> Int {
          if x > 0 {
            let y: { i: Int | i >= 2 } = need_pos(x);
            if cap > 0 {
              let slot: { k: Nat | k < cap } = head % cap;
              proof {
                assert slot >= 0 && slot < cap;
              }
              return y + slot;
            }
            return y;
          }
          return 0;
        }
    "#;
    let rep = check_source(valid_ref);
    assert!(
        rep.is_ok(),
        "valid guarded refinements failed: {:?}",
        rep.diagnostics
    );
    assert!(rep.smt_discharged >= 4);
}

#[test]
fn array_bounds_are_checked_by_qme_smt() {
    // 3d. Constant-length OOB (`buf[4]` on `Array<Int, 4>`) -> `E-SMT-BoundsViolation`
    let oob_const = r#"
        fn oob() -> Int {
          let buf: unique Array<Int, 4> = Array::fill(4, 0);
          return buf[4];
        }
    "#;
    let rep = check_source(oob_const);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-BoundsViolation"),
        "expected E-SMT-BoundsViolation for buf[4], got: {:?}",
        rep.diagnostics
    );

    // 3e. Negative index on symbolic array -> `E-SMT-BoundsViolation`
    let oob_neg = r#"
        fn oob_neg(a: unique Array<Int, n>, n: Nat) -> Int {
          return a[-1];
        }
    "#;
    let rep = check_source(oob_neg);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-BoundsViolation"),
        "expected E-SMT-BoundsViolation for a[-1], got: {:?}",
        rep.diagnostics
    );

    // 3f. Provably OOB symbolic index `a[n]` on `Array<Int, n>` -> `E-SMT-BoundsViolation`
    let oob_sym = r#"
        fn oob_sym(a: unique Array<Int, n>, n: Nat) -> Int {
          return a[n];
        }
    "#;
    let rep = check_source(oob_sym);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-BoundsViolation"),
        "expected E-SMT-BoundsViolation for a[n], got: {:?}",
        rep.diagnostics
    );

    // 3g. Literal array OOB `[10, 20, 30][3]` -> `E-SMT-BoundsViolation`
    let oob_lit = r#"
        fn oob_lit() -> Int {
          let xs = [10, 20, 30];
          return xs[3];
        }
    "#;
    let rep = check_source(oob_lit);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-BoundsViolation"),
        "expected E-SMT-BoundsViolation for [10, 20, 30][3], got: {:?}",
        rep.diagnostics
    );

    // 3h. Provably OOB arithmetic & guarded indices (`a[i + 4]` for `i: Nat`, `if i >= 4 { a[i] }`)
    let oob_arith = r#"
        fn bad_offset(a: unique Array<Int, 4>, i: Nat) -> Int {
          return a[i + 4];
        }
    "#;
    let rep = check_source(oob_arith);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-BoundsViolation"),
        "expected E-SMT-BoundsViolation for a[i + 4] on Array<Int, 4>, got: {:?}",
        rep.diagnostics
    );

    let oob_branch = r#"
        fn bad_branch(a: unique Array<Int, 4>, i: Nat) -> Int {
          if i >= 4 {
            return a[i];
          }
          return 0;
        }
    "#;
    let rep = check_source(oob_branch);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-BoundsViolation"),
        "expected E-SMT-BoundsViolation for a[i] under `if i >= 4`, got: {:?}",
        rep.diagnostics
    );

    // 3i. Positive: guarded index, `for i in 0..4`, and refined `{ i: Nat | i < cap }` index PASS!
    let valid_bounds = r#"
        fn good_bounds(a: unique Array<Int, 4>, idx: Nat, b: unique Array<Int, cap>, head: Nat, cap: Nat) -> Int {
          let mut sum: Int = 0;
          for i in 0..4 {
            sum = sum + a[i];
          }
          if idx < 4 {
            sum = sum + a[idx];
          }
          if cap > 0 {
            let slot: { k: Nat | k < cap } = head % cap;
            sum = sum + b[slot];
          }
          return sum;
        }
    "#;
    let rep = check_source(valid_bounds);
    assert!(
        rep.is_ok(),
        "valid guarded array indexing failed: {:?}",
        rep.diagnostics
    );
}

// ============================================================================
// 4. Non-Vacuous `check_zoom` Context-Local Handler Exclusion
// ============================================================================

#[test]
fn zoom_rejects_vacuous_context_local_effect_collapse() {
    // 4a. Pure function claiming `collapse effect Yield via context_local` -> `E-Zoom-UnusedEffect`
    let vacuous_pure = r#"
        effect Yield : LinearOneShot { op yield() -> () }
        spec S { op id(x: Int) -> Int; }
        fn pure_fn(x: Int) -> Int { return x; }
        zoom Vacuous : pure_fn <=[LIVE] S {
          invariant x == res;
          witness w := x;
          collapse effect Yield via context_local;
        }
    "#;
    let rep = check_source(vacuous_pure);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-Zoom-UnusedEffect"),
        "expected E-Zoom-UnusedEffect for pure fn collapsing Yield, got: {:?}",
        rep.diagnostics
    );

    // 4b. Function using DIFFERENT effect `Abort` still cannot vacuously collapse `Yield`
    let wrong_effect = r#"
        effect Yield : LinearOneShot { op yield() -> () }
        effect Abort : AbortiveOneShot { op fail() -> () }
        spec S { op run() -> (); }
        fn only_abort(a: Cap<Abort>) -> () ! Abort {
          let _ = perform a.fail();
          return ();
        }
        zoom WrongEff : only_abort <=[LIVE] S {
          invariant res == res;
          witness w := a;
          collapse effect Yield via context_local;
        }
    "#;
    let rep = check_source(wrong_effect);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-Zoom-UnusedEffect"),
        "expected E-Zoom-UnusedEffect when source fn uses Abort instead of Yield, got: {:?}",
        rep.diagnostics
    );

    // 4c. Genuine private `provide` + `perform` passes cleanly!
    let genuine = r#"
        effect Yield : LinearOneShot { op yield() -> () }
        spec S { op step(x: Int) -> Int; }
        fn real_local_yield(x: Int) -> Int {
          provide y : Cap<Yield> {
            let _ = perform y.yield();
          };
          return x;
        }
        zoom RealCollapse : real_local_yield <=[LIVE] S {
          invariant x == res;
          witness w := x;
          collapse effect Yield via context_local;
        }
    "#;
    let rep = check_source(genuine);
    assert!(
        rep.is_ok(),
        "genuine context-local Yield collapse failed: {:?}",
        rep.diagnostics
    );
}

// ============================================================================
// 5. New Adversarial `.qme` Files (`29`–`32`)
// ============================================================================

#[test]
fn new_adversarial_examples_29_to_32_are_hard_rejected() {
    let cases = [
        ("examples/adversarial/29_nat_negative_ex_falso.qme", "E-Type-Mismatch"),
        ("examples/adversarial/30_smt_unknown_unproved.qme", "E-SMT-Unproved"),
        ("examples/adversarial/31_oob_array_index_smt.qme", "E-SMT-BoundsViolation"),
        ("examples/adversarial/32_zoom_vacuous_effect_collapse.qme", "E-Zoom-UnusedEffect"),
    ];
    let root = repo_root();
    for (rel, expected_code) in cases {
        let src = std::fs::read_to_string(root.join(rel))
            .unwrap_or_else(|e| panic!("failed to read {rel}: {e}"));
        let rep = check_source(&src);
        assert!(
            rep.diagnostics.iter().any(|d| d.code == expected_code),
            "{rel}: expected diagnostic `{expected_code}`, got: {:?}",
            rep.diagnostics
        );
    }
}

// ============================================================================
// 6. Roast #3 (#70) & Verifier (#71) Regression Suite
// ============================================================================

#[test]
fn roast3_closes_unsigned_sub_neg_and_mod_zero_ex_falso() {
    // 6a. Unsigned subtraction ex falso (`let z: U32 = 0; let x: U32 = z - 1; proof { assert 0 == 1; }`)
    let u32_sub = r#"
        fn ex_falso_u32() -> () {
          let z: U32 = 0;
          let x: U32 = z - 1;
          proof { assert 0 == 1; }
          return ();
        }
    "#;
    let rep = check_source(u32_sub);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for U32 underflow `z - 1`, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Refuted"),
        "expected `proof {{ assert 0 == 1; }}` to still be refuted (no U32 ex falso!), got: {:?}",
        rep.diagnostics
    );

    // 6b. Unary `-` on unsigned `U32` rejected
    let u32_neg = r#"
        fn neg_u32(u: U32) -> U32 {
          return -u;
        }
    "#;
    let rep = check_source(u32_neg);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for `-u` on U32, got: {:?}",
        rep.diagnostics
    );

    // 6c. Modulo `% 0` ex falso (`cap: Nat` without `cap > 0` MUST NOT accept `{ i: Nat | i < cap } = 0 % cap`)
    let mod_zero = r#"
        fn ex_falso_mod_zero(cap: Nat) -> () {
          let x: { i: Nat | i < cap } = 0 % cap;
          if cap == 0 {
            proof { assert 0 == 1; }
          }
          return ();
        }
    "#;
    let rep = check_source(mod_zero);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-Type-Mismatch" || d.code == "E-SMT-RefinementFailed"),
        "expected rejection for unguarded `0 % cap` where cap == 0 is possible, got: {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Refuted"),
        "expected `0 == 1` under `if cap == 0` to still be refuted (no % 0 ex falso!), got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn roast3_closes_match_shadowing_loop_widening_generic_refinements_float_and_array_len() {
    // 6d. `match` pattern shadowing negative-to-`Nat` smuggling
    let match_shadow = r#"
        fn smuggle_neg(x: Nat, neg: Int) -> Nat {
          let y: Nat = match neg {
            x => x,
          };
          return y;
        }
    "#;
    let rep = check_source(match_shadow);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for match-shadowed negative Int -> Nat, got: {:?}",
        rep.diagnostics
    );

    // 6e. Mutation inside `provide` inside a loop MUST invalidate loop-invariant equalities
    let provide_mut_in_loop = r#"
        effect Yield : LinearOneShot { op yield() -> () }
        fn bad_provide_loop() -> Int {
          let mut x: Int = 5;
          for i in 0..3 {
            provide y : Cap<Yield> {
              let _ = perform y.yield();
              x = -10;
            };
            proof { assert x == 5; }
          }
          return x;
        }
    "#;
    let rep = check_source(provide_mut_in_loop);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Refuted"),
        "expected E-SMT-Refuted because `x = -10` inside `provide` mutates `x`, got: {:?}",
        rep.diagnostics
    );

    // 6f. Shadowed `let_defs` false monotonicity inside loop
    let false_mono = r#"
        fn false_monotone() -> Nat {
          let mut x: Int = 10;
          for i in 0..5 {
            let d: Int = -100;
            x = x + d;
            let d: Int = 1;
          }
          return x;
        }
    "#;
    let rep = check_source(false_mono);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for shadowed let_defs false monotonicity, got: {:?}",
        rep.diagnostics
    );

    // 6g. Generic struct & generic enum refinement bypass
    let gen_struct_bypass = r#"
        struct Boxed<T> {
          pos: { x: Int | x > 0 },
          tag: T,
        }
        fn bad_struct() -> Boxed<Int> {
          return Boxed { pos: -5, tag: 1 };
        }
    "#;
    let rep = check_source(gen_struct_bypass);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "expected E-SMT-RefinementFailed for generic struct refined field, got: {:?}",
        rep.diagnostics
    );

    let gen_enum_bypass = r#"
        enum Tagged<T> {
          Pos({ x: Int | x > 0 }, T),
        }
        fn bad_enum() -> Tagged<Int> {
          return Tagged::Pos(-5, 1);
        }
    "#;
    let rep = check_source(gen_enum_bypass);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "expected E-SMT-RefinementFailed for generic enum refined field, got: {:?}",
        rep.diagnostics
    );

    // 6h. `Float` refinement predicate MUST fail closed (`E-SMT-RefinementFailed`)
    let float_ref = r#"
        fn bad_float_ref() -> Float {
          let f: { x: Float | x == x && 0 == 1 } = 1.0;
          return f;
        }
    "#;
    let rep = check_source(float_ref);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "expected E-SMT-RefinementFailed for Float refinement, got: {:?}",
        rep.diagnostics
    );

    // 6i. Dependent constant `Array<Int, 100>` assigned literal `[1, 2]` MUST fail with `E-Type-Mismatch`
    let bad_arr_len = r#"
        fn bad_arr_len() -> Int {
          let a: Array<Int, 100> = [1, 2];
          return a[50];
        }
    "#;
    let rep = check_source(bad_arr_len);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for Array<Int, 100> = [1, 2], got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn roast3_closes_early_return_defer_leak_and_local_provide_cancel_double_free() {
    // 6j. Early `return` inside abort-only `defer` drops unconsumed linear handle -> `E-QTT-LinearDrop`
    let early_ret_leak = r#"
        struct LinearRes { id: Int }
        extern fn cleanup(h: 1 once unique LinearRes) -> ();
        extern fn consume(h: 1 once unique LinearRes) -> ();
        fn leak_on_return(h: 1 once unique LinearRes, flag: Bool) -> Int {
          defer h => cleanup(h) {
            if flag {
              return 0;
            }
          }
          consume(h);
          return 1;
        }
    "#;
    let rep = check_source(early_ret_leak);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-QTT-LinearDrop"),
        "expected E-QTT-LinearDrop for early return inside abort-only defer, got: {:?}",
        rep.diagnostics
    );

    // 6k. Consuming `h` AFTER local `provide c : Cap<Cancel>` whose `defer` consumes `h` on abort -> double-free rejected!
    let local_provide_double_free = r#"
        effect Cancel : AbortiveOneShot { op abort(code: Int) -> () }
        struct LinearRes { id: Int }
        extern fn cleanup(h: 1 once unique LinearRes) -> ();
        extern fn consume(h: 1 once unique LinearRes) -> ();
        fn double_free() -> Int {
          let h: 1 once unique LinearRes = LinearRes { id: 1 };
          provide c : Cap<Cancel> {
            defer h => cleanup(h) {
              let _ = perform c.abort(1);
            }
          };
          consume(h);
          return 0;
        }
    "#;
    let rep = check_source(local_provide_double_free);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-CFL-Violation" || d.code == "E-QTT-Linearity"),
        "expected E-CFL-Violation / E-QTT-Linearity for double-free across local provide Cancel, got: {:?}",
        rep.diagnostics
    );

    // 6l. Positive: consuming `h` INSIDE local `provide Cancel` (1x on normal path, 1x via defer on abort) PASSES!
    let safe_local_provide = r#"
        effect Cancel : AbortiveOneShot { op abort(code: Int) -> () }
        struct LinearRes { id: Int }
        extern fn cleanup(h: 1 once unique LinearRes) -> ();
        extern fn consume(h: 1 once unique LinearRes) -> ();
        fn safe_cancel(flag: Bool) -> Int {
          let h: 1 once unique LinearRes = LinearRes { id: 1 };
          provide c : Cap<Cancel> {
            defer h => cleanup(h) {
              if flag {
                let _ = perform c.abort(1);
              }
            }
            consume(h);
          };
          return 0;
        }
    "#;
    let rep = check_source(safe_local_provide);
    assert!(
        rep.is_ok(),
        "valid local provide Cancel consuming h on both paths failed: {:?}",
        rep.diagnostics
    );
}

#[test]
fn verifier_71_mutual_recursion_even_odd_nat_eq_negation_passes() {
    let even_odd = r#"
        fn even(n: Nat) -> Bool {
          if n == 0 {
            return true;
          }
          return odd(n - 1);
        }
        fn odd(n: Nat) -> Bool {
          if n == 0 {
            return false;
          }
          return even(n - 1);
        }
    "#;
    let rep = check_source(even_odd);
    assert!(
        rep.is_ok(),
        "even/odd mutual recursion with `if n == 0 {{ return ...; }} return f(n - 1);` must pass cleanly: {:?}",
        rep.diagnostics
    );
}


// ============================================================================
// 5. SMT-Discharged Facts vs. Machine Integer Overflow (ADR-030)
// ============================================================================

mod overflow_trap {
    use super::repo_root;
    use qme_core::codegen_rust::{
        OverflowMode, RustCodegenOptions, emit_rust_binary_source, emit_rust_from_source,
    };
    use qme_core::lang::check_source;
    use std::fs;
    use std::process::{Command, Output};

    fn adversarial_40() -> String {
        fs::read_to_string(repo_root().join("examples/adversarial/40_smt_fact_vs_overflow.qme"))
            .expect("read adversarial #40")
    }

    /// Compiles with plain `-C opt-level=3` (NO `-C overflow-checks`): trapping must come from
    /// the emitted source itself, not from whichever flags a downstream build happens to use.
    fn compile_and_run(tag: &str, main_body: &str, overflow: OverflowMode) -> Output {
        compile_and_run_src(&adversarial_40(), tag, main_body, overflow)
    }

    fn compile_and_run_src(src: &str, tag: &str, main_body: &str, overflow: OverflowMode) -> Output {
        let opts = RustCodegenOptions { overflow, ..RustCodegenOptions::default() };
        let emitted = emit_rust_binary_source(src, main_body, &opts).expect("emit");
        let dir = std::env::temp_dir().join(format!("qme_ovf_{tag}_{}", std::process::id()));
        fs::create_dir_all(&dir).expect("temp dir");
        let (rs, bin) = (dir.join("m.rs"), dir.join("m"));
        fs::write(&rs, &emitted.rust_source).expect("write rs");
        let rustc = Command::new("rustc")
            .args(["-C", "opt-level=3", "--edition=2024", "-o"])
            .arg(&bin)
            .arg(&rs)
            .output()
            .expect("spawn rustc");
        assert!(rustc.status.success(), "rustc: {}", String::from_utf8_lossy(&rustc.stderr));
        let out = Command::new(&bin).output().expect("run");
        let _ = fs::remove_dir_all(&dir);
        out
    }

    fn assert_traps(tag: &str, main_body: &str) {
        let out = compile_and_run(tag, main_body, OverflowMode::Trap);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "`{main_body}` must abort, stdout: {:?}", out.stdout);
        assert!(stderr.contains("qme runtime error: integer overflow"), "stderr: {stderr}");
        assert!(out.stdout.is_empty(), "no value may be observed after overflow");
    }

    #[test]
    fn discharged_assert_is_never_observed_false_in_compiled_code() {
        let rep = check_source(&adversarial_40());
        assert!(rep.diagnostics.is_empty(), "{:?}", rep.diagnostics);
        assert!(rep.smt_discharged >= 1, "`assert y > x` must be kernel-discharged");

        assert_traps("add", "println!(\"{}\", bump(std::hint::black_box(i64::MAX)));");
        assert_traps("sub", "println!(\"{}\", negate(std::hint::black_box(i64::MAX - 1) + 2));");
        assert_traps("neg", "println!(\"{}\", negate(std::hint::black_box(i64::MIN)));");
        assert_traps("mul", "println!(\"{}\", square(std::hint::black_box(3_037_000_500)));");
    }

    #[test]
    fn in_range_arithmetic_is_unchanged_by_trap_mode() {
        let body = "println!(\"{} {} {}\", bump(i64::MAX - 1), negate(i64::MAX), square(3_037_000_499));";
        let trap = compile_and_run("ok_trap", body, OverflowMode::Trap);
        let wrap = compile_and_run("ok_wrap", body, OverflowMode::Wrap);
        assert!(trap.status.success(), "{}", String::from_utf8_lossy(&trap.stderr));
        assert_eq!(trap.stdout, wrap.stdout);
        assert_eq!(
            String::from_utf8_lossy(&trap.stdout).trim(),
            format!("1 {} {}", i64::MIN, 3_037_000_499_i64 * 3_037_000_499)
        );
    }

    /// Documents exactly what `--overflow wrap` gives up: the discharged fact is violated.
    #[test]
    fn wrap_mode_is_an_explicit_opt_out_that_violates_the_fact() {
        let out = compile_and_run(
            "wrap",
            "println!(\"{}\", bump(std::hint::black_box(i64::MAX)));",
            OverflowMode::Wrap,
        );
        assert!(out.status.success());
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "0");
    }

    #[test]
    fn trap_is_the_default_and_wrap_emits_no_prelude() {
        assert_eq!(RustCodegenOptions::default().overflow, OverflowMode::Trap);
        let src = adversarial_40();
        let trap = emit_rust_from_source(&src, &RustCodegenOptions::default()).expect("emit");
        assert!(trap.rust_source.contains("__qme_add(") && trap.rust_source.contains("checked_add"));
        let wrap_opts = RustCodegenOptions { overflow: OverflowMode::Wrap, ..Default::default() };
        let wrap = emit_rust_from_source(&src, &wrap_opts).expect("emit");
        assert!(!wrap.rust_source.contains("__qme_"));
        assert!(OverflowMode::parse("saturate").is_err());
    }

    /// `oxiz` panics on internal overflow for constants near `i64::MAX`; that must surface as a
    /// fail-closed `E-SMT-Unproved` (or a kernel-verified discharge), never as a checker crash.
    #[test]
    fn solver_internal_overflow_fails_closed_instead_of_crashing_the_checker() {
        let rep = check_source(
            "fn f() -> Int {\n  let x: Int = 9223372036854775807;\n  let y: Int = x + 1;\n  proof { assert y > x; }\n  0\n}\n",
        );
        assert!(
            rep.diagnostics.iter().all(|d| d.code == "E-SMT-Unproved"),
            "{:?}",
            rep.diagnostics
        );
    }

    const ELISION_SRC: &str = r#"
fn nested(a: { a: Int | 0 <= a && a <= 10 }, b: Int) -> Int {
  a + 1 + b
}
fn guard_spin() -> Int {
  let mut i: Int = 1;
  while i + i > 0 {
    i = i * 2;
  }
  i
}
fn in_closure(k: { k: Int | 0 <= k && k <= 10 }) -> Int {
  let f = |x: Int| x + (k + 1);
  f(3)
}
fn scaled(a: { a: Int | 0 <= a && a <= 1000 }) -> Int {
  3 * a - 7
}
fn unbounded(a: Int) -> Int {
  a + 1
}
fn lazy_over_mutable(n: Int) -> Int {
  let mut k: Int = 1;
  let t = lazy { k + 9223372036854775806 };
  k = n;
  force(t)
}
"#;

    /// A trap is dropped only for the exact node the kernel proved in range.
    #[test]
    fn trap_elision_is_per_node_and_only_with_a_kernel_proof() {
        let rep = check_source(ELISION_SRC);
        assert!(rep.diagnostics.is_empty(), "{:?}", rep.diagnostics);
        let proven: Vec<&str> = rep
            .proven_no_overflow
            .iter()
            .map(|k| k.splitn(3, ':').nth(2).expect("key text"))
            .collect();
        assert_eq!(proven, ["((3 * a) - 7)", "(3 * a)", "(a + 1)"], "{:?}", rep.proven_no_overflow);

        let rs = emit_rust_from_source(ELISION_SRC, &RustCodegenOptions::default())
            .expect("emit")
            .rust_source;
        // `a + 1` is proven; `(a + 1) + b` starts at the same position but is not. A proven
        // operation is emitted as an explicit `wrapping_*` call (it cannot wrap, and the
        // spelling keeps it unchecked even under `-C overflow-checks=on`).
        assert!(rs.contains("__qme_add(((a).wrapping_add(1_i64)), b)"), "{rs}");
        assert!(rs.contains("((((3_i64).wrapping_mul(a))).wrapping_sub(7_i64))"), "{rs}");
        assert!(rs.contains("pub fn unbounded(a: i64) -> i64 {\n    __qme_add(a, 1_i64)"), "{rs}");
    }

    /// Facts in scope where a `while` guard or closure body is *checked* need not hold when it
    /// is *evaluated*, so nothing there may be elided (pre-loop `i == 1` would "prove" `i + i`).
    #[test]
    fn no_elision_in_while_guards_or_deferred_bodies() {
        let rs = emit_rust_from_source(ELISION_SRC, &RustCodegenOptions::default())
            .expect("emit")
            .rust_source;
        assert!(rs.contains("while ((__qme_add(i, i)) > (0_i64))"), "{rs}");
        // In a deferred body, only a bound that holds at ANY time may justify elision: `k` in
        // `in_closure` is an immutable parameter whose declared refinement gives `k + 1 <= 11`,
        // so that add may be elided; the unbounded `x + ..` may not.
        assert!(rs.contains("|x: i64| __qme_add(x, ((k).wrapping_add(1_i64)))"), "{rs}");
        // A flow fact about a mutable capture (`k == 1` when the `lazy` is created) is stale by
        // the time the body runs, so it must NOT justify elision.
        assert!(rs.contains("__qme_add(k, 9223372036854775806_i64)"), "{rs}");

        let out = compile_and_run_src(
            ELISION_SRC,
            "guard",
            "println!(\"{}\", guard_spin());",
            OverflowMode::Trap,
        );
        assert!(!out.status.success() && out.stdout.is_empty(), "guard overflow must trap");
        assert!(String::from_utf8_lossy(&out.stderr).contains("integer overflow"));
    }

    /// CBPV `thunk(..)` bodies are deferred relative to in-scope facts, like closures and `lazy`.
    #[test]
    fn no_elision_inside_thunk_bodies() {
        let direct = "fn f(k: { k: Int | 0 <= k && k <= 10 }) -> Int {\n  k + 1\n}\n";
        let thunked = "fn f(k: { k: Int | 0 <= k && k <= 10 }) -> Int {\n  let t: Int = thunk(k + 1);\n  t\n}\n";
        let proven = |src: &str| {
            let rep = check_source(src);
            assert!(rep.diagnostics.is_empty(), "{:?}", rep.diagnostics);
            rep.proven_no_overflow.iter().any(|k| k.ends_with("(k + 1)"))
        };
        assert!(proven(direct), "control: the same expression is provable outside a thunk");
        assert!(!proven(thunked), "range proofs must not be recorded inside `thunk(..)`");
    }

    const SHIFT_SRC: &str = "fn shl(x: Int, k: Int) -> Int { x << k }\nfn shr(x: Int, k: Int) -> Int { x >> k }\n";

    /// `x << k` is `x * 2^k` and `x >> k` is floor division. A machine shift masks its amount
    /// (`1 << 64 == 1` on x86-64) and drops bits, so compiled code must trap or sign-fill.
    #[test]
    fn shifts_agree_with_mathematical_semantics_or_trap() {
        let b = "std::hint::black_box";
        let ok = compile_and_run_src(
            SHIFT_SRC,
            "shift_ok",
            &format!(
                "println!(\"{{}} {{}} {{}} {{}} {{}} {{}} {{}}\", shl({b}(1), 62), shl({b}(-1), 3), shl({b}(0), 63), shr({b}(-8), 1), shr({b}(5), 64), shr({b}(-5), 64), shr({b}(5), 1000));"
            ),
            OverflowMode::Trap,
        );
        assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
        assert_eq!(
            String::from_utf8_lossy(&ok.stdout).trim(),
            format!("{} -8 0 -4 0 -1 0", 1_i64 << 62)
        );
        for (tag, call) in [
            ("shl63", "shl(B(1), 63)"),
            ("shl64", "shl(B(1), 64)"),
            ("shl_lost", "shl(B(3), 62)"),
            ("shl_neg_amt", "shl(B(1), -1)"),
            ("shr_neg_amt", "shr(B(1), -1)"),
        ] {
            let body = format!("println!(\"{{}}\", {});", call.replace("B(", &format!("{b}(")));
            let out = compile_and_run_src(SHIFT_SRC, tag, &body, OverflowMode::Trap);
            assert!(!out.status.success() && out.stdout.is_empty(), "`{call}` must trap");
            assert!(String::from_utf8_lossy(&out.stderr).contains("integer overflow"), "{call}");
        }
    }

    /// Regression: `roaring_bitmap.qme` computes `1 << 64`. At 64-bit width the compiled demo
    /// used to print `(true, false, true)` (a silently wrong `runOptimize`); it must now abort,
    /// and at 128-bit width it must agree with the evaluator.
    #[test]
    fn roaring_shift_past_width_aborts_at_i64_and_matches_eval_at_i128() {
        use qme_core::codegen_rust::IntWidth;
        let src = fs::read_to_string(repo_root().join("examples/roaring_bitmap.qme")).expect("read");
        let run = |width: IntWidth, tag: &str| {
            let opts = RustCodegenOptions { int_width: width, ..RustCodegenOptions::default() };
            let emitted = emit_rust_binary_source(
                &src,
                "println!(\"{:?}\", demo_roaring_containers());",
                &opts,
            )
            .expect("emit");
            let dir = std::env::temp_dir().join(format!("qme_roar_{tag}_{}", std::process::id()));
            fs::create_dir_all(&dir).expect("temp dir");
            let (rs, bin) = (dir.join("m.rs"), dir.join("m"));
            fs::write(&rs, &emitted.rust_source).expect("write rs");
            let rustc = Command::new("rustc")
                .args(["-C", "opt-level=3", "--edition=2024", "-o"])
                .arg(&bin)
                .arg(&rs)
                .output()
                .expect("spawn rustc");
            assert!(rustc.status.success(), "rustc: {}", String::from_utf8_lossy(&rustc.stderr));
            let out = Command::new(&bin).output().expect("run");
            let _ = fs::remove_dir_all(&dir);
            out
        };
        let narrow = run(IntWidth::I64, "i64");
        assert!(!narrow.status.success() && narrow.stdout.is_empty(), "i64 must abort, not answer");
        assert!(String::from_utf8_lossy(&narrow.stderr).contains("integer overflow"));
        let wide = run(IntWidth::I128, "i128");
        assert!(wide.status.success(), "{}", String::from_utf8_lossy(&wide.stderr));
        assert_eq!(String::from_utf8_lossy(&wide.stdout).trim(), "(true, true, true)");
    }
}
