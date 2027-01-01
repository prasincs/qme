#![forbid(unsafe_code)]
//! Issue #28 Step 1 — Binder identity & non-forgeable SMT solver symbols.
//!
//! Covers:
//! - Reproducer A1: shadowing `n` must not change the meaning of existing `i: { v: Int | v >= n }`.
//! - Reproducer A2: shadowing parameter `len` in a body must not change the meaning of the return
//!   refinement `{ v: Int | v >= len }` (both explicit `return` and tail expressions).
//! - Reproducer B: user variable `__qme_ref_v` must not forge the internal refinement binder symbol.
//! - Self-shadowing `let n = n + 1;` must not create contradictory `n == n + 1` facts (ex falso).
//! - Alpha-renaming invariance: renaming local variables preserves the checker verdict.

use qme_core::lang::check_source;

#[test]
fn reproducer_a1_local_shadowing_preserves_existing_refinement_meaning() {
    let src = r#"
        fn need(x: { v: Int | v >= 100 }) -> Int { return x; }
        fn main() -> Int {
          let n: Int = 1;
          let i: { v: Int | v >= n } = 1;
          let n: Int = 100;
          return need(i);
        }
    "#;
    let rep = check_source(src);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "shadowing `n` must not let `i: {{ v: Int | v >= n }}` satisfy `v >= 100`, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn reproducer_a2_body_shadowing_param_in_return_refinement_explicit_return() {
    let src = r#"
        fn f(len: Int) -> { v: Int | v >= len } {
          let len: Int = 0;
          return 0;
        }
        fn need(x: { v: Int | v >= 100 }) -> Int { return x; }
        fn main() -> Int { return need(f(100)); }
    "#;
    let rep = check_source(src);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "shadowing param `len` must not satisfy return refinement `v >= len`, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn reproducer_a2_body_shadowing_param_in_return_refinement_tail_expr() {
    let src_zero = r#"
        fn f(len: Int) -> { v: Int | v >= len } {
          let len: Int = 0;
          0
        }
    "#;
    let rep_zero = check_source(src_zero);
    assert!(
        rep_zero
            .diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "shadowing param `len` must not satisfy tail refinement `v >= len` with `0`, got: {:?}",
        rep_zero.diagnostics
    );

    let src_local = r#"
        fn f(len: Int) -> { v: Int | v >= len } {
          let len: Int = 0;
          len
        }
    "#;
    let rep_local = check_source(src_local);
    assert!(
        rep_local
            .diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "shadowing param `len` must not satisfy tail refinement `v >= len` with shadowed `len`, got: {:?}",
        rep_local.diagnostics
    );
}

#[test]
fn reproducer_b_user_var_cannot_forge_refinement_solver_symbol() {
    let src = r#"
        fn need(x: { v: Int | v >= 100 }) -> Int { return x; }
        fn main() -> Int {
          let __qme_ref_v: Int = 200;
          return need(1);
        }
    "#;
    let rep = check_source(src);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-RefinementFailed"),
        "user variable `__qme_ref_v` must not forge internal refinement solver symbol, got: {:?}",
        rep.diagnostics
    );
}

#[test]
fn shadowing_same_name_preserves_valid_programs_and_blocks_self_eq_ex_falso() {
    // Valid program: saving original `len` before shadowing it satisfies return refinement.
    let valid_saved = r#"
        fn f(len: Int) -> { v: Int | v >= len } {
          let saved: Int = len;
          let len: Int = 0;
          return saved;
        }
    "#;
    let rep_saved = check_source(valid_saved);
    assert!(
        rep_saved.diagnostics.is_empty(),
        "saving outer param before shadowing should pass, got: {:?}",
        rep_saved.diagnostics
    );

    // Self-shadowing `let n = n + 1;` must NOT introduce contradictory `n == n + 1` (ex falso).
    let self_shadow_ex_falso = r#"
        fn bad(n: Int) -> Int {
          let n: Int = n + 1;
          proof {
            assert 0 == 1;
          }
          return n;
        }
    "#;
    let rep_ex_falso = check_source(self_shadow_ex_falso);
    assert!(
        rep_ex_falso
            .diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-Refuted"),
        "self-shadowing `let n = n + 1;` must not allow ex falso `assert 0 == 1`, got: {:?}",
        rep_ex_falso.diagnostics
    );
}

#[test]
fn alpha_renaming_locals_preserves_checker_verdict() {
    let variants = [
        ("n", "i", "m"),
        ("alpha", "beta", "gamma"),
        ("x_1", "y_2", "z_3"),
        ("__qme_ref_v", "val", "bound"),
    ];
    for (v_n, v_i, v_m) in variants {
        let valid_src = format!(
            r#"
            fn need(x: {{ v: Int | v >= 100 }}) -> Int {{ return x; }}
            fn check_ok() -> Int {{
              let {v_n}: Int = 100;
              let {v_i}: {{ v: Int | v >= {v_n} }} = 120;
              let {v_m}: Int = 1;
              return need({v_i});
            }}
            "#
        );
        let rep = check_source(&valid_src);
        assert!(
            rep.diagnostics.is_empty(),
            "valid alpha-renamed variant ({v_n}, {v_i}, {v_m}) should pass, got: {:?}",
            rep.diagnostics
        );

        let invalid_src = format!(
            r#"
            fn need(x: {{ v: Int | v >= 100 }}) -> Int {{ return x; }}
            fn check_bad() -> Int {{
              let {v_n}: Int = 1;
              let {v_i}: {{ v: Int | v >= {v_n} }} = 1;
              let {v_n}: Int = 100;
              return need({v_i});
            }}
            "#
        );
        let bad_rep = check_source(&invalid_src);
        assert!(
            bad_rep
                .diagnostics
                .iter()
                .any(|d| d.code == "E-SMT-RefinementFailed"),
            "invalid alpha-renamed variant ({v_n}, {v_i}, {v_m}) must fail with E-SMT-RefinementFailed, got: {:?}",
            bad_rep.diagnostics
        );
    }
}
