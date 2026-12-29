//! M2.5 Credibility Fixes Integration & Regression Tests:
//! 1. Real base type checking (`E-Type-Mismatch`) & callee/arity resolution (`E-Unknown-Fn`, `E-Arity-Mismatch`, `extern fn`)
//! 2. Real Tier-1 `qme-smt` (`oxiz 0.3.4` + fail-closed Farkas kernel) discharge & refutation (`E-SMT-Refuted`)
//! 3. Non-honor-system `zoom` verification (`E-Zoom-UnknownLayer`, `E-Zoom-UnboundVar`, real `defer`/`provide` derivation)
//! 4. Real `"hello world"` `String` literals (`eval.rs` + native `rustc` compilation) & `E-Spec-StringLogic`

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, Item, check_source, erase_fn_grade0, eval_zero_arg_fn, parse_program,
};
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn examples_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

// ============================================================================
// 1. Real Base Type Checking & Callee / Arity Resolution
// ============================================================================

#[test]
fn base_type_checker_rejects_mismatched_annotations_ops_conditions_and_returns() {
    let cases = [
        (
            "let annotation Int = Bool",
            r#"fn f() -> Int { let x: Int = true; return x; }"#,
        ),
        (
            "binary add Int + Bool",
            r#"fn f() -> Int { return 1 + false; }"#,
        ),
        (
            "unary not on Int",
            r#"fn f() -> Bool { return !42; }"#,
        ),
        (
            "comparison Bool < Int",
            r#"fn f() -> Bool { return true < 5; }"#,
        ),
        (
            "if condition Int",
            r#"fn f() -> Int { if 42 { return 1; } return 0; }"#,
        ),
        (
            "while condition Int",
            r#"fn f() -> Int { while 1 { return 0; } return 0; }"#,
        ),
        (
            "return Bool inside -> Int",
            r#"fn f() -> Int { return true; }"#,
        ),
        (
            "print_str given Int",
            r#"fn f() -> () { print_str(42); return (); }"#,
        ),
        (
            "print_int given String",
            r#"fn f() -> () { print_int("oops"); return (); }"#,
        ),
    ];

    for (label, src) in cases {
        let report = check_source(src);
        assert!(
            report.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
            "case `{label}` expected E-Type-Mismatch, got: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn callee_resolution_and_arity_checks_work_with_fn_extern_fn_and_enums() {
    let unknown = r#"
        fn bad(x: Int) -> Int {
          return does_not_exist(x);
        }
    "#;
    let r_unk = check_source(unknown);
    assert!(
        r_unk.diagnostics.iter().any(|d| d.code == "E-Unknown-Fn"),
        "expected E-Unknown-Fn, got: {:?}",
        r_unk.diagnostics
    );

    let wrong_arity = r#"
        extern fn host_add(a: Int, b: Int) -> Int;
        fn bad() -> Int {
          return host_add(1);
        }
    "#;
    let r_arity = check_source(wrong_arity);
    assert!(
        r_arity
            .diagnostics
            .iter()
            .any(|d| d.code == "E-Arity-Mismatch"),
        "expected E-Arity-Mismatch, got: {:?}",
        r_arity.diagnostics
    );

    let wrong_arg_ty = r#"
        extern fn host_add(a: Int, b: Int) -> Int;
        fn bad() -> Int {
          return host_add(1, true);
        }
    "#;
    let r_arg_ty = check_source(wrong_arg_ty);
    assert!(
        r_arg_ty
            .diagnostics
            .iter()
            .any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch, got: {:?}",
        r_arg_ty.diagnostics
    );

    let good = r#"
        enum Color { Black, Red }
        enum Pair { Mk(Color, Int) }
        extern fn host_add(a: Int, b: Int) -> Int;
        fn ok() -> Int {
          let p: Pair = Pair::Mk(Color::Red, host_add(20, 22));
          return match p {
            Pair::Mk(_, v) => v,
          };
        }
    "#;
    let r_ok = check_source(good);
    assert!(
        r_ok.is_ok(),
        "valid extern fn + enum constructors should check cleanly: {:?}",
        r_ok.diagnostics
    );
}

// ============================================================================
// 2. Real Tier-1 `qme-smt` (`oxiz 0.3.4` + Fail-Closed Proof Kernel)
// ============================================================================

#[test]
fn smt_discharges_valid_proof_asserts_and_refutes_false_ones() {
    // 1. Existing real examples discharge their proof assertions via oxiz + Farkas kernel
    let bs_src = fs::read_to_string(examples_dir().join("binary_search.qme")).expect("read bs");
    let bs_rep = check_source(&bs_src);
    assert!(bs_rep.is_ok(), "binary_search failed: {:?}", bs_rep.diagnostics);
    assert!(
        bs_rep.smt_discharged >= 1,
        "expected oxiz to discharge binary_search proof assert, got smt_discharged={}",
        bs_rep.smt_discharged
    );

    let is_src = fs::read_to_string(examples_dir().join("insertion_sort.qme")).expect("read is");
    let is_rep = check_source(&is_src);
    assert!(is_rep.is_ok(), "insertion_sort failed: {:?}", is_rep.diagnostics);
    assert!(
        is_rep.smt_discharged >= 1,
        "expected oxiz to discharge insertion_sort proof assert, got smt_discharged={}",
        is_rep.smt_discharged
    );

    // 2. Custom valid linear assertions (including `&&`, `=>`, `!=`)
    let valid_smt = r#"
        fn bounded_step(n: Nat, i: Nat) -> Int {
          if i < n {
            let next: Int = i + 1;
            proof {
              assert next <= n && next > 0;
              assert next != 0;
              assert (n >= 10) => (next >= 1);
            }
            return next;
          }
          return n;
        }
    "#;
    let r_valid = check_source(valid_smt);
    assert!(
        r_valid.is_ok(),
        "valid linear asserts failed: {:?}",
        r_valid.diagnostics
    );
    assert_eq!(r_valid.smt_discharged, 3);

    // 3. False linear assertion MUST be refuted with `E-SMT-Refuted` + concrete counterexample
    let refuted_smt = r#"
        fn broken_bound(x: Nat) -> Int {
          let y: Int = x + 1;
          proof {
            assert y <= x;
          }
          return y;
        }
    "#;
    let r_refuted = check_source(refuted_smt);
    let smt_err = r_refuted
        .diagnostics
        .iter()
        .find(|d| d.code == "E-SMT-Refuted")
        .expect("expected E-SMT-Refuted diagnostic");
    assert!(
        smt_err.message.contains("counterexample"),
        "expected concrete counterexample in diagnostic: {}",
        smt_err.message
    );

    // 4. Non-linear assertion MUST fail closed with `E-SMT-Unproved` (M4 Wave 2 soundness fix)
    let nonlinear = r#"
        fn sq_nonneg(x: Int) -> Int {
          proof {
            assert x * x >= 0;
          }
          return x * x;
        }
    "#;
    let r_nl = check_source(nonlinear);
    assert!(
        r_nl.diagnostics.iter().any(|d| d.code == "E-SMT-Unproved"),
        "non-linear proof assert must fail closed with E-SMT-Unproved: {:?}",
        r_nl.diagnostics
    );
    assert_eq!(r_nl.smt_discharged, 0);
}

// ============================================================================
// 3. Non-Honor-System `zoom` Verification
// ============================================================================

#[test]
fn zoom_rejects_unknown_layers_unbound_vars_fake_defer_and_fake_context_local() {
    // Unknown source & target layer
    let unk_layer = r#"
        zoom BadLayer : PhantomFn <=[TS] PhantomSpec {
          sequential_bounded: true;
          invariant x == x;
          witness w := x;
        }
    "#;
    let r_ul = check_source(unk_layer);
    assert!(
        r_ul.diagnostics
            .iter()
            .any(|d| d.code == "E-Zoom-UnknownLayer"),
        "expected E-Zoom-UnknownLayer, got: {:?}",
        r_ul.diagnostics
    );

    // Unbound variable in invariant / witness / collapse mode (the `node_reuse` roast bug!)
    let unbound_var = r#"
        spec S { op f(x: Int) -> Int; }
        fn real_fn(x: Int) -> Int { return x; }
        zoom BadVar : real_fn <=[TS] S {
          sequential_bounded: true;
          invariant x == x;
          witness w := ghost_var;
          collapse mode node_reuse: unique -> pure;
        }
    "#;
    let r_uv = check_source(unbound_var);
    let unbound_count = r_uv
        .diagnostics
        .iter()
        .filter(|d| d.code == "E-Zoom-UnboundVar")
        .count();
    assert!(
        unbound_count >= 2,
        "expected E-Zoom-UnboundVar for both `ghost_var` and `node_reuse`, got: {:?}",
        r_uv.diagnostics
    );

    // Fake `via lexical_defer` when source fn has NO actual `defer` on `h`
    let fake_defer = r#"
        extern fn drop_h(h: 1 once Handle) -> ();
        spec S { op run() -> (); }
        fn no_defer_fn(h: 1 once Handle) -> () {
          drop_h(h);
          return ();
        }
        zoom FakeDefer : no_defer_fn <=[LIVE] S {
          invariant res == res;
          witness w := h;
          collapse mode h: once -> pure via lexical_defer;
        }
    "#;
    let r_fd = check_source(fake_defer);
    assert!(
        r_fd.diagnostics
            .iter()
            .any(|d| d.code == "E-Zoom-OnceCollapse"),
        "expected E-Zoom-OnceCollapse when no real defer exists, got: {:?}",
        r_fd.diagnostics
    );

    // Fake `via context_local` when source fn exposes `! Yield` in outer effect row with NO `provide`
    let fake_ctx_local = r#"
        effect Yield : LinearOneShot { op yield() -> () }
        spec S { op step() -> (); }
        fn leaks_yield(y: Cap<Yield>) -> () ! Yield {
          let _ = perform y.yield();
          return ();
        }
        zoom FakeCtxLocal : leaks_yield <=[LIVE] S {
          invariant res == res;
          witness w := y;
          collapse effect Yield via context_local;
        }
    "#;
    let r_fcl = check_source(fake_ctx_local);
    assert!(
        r_fcl
            .diagnostics
            .iter()
            .any(|d| d.code == "E-Zoom-EffectCollapse"),
        "expected E-Zoom-EffectCollapse when Yield is exposed in outer effect row, got: {:?}",
        r_fcl.diagnostics
    );

    // Genuine `defer` + genuine local `provide` succeeds!
    let genuine = r#"
        effect Yield : LinearOneShot { op yield() -> () }
        extern fn drop_h(h: 1 once Handle) -> ();
        spec S { op run() -> (); }
        fn genuine_fn(h: 1 once Handle) -> () {
          provide y : Cap<Yield> {
            defer h => drop_h(h) {
              let _ = perform y.yield();
            }
          };
          drop_h(h);
          return ();
        }
        zoom GenuineZoom : genuine_fn <=[LIVE] S {
          invariant res == res;
          witness w := h;
          collapse mode h: once -> pure via lexical_defer;
          collapse effect Yield via context_local;
        }
    "#;
    let r_gen = check_source(genuine);
    assert!(
        r_gen.is_ok(),
        "genuine defer + local provide should pass zoom verification: {:?}",
        r_gen.diagnostics
    );
}

// ============================================================================
// 4. `"hello world"` String Literals + Native Compilation + `E-Spec-StringLogic`
// ============================================================================

#[test]
fn hello_world_checks_evaluates_erases_and_compiles_to_native_binary() {
    let src = fs::read_to_string(examples_dir().join("hello_world.qme")).expect("read hello_world");
    let prog = parse_program(&src).expect("parse hello_world");
    let report = check_source(&src);
    assert!(report.is_ok(), "hello_world check failed: {:?}", report.diagnostics);

    // Pure eval + Grade-0 erasure equivalence
    let Item::Fn(ref main_fn) = prog.items[0] else {
        panic!("expected fn main");
    };
    let erased = erase_fn_grade0(main_fn);
    assert_eq!(eval_zero_arg_fn(main_fn), Ok(EvalValue::Int(0)));
    assert_eq!(eval_zero_arg_fn(&erased), Ok(EvalValue::Int(0)));

    // Native Rust codegen + rustc compile + execute verifying stdout == "hello world"
    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        ..Default::default()
    };
    let harness = r#"fn main() {
    let code = __qme_entry::main();
    assert_eq!(code, 0);
}
"#;
    // Wrap emitted module inside `mod __qme_entry` so `.qme` `fn main() -> Int` doesn't clash with Rust `fn main()`
    let emitted =
        qme_core::codegen_rust::emit_rust_from_source(&src, &opts).expect("emit hello_world rust");
    assert_eq!(emitted.erased_obs_stmts, 1);
    let bin_src = format!(
        "mod __qme_entry {{\n{}\n}}\n{harness}",
        emitted.rust_source
    );
    let _ = emit_rust_binary_source(&src, "fn main() {}", &opts); // smoke-check helper

    let tmp_dir = std::env::temp_dir().join("qme_m25_hello_world_test");
    fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    let rs_path = tmp_dir.join("hello_world.rs");
    let bin_path = tmp_dir.join("hello_world_bin");
    fs::write(&rs_path, &bin_src).expect("write rs");

    let compile_out = Command::new("rustc")
        .arg("--edition=2024")
        .arg("-O")
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("run rustc");
    assert!(
        compile_out.status.success(),
        "rustc failed:\n{}",
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let run_out = Command::new(&bin_path).output().expect("run hello_world_bin");
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "hello world\n");
}

#[test]
fn string_literals_remain_forbidden_in_spec_invariant_witness_and_proof() {
    let cases = [
        (
            "spec invariant",
            r#"spec S { invariant "x > 0" == "x > 0"; }"#,
        ),
        (
            "zoom invariant",
            r#"
                spec S { op f(x: Int) -> Int; }
                fn f(x: Int) -> Int { return x; }
                zoom Z : f <=[TS] S {
                  sequential_bounded: true;
                  invariant "always true" == "always true";
                  witness w := x;
                }
            "#,
        ),
        (
            "zoom witness",
            r#"
                spec S { op f(x: Int) -> Int; }
                fn f(x: Int) -> Int { return x; }
                zoom Z : f <=[TS] S {
                  sequential_bounded: true;
                  invariant x == x;
                  witness w := "fake witness";
                }
            "#,
        ),
        (
            "proof assert",
            r#"
                fn f(x: Int) -> Int {
                  proof { assert "x == x" == "x == x"; }
                  return x;
                }
            "#,
        ),
    ];

    for (label, src) in cases {
        let rep = check_source(src);
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.code == "E-Spec-StringLogic"),
            "case `{label}` expected E-Spec-StringLogic, got: {:?}",
            rep.diagnostics
        );
    }
}
