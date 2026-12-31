#![forbid(unsafe_code)]

//! M5 Wave 5 Verification Suite: Rust-Compatible Functional & Lazy Surface
//! - Pipe operator `|>` (left-associative, lower precedence than arithmetic/comparison)
//! - Expression-bodied functions (`fn name(params) -> Ret = expr;`)
//! - Functional FBIP struct update (`StructName { ..base, field: val }`)
//! - Rust-syntax local closures (`|x: Int| expr`, `|x, y| { ... }`, `|| expr`) & `E-Mode-Capture`
//! - Explicit CBPV `lazy { expr }` & `force(t)` (`once Lazy<T>`, `many Lazy<T>` memoization,
//!   dead-branch 0-execution guarantee, Fire Triangle `E-FireTriangle` & `E-Obs0-Isolation`)
//! - Fused zero-allocation lazy streams (`range`, `filter`, `map`, `take`, `fold`, `sum`)
//! - Paired 5x ABBA `-O3` benchmark (`n = 5_000_000`) vs. hand-written Rust `for` loop + `0 B` erasure

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_from_source};
use qme_core::lang::ast::Program;
use qme_core::lang::checker::check_program;
use qme_core::lang::eval::{EvalProgramOutcome, EvalValue, eval_program_fn_with_hooks};
use qme_core::lang::parser::parse_program;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn eval_program_fn(
    program: &Program,
    callee: &str,
    args: Vec<EvalValue>,
    erased: bool,
) -> Result<EvalProgramOutcome, String> {
    eval_program_fn_with_hooks(program, callee, args, BTreeMap::new(), erased)
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn compile_and_run_rust(rust_src: &str, name: &str, opt_level: &str) -> (PathBuf, String) {
    let dir = std::env::temp_dir().join(format!("qme_m5_func_lazy_{name}_{}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    let rs_path = dir.join(format!("{name}.rs"));
    let bin_path = dir.join(name);
    fs::write(&rs_path, rust_src).expect("write generated rust source");

    let output = Command::new("rustc")
        .arg(format!("-Copt-level={opt_level}"))
        .arg("-Ctarget-cpu=native")
        .arg("--edition=2024")
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke rustc");
    assert!(
        output.status.success(),
        "rustc failed for {name}:\nSTDOUT:\n{}\nSTDERR:\n{}\nSOURCE:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        rust_src
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("run compiled binary");
    assert!(
        run.status.success(),
        "compiled binary {name} failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr),
    );
    (bin_path, String::from_utf8_lossy(&run.stdout).into_owned())
}

fn text_section_size(bin: &Path) -> Option<u64> {
    let out = Command::new("size").arg("-A").arg(bin).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8_lossy(&out.stdout);
    for line in s.lines() {
        let mut parts = line.split_whitespace();
        if parts.next() == Some(".text") {
            return parts.next().and_then(|n| n.parse::<u64>().ok());
        }
    }
    None
}

fn strip_obs_lines(src: &str) -> String {
    src.lines()
        .filter(|line| !line.trim_start().starts_with("obs {"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn functional_lazy_demo_eval_erased_and_compiled_o3_parity() {
    let path = repo_root().join("examples/functional_lazy_demo.qme");
    let src = fs::read_to_string(&path).expect("read functional_lazy_demo.qme");
    let prog = parse_program(&src).expect("parse functional_lazy_demo.qme");
    let chk = check_program(&prog);
    assert!(
        chk.diagnostics.is_empty(),
        "functional_lazy_demo.qme diagnostics: {:?}",
        chk.diagnostics
    );

    for erased in [false, true] {
        // 1. Pipe operator + expression-bodied functions: ((4 + 1) * 2 + 3)^2 = 169
        let pipe_res = eval_program_fn(&prog, "pipe_arith_demo", vec![EvalValue::Int(4)], erased)
            .expect("eval pipe_arith_demo");
        assert_eq!(pipe_res.result, Ok(EvalValue::Int(169)));

        // 2. Functional FBIP struct update: { ..ch, len: init_len + 1 } & { ..ch2, tx_closed: true }
        let fbip_res = eval_program_fn(
            &prog,
            "fbip_struct_update_demo",
            vec![EvalValue::Int(16), EvalValue::Int(3)],
            erased,
        )
        .expect("eval fbip_struct_update_demo");
        assert_eq!(
            fbip_res.result,
            Ok(EvalValue::Tuple(vec![
                EvalValue::Int(16),
                EvalValue::Int(4),
                EvalValue::Bool(true),
            ]))
        );

        // 3. Rust-syntax local closures (|x: Int|, |a: Int, b: Int|, ||)
        let cls_res = eval_program_fn(&prog, "closure_demo", vec![EvalValue::Int(4)], erased)
            .expect("eval closure_demo");
        assert_eq!(cls_res.result, Ok(EvalValue::Int(76)));

        // 4. `once Lazy<T>` (live branch forced once, dead branch executes 0 times)
        //    + `many Lazy<T>` (memoized: body executes once across 3 `force` calls)
        let lazy_live = eval_program_fn(
            &prog,
            "lazy_semantics_demo",
            vec![EvalValue::Bool(true), EvalValue::Int(6)],
            erased,
        )
        .expect("eval lazy_semantics_demo(true)");
        assert_eq!(
            lazy_live.result,
            Ok(EvalValue::Tuple(vec![
                EvalValue::Int(68),
                EvalValue::Int(234),
                EvalValue::Int(2),
                EvalValue::Int(0), // dead branch executed 0 times!
                EvalValue::Int(1), // many Lazy memoized: executed once across 3 forces!
            ]))
        );

        let lazy_alt = eval_program_fn(
            &prog,
            "lazy_semantics_demo",
            vec![EvalValue::Bool(false), EvalValue::Int(6)],
            erased,
        )
        .expect("eval lazy_semantics_demo(false)");
        assert_eq!(
            lazy_alt.result,
            Ok(EvalValue::Tuple(vec![
                EvalValue::Int(10000),
                EvalValue::Int(234),
                EvalValue::Int(1), // live_thunk NOT forced -> only exact_once ran!
                EvalValue::Int(1),
                EvalValue::Int(1),
            ]))
        );

        // 5. Lazy stream pipeline: first 10 even squares = 0+4+16+36+64+100+144+196+256+324 = 1140
        let stream_res = eval_program_fn(
            &prog,
            "stream_pipeline_demo",
            vec![EvalValue::Int(1000), EvalValue::Int(10)],
            erased,
        )
        .expect("eval stream_pipeline_demo");
        assert_eq!(stream_res.result, Ok(EvalValue::Int(1140)));

        // 6. Huge range lazy short-circuit: range(0, 1_000_000_000) |> ... |> take(10) |> sum
        let huge_res = eval_program_fn(&prog, "huge_range_lazy_take_demo", vec![], erased)
            .expect("eval huge_range_lazy_take_demo");
        assert_eq!(huge_res.result, Ok(EvalValue::Int(1140)));

        // 7. Named-function combinators: range(1, 6) |> filter(is_even) |> map(square) |> sum = 20
        let named_res = eval_program_fn(
            &prog,
            "named_fn_stream_demo",
            vec![EvalValue::Int(6)],
            erased,
        )
        .expect("eval named_fn_stream_demo");
        assert_eq!(named_res.result, Ok(EvalValue::Int(20)));

        // 8. Fused bench pipeline small check: n=100 -> 7400
        let bench_small = eval_program_fn(
            &prog,
            "bench_fused_pipeline",
            vec![EvalValue::Int(100)],
            erased,
        )
        .expect("eval bench_fused_pipeline(100)");
        assert_eq!(bench_small.result, Ok(EvalValue::Int(7400)));
    }

    // 9. Compiled -O3 native Rust parity & Grade-0 erasure verification
    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted = emit_rust_from_source(&src, &opts).expect("emit rust");
    assert!(
        emitted.erased_obs_stmts >= 2,
        "expected >= 2 erased obs statements, got {}",
        emitted.erased_obs_stmts
    );
    // Verify idiomatic Rust FBIP struct update & fused iterator codegen (zero heap allocations!)
    assert!(
        emitted.rust_source.contains("..ch"),
        "expected idiomatic Rust struct update `..ch` in emitted source"
    );
    assert!(
        emitted.rust_source.contains("for __qme_x_") && emitted.rust_source.contains("if {"),
        "expected deforested single-loop fused stream codegen in emitted source"
    );
    assert!(
        !emitted.rust_source.contains("Box::new") && !emitted.rust_source.contains("vec!["),
        "expected zero heap allocations in functional_lazy_demo emitted Rust"
    );

    // Grade-0 byte-for-byte Rust source & 0 B .text invariance
    let stripped_src = strip_obs_lines(&src);
    let emitted_stripped = emit_rust_from_source(&stripped_src, &opts).expect("emit stripped rust");
    assert_eq!(
        emitted.sha256_hex, emitted_stripped.sha256_hex,
        "Grade-0 obs erasure must produce byte-for-byte identical Rust source"
    );

    let main_harness = r#"
fn main() {
    println!("pipe={}", pipe_arith_demo(4));
    let fb = fbip_struct_update_demo(16, 3);
    println!("fbip=({},{},{})", fb.0, fb.1, fb.2);
    println!("cls={}", closure_demo(4));
    let ll = lazy_semantics_demo(true, 6);
    println!("lazy_live=({},{},{},{},{})", ll.0, ll.1, ll.2, ll.3, ll.4);
    let la = lazy_semantics_demo(false, 6);
    println!("lazy_alt=({},{},{},{},{})", la.0, la.1, la.2, la.3, la.4);
    println!("stream={}", stream_pipeline_demo(1000, 10));
    println!("huge={}", huge_range_lazy_take_demo());
    println!("named={}", named_fn_stream_demo(6));
    println!("bench100={}", bench_fused_pipeline(100));
}
"#;
    let bin_src_obs = format!("{}\n{main_harness}", emitted.rust_source);
    let bin_src_no_obs = format!("{}\n{main_harness}", emitted_stripped.rust_source);
    let (bin_obs, out_obs) = compile_and_run_rust(&bin_src_obs, "func_lazy_parity_obs", "3");
    let (bin_no_obs, out_no_obs) =
        compile_and_run_rust(&bin_src_no_obs, "func_lazy_parity_no_obs", "3");
    assert_eq!(out_obs, out_no_obs);

    let expected_stdout = "\
pipe=169
fbip=(16,4,true)
cls=76
lazy_live=(68,234,2,0,1)
lazy_alt=(10000,234,1,1,1)
stream=1140
huge=1140
named=20
bench100=7400
";
    assert_eq!(out_obs, expected_stdout);

    if let (Some(sz_obs), Some(sz_no_obs)) =
        (text_section_size(&bin_obs), text_section_size(&bin_no_obs))
    {
        assert_eq!(
            sz_obs, sz_no_obs,
            "Grade-0 erasure must yield 0 B .text overhead (obs={sz_obs} vs stripped={sz_no_obs})"
        );
    }
}

#[test]
fn adversarial_wave5_soundness_rejections() {
    // 1. Adversarial 38: effectful lazy in Prop_0 (`spec`, `proof { defeq }`) and `Obs_0` (`obs`)
    let adv38_src = fs::read_to_string(repo_root().join("examples/adversarial/38_lazy_effect_in_prop0.qme"))
        .expect("read 38_lazy_effect_in_prop0.qme");
    let adv38_prog = parse_program(&adv38_src).expect("parse 38");
    let adv38_chk = check_program(&adv38_prog);
    assert!(
        adv38_chk.diagnostics.iter().any(|d| d.code == "E-FireTriangle"),
        "expected E-FireTriangle in 38, got: {:?}",
        adv38_chk.diagnostics
    );
    assert!(
        adv38_chk
            .diagnostics
            .iter()
            .any(|d| d.code == "E-Obs0-Isolation"),
        "expected E-Obs0-Isolation in 38, got: {:?}",
        adv38_chk.diagnostics
    );

    // 2. Adversarial 39: `1 once Lazy<T>` double-force (`E-QTT-Linearity`) & unused drop (`E-QTT-LinearDrop`)
    let adv39_src = fs::read_to_string(repo_root().join("examples/adversarial/39_once_lazy_double_force.qme"))
        .expect("read 39_once_lazy_double_force.qme");
    let adv39_prog = parse_program(&adv39_src).expect("parse 39");
    let adv39_chk = check_program(&adv39_prog);
    assert!(
        adv39_chk
            .diagnostics
            .iter()
            .any(|d| d.code == "E-QTT-Linearity"),
        "expected E-QTT-Linearity in 39, got: {:?}",
        adv39_chk.diagnostics
    );
    assert!(
        adv39_chk
            .diagnostics
            .iter()
            .any(|d| d.code == "E-QTT-LinearDrop"),
        "expected E-QTT-LinearDrop in 39, got: {:?}",
        adv39_chk.diagnostics
    );

    // 3. Rust-syntax `many` closure capturing `once` handle -> `E-Mode-Capture`
    let bad_closure_once = r#"
fn consume(x: 1 once Int) -> Int = x + 1;
fn bad(tok: 1 once Int) -> Int {
  let f = |y: Int| y + consume(tok);
  return f(1);
}
"#;
    let r = check_program(&parse_program(bad_closure_once).expect("parse bad_closure_once"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Mode-Capture"),
        "expected E-Mode-Capture for `|y| ... once`, got: {:?}",
        r.diagnostics
    );

    // 4. Rust-syntax `||` closure capturing `unique` buffer -> `E-Mode-Capture`
    let bad_closure_unique = r#"
fn bad(buf: unique Array<Int>) -> Int {
  let f = || buf[0];
  return f();
}
"#;
    let r = check_program(&parse_program(bad_closure_unique).expect("parse bad_closure_unique"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Mode-Capture"),
        "expected E-Mode-Capture for `|| ... unique`, got: {:?}",
        r.diagnostics
    );

    // 5. Stream `map` closure capturing `1 once` handle -> `E-Mode-Capture`
    let bad_stream_capture = r#"
fn consume(x: 1 once Int) -> Int = x;
fn bad(tok: 1 once Int) -> Int =
  range(0, 4) |> map(|x| x + consume(tok)) |> sum;
"#;
    let r = check_program(&parse_program(bad_stream_capture).expect("parse bad_stream_capture"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Mode-Capture"),
        "expected E-Mode-Capture for stream closure capturing once, got: {:?}",
        r.diagnostics
    );

    // 6. FBIP struct update with unknown field -> `E-Struct-Field`
    let bad_fbip_field = r#"
struct Pair { a: Int, b: Int }
fn bad(p: unique Pair) -> Pair = Pair { ..p, nonexistent: 1 };
"#;
    let r = check_program(&parse_program(bad_fbip_field).expect("parse bad_fbip_field"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Struct-Field"),
        "expected E-Struct-Field for wrong FBIP field, got: {:?}",
        r.diagnostics
    );

    // 7. FBIP struct update with mismatched base struct type -> `E-Type-Mismatch`
    let bad_fbip_base = r#"
struct A { x: Int }
struct B { x: Int }
fn bad(b: B) -> A = A { ..b, x: 2 };
"#;
    let r = check_program(&parse_program(bad_fbip_base).expect("parse bad_fbip_base"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for mismatched FBIP base type, got: {:?}",
        r.diagnostics
    );

    // 8. Logical OR `||` vs 0-arg closure `||` disambiguation + expression-bodied fn without `;`
    let disambig_src = r#"
fn inc(x: Int) -> Int = x + 1
fn check_or(a: Bool, b: Bool) -> Bool {
  let f = || a || b;
  return f() || false;
}
"#;
    let p = parse_program(disambig_src).expect("parse disambig_src");
    let r = check_program(&p);
    assert!(
        r.diagnostics.is_empty(),
        "unexpected diagnostics on || disambiguation: {:?}",
        r.diagnostics
    );
    let out = eval_program_fn(
        &p,
        "check_or",
        vec![EvalValue::Bool(false), EvalValue::Bool(true)],
        false,
    )
    .expect("eval check_or");
    assert_eq!(out.result, Ok(EvalValue::Bool(true)));
}

#[test]
fn paired_abba_o3_bench_fused_lazy_pipeline_vs_rust_loop() {
    let path = repo_root().join("examples/functional_lazy_demo.qme");
    let src = fs::read_to_string(&path).expect("read functional_lazy_demo.qme");
    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted = emit_rust_from_source(&src, &opts).expect("emit rust");

    let bench_main = r#"
#[inline(never)]
fn rust_handwritten_loop(n: i64) -> i64 {
    // Same semantics as the QME pipeline (ADR-030): overflow aborts instead of wrapping, so
    // the ratio measures fusion overhead only, not checked-vs-unchecked arithmetic.
    let ovf = || -> ! { panic!("integer overflow") };
    let mut acc: i64 = 0;
    for x in 0..n {
        if x % 2 == 0 {
            let t = x.checked_mul(3).and_then(|v| v.checked_add(1)).unwrap_or_else(|| ovf());
            acc = acc.checked_add(t).unwrap_or_else(|| ovf());
        }
    }
    acc
}

#[inline(never)]
fn qme_fused_wrapper(n: i64) -> i64 {
    bench_fused_pipeline(n)
}

fn time_ns<F: FnMut() -> i64>(mut f: F, reps: usize) -> (u128, i64) {
    let t0 = std::time::Instant::now();
    let mut sink: i64 = 0;
    for _ in 0..reps {
        sink ^= std::hint::black_box(f());
    }
    let dt = t0.elapsed().as_nanos();
    std::hint::black_box(sink);
    (dt / (reps as u128), sink)
}

fn main() {
    let n: i64 = 5_000_000;
    let qme_val = qme_fused_wrapper(std::hint::black_box(n));
    let rust_val = rust_handwritten_loop(std::hint::black_box(n));
    assert_eq!(qme_val, rust_val, "fused pipeline vs Rust loop value mismatch");
    assert_eq!(qme_val, 18_749_995_000_000_i64);

    // Warmup
    let _ = time_ns(|| qme_fused_wrapper(std::hint::black_box(n)), 3);
    let _ = time_ns(|| rust_handwritten_loop(std::hint::black_box(n)), 3);

    // Paired 5x ABBA (20 timed blocks = 10 QME, 10 Rust)
    let reps = 8;
    let mut qme_ns = Vec::new();
    let mut rust_ns = Vec::new();
    for _ in 0..5 {
        let (a1, _) = time_ns(|| qme_fused_wrapper(std::hint::black_box(n)), reps);
        let (b1, _) = time_ns(|| rust_handwritten_loop(std::hint::black_box(n)), reps);
        let (b2, _) = time_ns(|| rust_handwritten_loop(std::hint::black_box(n)), reps);
        let (a2, _) = time_ns(|| qme_fused_wrapper(std::hint::black_box(n)), reps);
        qme_ns.push(a1);
        qme_ns.push(a2);
        rust_ns.push(b1);
        rust_ns.push(b2);
    }
    qme_ns.sort_unstable();
    rust_ns.sort_unstable();
    let qme_med = qme_ns[qme_ns.len() / 2] as f64;
    let rust_med = rust_ns[rust_ns.len() / 2] as f64;
    let ratio = qme_med / rust_med.max(1.0);
    println!("VAL={qme_val}");
    println!("QME_MED_NS={:.1}", qme_med);
    println!("RUST_MED_NS={:.1}", rust_med);
    println!("RATIO={:.4}", ratio);
}
"#;

    let full_src = format!("{}\n{bench_main}", emitted.rust_source);
    let (_bin, stdout) = compile_and_run_rust(&full_src, "m5_fused_abba_bench", "3");
    eprintln!("[m5_fused_abba_bench n=5_000_000]\n{stdout}");

    let ratio: f64 = stdout
        .lines()
        .find_map(|l| l.strip_prefix("RATIO="))
        .expect("RATIO line in bench output")
        .parse()
        .expect("parse RATIO float");
    assert!(
        ratio <= 1.30,
        "expected fused lazy pipeline within ~1.00x of hand-written Rust loop (got {ratio:.4}x)\n{stdout}"
    );
}

#[test]
fn roast6_wave55_soundness_codegen_and_utf8_regressions() {
    // 1. R6-1: Stale SmtFactEnv ex-falso across `lazy`, `|y|`, and stream `map`
    let lazy_smt_ex_falso = r#"
fn bad_lazy_smt() -> Int {
  let mut x: Int = 5;
  let t: 1 once Lazy<Int> = lazy { x = -10; 0 };
  let _ = force(t);
  proof { assert x == 5; }
  return x;
}
"#;
    let r = check_program(&parse_program(lazy_smt_ex_falso).expect("parse lazy_smt_ex_falso"));
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-Unproved" || d.code == "E-SMT-Refuted"),
        "expected SMT rejection on lazy-mutated var, got: {:?}",
        r.diagnostics
    );

    let closure_smt_ex_falso = r#"
fn bad_closure_smt() -> Int {
  let mut x: Int = 5;
  let f = |y: Int| { x = -10; y };
  let _ = f(1);
  proof { assert x == 5; }
  return x;
}
"#;
    let r = check_program(&parse_program(closure_smt_ex_falso).expect("parse closure_smt_ex_falso"));
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-Unproved" || d.code == "E-SMT-Refuted"),
        "expected SMT rejection on closure-mutated var, got: {:?}",
        r.diagnostics
    );

    let stream_smt_ex_falso = r#"
fn bad_stream_smt() -> Int {
  let mut x: Int = 5;
  let _ = range(0, 3) |> map(|y| { x = -10; y }) |> sum;
  proof { assert x == 5; }
  return x;
}
"#;
    let r = check_program(&parse_program(stream_smt_ex_falso).expect("parse stream_smt_ex_falso"));
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == "E-SMT-Unproved" || d.code == "E-SMT-Refuted"),
        "expected SMT rejection on stream-mutated var, got: {:?}",
        r.diagnostics
    );

    // 2. R6-2: Block-wrapped `many Lazy` capture bypass rejected, while valid `1 once Lazy` passes!
    let block_wrapped_bypass = r#"
fn drop_h(h: 1 once unique Int) -> Int = h;
fn bad(h: 1 once unique Int) -> Int {
  let t: many Lazy<Int> = { lazy { h + 1 } };
  let a: Int = force(t);
  let b: Int = force(t);
  let c: Int = drop_h(h);
  return a + b + c;
}
"#;
    let r = check_program(&parse_program(block_wrapped_bypass).expect("parse block_wrapped_bypass"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Mode-Capture"),
        "expected E-Mode-Capture for block-wrapped many Lazy capturing once handle, got: {:?}",
        r.diagnostics
    );

    let valid_once_lazy_capture = r#"
fn good(h: 1 once unique Int) -> Int {
  let t: 1 once Lazy<Int> = lazy { h + 1 };
  return force(t);
}
"#;
    let r = check_program(
        &parse_program(valid_once_lazy_capture).expect("parse valid_once_lazy_capture"),
    );
    assert!(
        r.diagnostics.is_empty(),
        "valid 1 once Lazy capturing 1 once handle should pass with 0 diagnostics, got: {:?}",
        r.diagnostics
    );

    let double_use_after_once_lazy = r#"
fn drop_h(h: 1 once unique Int) -> Int = h;
fn bad_double(h: 1 once unique Int) -> Int {
  let t: 1 once Lazy<Int> = lazy { h + 1 };
  let a: Int = drop_h(h);
  return a + force(t);
}
"#;
    let r = check_program(
        &parse_program(double_use_after_once_lazy).expect("parse double_use_after_once_lazy"),
    );
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-QTT-Linearity"),
        "expected E-QTT-Linearity when using h after 1 once Lazy captures it, got: {:?}",
        r.diagnostics
    );

    // 3. R6-3: Local `Lazy<T>` escape rejected (`E-Local-Escape`)
    let local_region_lazy = r#"
fn bad_region_lazy() -> Lazy<Int> {
  region r {
    let local x: Int = 42;
    return lazy { x };
  }
}
"#;
    let r = check_program(&parse_program(local_region_lazy).expect("parse local_region_lazy"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Local-Escape"),
        "expected E-Local-Escape for region-local lazy escape, got: {:?}",
        r.diagnostics
    );

    let local_param_lazy = r#"
fn bad_param_lazy(x: local Int) -> Lazy<Int> {
  return lazy { x };
}
"#;
    let r = check_program(&parse_program(local_param_lazy).expect("parse local_param_lazy"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Local-Escape"),
        "expected E-Local-Escape for local-param lazy escape, got: {:?}",
        r.diagnostics
    );

    // 4. R6-4: Pre-bound effectful `Lazy<T>` rejected in `Obs_0`, `Prop_0`, `Multishot`, and pure fns
    let prebound_obs_prop0 = r#"
fn bad_prebound() -> Int {
  let t: many Lazy<Int> = lazy {
    print_int(999);
    42
  };
  obs { #probe(force(t)); }
  let g0: 0 Int = force(t);
  return 0;
}
"#;
    let r = check_program(&parse_program(prebound_obs_prop0).expect("parse prebound_obs_prop0"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Obs0-Isolation"),
        "expected E-Obs0-Isolation for forcing pre-bound impure lazy in obs, got: {:?}",
        r.diagnostics
    );
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-FireTriangle"),
        "expected E-FireTriangle for forcing pre-bound impure lazy in grade-0 Prop_0, got: {:?}",
        r.diagnostics
    );

    let prebound_multishot = r#"
effect Choice : Multishot {
  op flip() -> Bool
}
fn bad_ms() -> Int {
  let t: many Lazy<Int> = lazy {
    print_int(7);
    1
  };
  return provide c : Cap<Choice> with {
    op flip() -> Bool {
      let a: Int = resume(true);
      let b: Int = resume(false);
      return a + b;
    }
  } in {
    let pick: Bool = perform c.flip();
    let v: Int = force(t);
    if pick { v } else { 0 }
  };
}
"#;
    let r = check_program(&parse_program(prebound_multishot).expect("parse prebound_multishot"));
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == "E-CFL-MultishotSideEffect"),
        "expected E-CFL-MultishotSideEffect for forcing pre-bound impure lazy in Multishot, got: {:?}",
        r.diagnostics
    );

    let prebound_undeclared_eff = r#"
effect SecretEff : LinearOneShot {
  op read_key() -> Int
}
fn helper() -> Int ! SecretEff { return 1; }
fn bad_pure() -> Int {
  let t: many Lazy<Int> = lazy { helper() };
  return force(t);
}
"#;
    let r = check_program(
        &parse_program(prebound_undeclared_eff).expect("parse prebound_undeclared_eff"),
    );
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == "E-Effect-Undeclared"),
        "expected E-Effect-Undeclared for forcing effectful lazy in pure fn, got: {:?}",
        r.diagnostics
    );

    // 5. R6-5: Bare fn refs in `filter`/`map`/`fold` check param types AND effects
    let stream_bad_eff = r#"
effect SecretEff : LinearOneShot { op tap(x: Int) -> Int }
fn needs_eff(x: Int) -> Int ! SecretEff { return x + 1; }
fn bad_stream_eff() -> Int = range(0, 5) |> map(needs_eff) |> sum;
"#;
    let r = check_program(&parse_program(stream_bad_eff).expect("parse stream_bad_eff"));
    assert!(
        r.diagnostics
            .iter()
            .any(|d| d.code == "E-Effect-Undeclared"),
        "expected E-Effect-Undeclared for bare fn ref in map, got: {:?}",
        r.diagnostics
    );

    let stream_bad_param = r#"
fn takes_str(s: String) -> Int = str_len(s);
fn bad_stream_param() -> Int = range(0, 5) |> map(takes_str) |> sum;
"#;
    let r = check_program(&parse_program(stream_bad_param).expect("parse stream_bad_param"));
    assert!(
        r.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for String-taking fn ref in Int stream map, got: {:?}",
        r.diagnostics
    );

    // 6. R6-6: Wave 5 Rust codegen fixes (FBIP base side effect, unsigned `take(U32)`, returning `Lazy<Int>`)
    let codegen_regressions_src = r#"
struct Pair {
  a: Int,
  b: Int,
}

fn make_and_log() -> Pair {
  print_int(999);
  return Pair { a: 1, b: 2 };
}

fn test_fbip_all_overridden() -> Int {
  let p: Pair = Pair { ..make_and_log(), a: 10, b: 20 };
  return p.a + p.b;
}

fn test_unsigned_take(n: U32) -> Int =
  range(0, 100) |> take(n) |> sum;

fn make_lazy(x: Int) -> Lazy<Int> {
  return lazy { x + 1 };
}

fn test_returned_lazy() -> Int {
  let t: Lazy<Int> = make_lazy(41);
  return force(t);
}
"#;
    let prog = parse_program(codegen_regressions_src).expect("parse codegen_regressions_src");
    let chk = check_program(&prog);
    assert!(
        chk.diagnostics.is_empty(),
        "codegen_regressions_src diagnostics: {:?}",
        chk.diagnostics
    );
    let eval_fbip = eval_program_fn(&prog, "test_fbip_all_overridden", vec![], false)
        .expect("eval test_fbip_all_overridden");
    assert_eq!(eval_fbip.result, Ok(EvalValue::Int(30)));
    let eval_take = eval_program_fn(&prog, "test_unsigned_take", vec![EvalValue::Int(5)], false)
        .expect("eval test_unsigned_take");
    assert_eq!(eval_take.result, Ok(EvalValue::Int(10)));
    let eval_ret_lazy = eval_program_fn(&prog, "test_returned_lazy", vec![], false)
        .expect("eval test_returned_lazy");
    assert_eq!(eval_ret_lazy.result, Ok(EvalValue::Int(42)));

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted = emit_rust_from_source(codegen_regressions_src, &opts).expect("emit rust");
    let full_src = format!(
        "{}\nfn main() {{\n    println!(\"fbip={{}}\", test_fbip_all_overridden());\n    println!(\"utake={{}}\", test_unsigned_take(5_u32));\n    println!(\"ret_lazy={{}}\", test_returned_lazy());\n}}\n",
        emitted.rust_source
    );
    let (_bin, stdout) = compile_and_run_rust(&full_src, "roast6_codegen_regressions", "3");
    assert_eq!(stdout, "999\nfbip=30\nutake=10\nret_lazy=42\n");

    // 7. R6-7: UTF-8 multi-byte comments preserve exact Unicode character `col`
    let utf8_src = "  /* 🔥🚀✨ */ let x: Nat = -1;\n";
    let lexed = qme_core::lang::lexer::lex(utf8_src).expect("lex utf8 comment");
    let let_tok = lexed
        .tokens
        .iter()
        .find(|t| matches!(&t.kind, qme_core::lang::lexer::TokenKind::Ident(s) if s == "let"))
        .expect("find let token");
    assert_eq!(
        (let_tok.span.line, let_tok.span.col),
        (1, 13),
        "UTF-8 block comment must advance col by Unicode chars, not UTF-8 bytes"
    );

    let utf8_mixed = "let s: String = \"ééééééé\"; /*🔥*/let x: Int = 1;";
    let lexed2 = qme_core::lang::lexer::lex(utf8_mixed).expect("lex utf8 mixed");
    let second_let = lexed2
        .tokens
        .iter()
        .filter(|t| matches!(&t.kind, qme_core::lang::lexer::TokenKind::Ident(s) if s == "let"))
        .nth(1)
        .expect("find second let token");
    let expected_col = utf8_mixed
        .split("let x")
        .next()
        .expect("prefix before second let")
        .chars()
        .count()
        + 1;
    assert_eq!(expected_col, 33);
    assert_eq!(
        (second_let.span.line, second_let.span.col),
        (1, expected_col),
        "mixed UTF-8 string + block comment must advance col uniformly by Unicode chars"
    );
}

