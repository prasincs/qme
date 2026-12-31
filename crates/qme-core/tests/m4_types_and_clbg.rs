#![forbid(unsafe_code)]
//! M4 Track 1 Integration Tests & Paired ABBA CLBG `f64` Benchmarks:
//!
//! 1. `clbg_nbody_eval_erased_and_native_parity`: Verifies `examples/clbg_nbody.qme` in
//!    `checker.rs`, `eval.rs` (original & Grade-0 erased), and compiled `-O3` native Rust
//!    with exact CLBG 9-digit energy checksums (`-0.169075164` -> `-0.169087605`).
//! 2. `clbg_spectral_norm_eval_erased_and_native_parity`: Verifies `examples/clbg_spectral_norm.qme`
//!    in `checker.rs`, `eval.rs` (original & Grade-0 erased), and compiled `-O3` native Rust,
//!    including exact CLBG `spectral_norm(100) == 1.274224153`.
//! 3. `generic_collections_eval_erased_and_native_parity`: Verifies `examples/generic_collections.qme`
//!    AST `type_params`, emitted generic Rust `<T: Clone + PartialEq>`, `eval.rs` (original &
//!    Grade-0 erased), and compiled `-O3` native Rust parity `(117, true)`.
//! 4. `type_safety_float_secret_fixed_width_and_generics`: Verifies strict `Int + Float`
//!    rejection (`E-Type-Mismatch`), `secret Float` / `secret` float-op rejection
//!    (`E-CT-VarTimeOp`, `ADR-019`), `qme-smt` LIA exclusion of `Float`, generic unification
//!    mismatches (`E-Type-Mismatch`), and fixed-width integer (`U8`/`U32`/`U64`/`I64`/`Usize`)
//!    checking + native Rust codegen parity.
//! 5. `paired_abba_clbg_f64_benchmarks_vs_rust`: Runs paired 3-trial ABBA benchmarks comparing
//!    compiled `.qme` `-O3 -C target-cpu=native` `clbg_nbody(500_000)` and `clbg_spectral_norm(500)`
//!    directly against hand-written `-O3 -C target-cpu=native` Rust baselines.

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::ast::Item;
use qme_core::lang::{
    EvalValue, build_fn_tables, check_source, eval_zero_arg_in_program, parse_program,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);
static BENCH_LOCK: Mutex<()> = Mutex::new(());

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn examples_dir() -> PathBuf {
    repo_root().join("examples")
}

fn unique_temp_dir(tag: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("qme_m4_{tag}_{pid}_{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn compile_rust_binary(rs_path: &Path, bin_path: &Path, native_cpu: bool) {
    let mut cmd = Command::new("rustc");
    cmd.arg("-C").arg("opt-level=3");
    if native_cpu {
        cmd.arg("-C").arg("target-cpu=native");
    }
    cmd.arg("--edition=2024")
        .arg("-o")
        .arg(bin_path)
        .arg(rs_path);
    let out = cmd.output().expect("spawn rustc");
    assert!(
        out.status.success(),
        "rustc failed for {}:\nstdout:\n{}\nstderr:\n{}",
        rs_path.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn run_binary_stdout(bin_path: &Path) -> String {
    let out = Command::new(bin_path).output().expect("run compiled binary");
    assert!(
        out.status.success(),
        "binary {} failed:\nstdout:\n{}\nstderr:\n{}",
        bin_path.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn median_f64(mut vals: Vec<f64>) -> f64 {
    vals.sort_by(|a, b| a.total_cmp(b));
    let n = vals.len();
    if n % 2 == 1 {
        vals[n / 2]
    } else {
        0.5 * (vals[n / 2 - 1] + vals[n / 2])
    }
}

// ============================================================================
// Test 1: `examples/clbg_nbody.qme` Parity & Exact CLBG Energy Checksums
// ============================================================================

#[test]
fn clbg_nbody_eval_erased_and_native_parity() {
    let _guard = BENCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("clbg_nbody");
    let src = fs::read_to_string(examples_dir().join("clbg_nbody.qme")).expect("read clbg_nbody");

    let report = check_source(&src);
    assert!(
        report.diagnostics.is_empty(),
        "expected 0 diagnostics for clbg_nbody.qme, got: {:?}",
        report.diagnostics
    );

    let program = parse_program(&src).expect("parse clbg_nbody");
    let (orig_fns, erased_fns) = build_fn_tables(&program);
    let v_orig =
        eval_zero_arg_in_program(&orig_fns["demo_nbody_1000"], &orig_fns).expect("eval orig");
    let v_erased =
        eval_zero_arg_in_program(&erased_fns["demo_nbody_1000"], &erased_fns).expect("eval erased");
    assert_eq!(v_orig, v_erased, "Grade-0 erasure must preserve exact f64 bits");

    let EvalValue::Tuple(elems) = &v_orig else {
        panic!("expected tuple from demo_nbody_1000, got {v_orig}");
    };
    let (EvalValue::Float(e0), EvalValue::Float(e1)) = (&elems[0], &elems[1]) else {
        panic!("expected (Float, Float), got {v_orig}");
    };
    assert_eq!(format!("{e0:.9}"), "-0.169075164");
    assert_eq!(format!("{e1:.9}"), "-0.169087605");

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let main_body = r#"
let (e0, e1) = demo_nbody_1000();
let e_run = run_nbody(1000_i64);
println!("{:.9} {:.9} {:.9}", e0, e1, e_run);
"#;
    let emitted = emit_rust_binary_source(&src, main_body, &opts).expect("emit clbg_nbody rust");
    let rs_path = dir.join("clbg_nbody.rs");
    let bin_path = dir.join("clbg_nbody");
    fs::write(&rs_path, &emitted.rust_source).expect("write rs");
    compile_rust_binary(&rs_path, &bin_path, false);

    let out = run_binary_stdout(&bin_path);
    assert_eq!(out, "-0.169075164 -0.169087605 -0.169087605");

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 2: `examples/clbg_spectral_norm.qme` Parity & Exact CLBG Norm Checksum
// ============================================================================

#[test]
fn clbg_spectral_norm_eval_erased_and_native_parity() {
    let _guard = BENCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("clbg_spectral_norm");
    let src = fs::read_to_string(examples_dir().join("clbg_spectral_norm.qme"))
        .expect("read clbg_spectral_norm");

    let report = check_source(&src);
    assert!(
        report.diagnostics.is_empty(),
        "expected 0 diagnostics for clbg_spectral_norm.qme, got: {:?}",
        report.diagnostics
    );

    let program = parse_program(&src).expect("parse clbg_spectral_norm");
    let (orig_fns, erased_fns) = build_fn_tables(&program);
    let v_orig = eval_zero_arg_in_program(&orig_fns["demo_spectral_norm_20"], &orig_fns)
        .expect("eval orig");
    let v_erased = eval_zero_arg_in_program(&erased_fns["demo_spectral_norm_20"], &erased_fns)
        .expect("eval erased");
    assert_eq!(v_orig, v_erased, "Grade-0 erasure must preserve exact f64 bits");

    let EvalValue::Float(norm20_eval) = v_orig else {
        panic!("expected Float from demo_spectral_norm_20, got {v_orig}");
    };

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let main_body = if cfg!(debug_assertions) {
        r#"
let n20 = demo_spectral_norm_20();
let n100 = spectral_norm(100_i64);
println!("{:.9} {:.9}", n20, n100);
"#
    } else {
        r#"
let n20 = demo_spectral_norm_20();
let n100 = spectral_norm(100_i64);
let n5500 = spectral_norm(5500_i64);
println!("{:.9} {:.9} {:.9}", n20, n100, n5500);
"#
    };
    let emitted =
        emit_rust_binary_source(&src, main_body, &opts).expect("emit clbg_spectral_norm rust");
    let rs_path = dir.join("clbg_spectral_norm.rs");
    let bin_path = dir.join("clbg_spectral_norm");
    fs::write(&rs_path, &emitted.rust_source).expect("write rs");
    compile_rust_binary(&rs_path, &bin_path, false);

    let out = run_binary_stdout(&bin_path);
    let parts: Vec<&str> = out.split_whitespace().collect();
    assert_eq!(parts[0], format!("{norm20_eval:.9}"));
    assert_eq!(
        parts[1], "1.274219991",
        "CLBG spectral_norm(100) must match exact 9-digit value 1.274219991"
    );
    if !cfg!(debug_assertions) {
        assert_eq!(
            parts[2], "1.274224153",
            "CLBG spectral_norm(5500) must match exact official 9-digit reference 1.274224153"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 3: `examples/generic_collections.qme` Real Parametric Generics Parity
// ============================================================================

#[test]
fn generic_collections_eval_erased_and_native_parity() {
    let _guard = BENCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("generic_collections");
    let src = fs::read_to_string(examples_dir().join("generic_collections.qme"))
        .expect("read generic_collections");

    let report = check_source(&src);
    assert!(
        report.diagnostics.is_empty(),
        "expected 0 diagnostics for generic_collections.qme, got: {:?}",
        report.diagnostics
    );

    let program = parse_program(&src).expect("parse generic_collections");
    // Verify real parsed AST type_params (no longer skipped!)
    for item in &program.items {
        match item {
            Item::Struct(st) if st.name == "Pair" => {
                assert_eq!(st.type_params, vec!["A".to_string(), "B".to_string()]);
            }
            Item::Enum(en) if en.name == "Maybe" => {
                assert_eq!(en.type_params, vec!["T".to_string()]);
            }
            Item::Fn(f) if f.name == "swap_pair" => {
                assert_eq!(f.type_params, vec!["A".to_string(), "B".to_string()]);
            }
            Item::Fn(f) if f.name == "unwrap_or" => {
                assert_eq!(f.type_params, vec!["T".to_string()]);
            }
            _ => {}
        }
    }

    let (orig_fns, erased_fns) = build_fn_tables(&program);
    let v_orig =
        eval_zero_arg_in_program(&orig_fns["demo_generics"], &orig_fns).expect("eval orig");
    let v_erased =
        eval_zero_arg_in_program(&erased_fns["demo_generics"], &erased_fns).expect("eval erased");
    assert_eq!(v_orig, v_erased);
    assert_eq!(
        v_orig,
        EvalValue::Tuple(vec![EvalValue::Int(117), EvalValue::Bool(true)])
    );

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let main_body = r#"println!("{:?}", demo_generics());"#;
    let emitted =
        emit_rust_binary_source(&src, main_body, &opts).expect("emit generic_collections rust");
    assert!(
        emitted.rust_source.contains("pub struct Pair<A, B>"),
        "expected generic Pair<A, B> in emitted Rust:\n{}",
        emitted.rust_source
    );
    assert!(
        emitted.rust_source.contains("pub enum Maybe<T>"),
        "expected generic Maybe<T> in emitted Rust:\n{}",
        emitted.rust_source
    );
    assert!(
        emitted
            .rust_source
            .contains("pub fn swap_pair<A: Clone + PartialEq, B: Clone + PartialEq>"),
        "expected generic swap_pair signature in emitted Rust:\n{}",
        emitted.rust_source
    );
    assert!(
        emitted
            .rust_source
            .contains("pub fn unwrap_or<T: Clone + PartialEq>"),
        "expected generic unwrap_or signature in emitted Rust:\n{}",
        emitted.rust_source
    );

    let rs_path = dir.join("generic_collections.rs");
    let bin_path = dir.join("generic_collections");
    fs::write(&rs_path, &emitted.rust_source).expect("write rs");
    compile_rust_binary(&rs_path, &bin_path, false);

    let out = run_binary_stdout(&bin_path);
    assert_eq!(out, "(117, true)");

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 4: Strict `Int + Float` Rejection, `secret Float` (`E-CT-VarTimeOp`),
//         `qme-smt` LIA Exclusion (`ADR-019`), Generic Errors, & Fixed-Width Ints
// ============================================================================

#[test]
fn type_safety_float_secret_fixed_width_and_generics() {
    let _guard = BENCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("type_safety");

    // 4a. Implicit `Int + Float` mixing MUST fail with `E-Type-Mismatch`
    let bad_int_plus_float = r#"
        fn bad_mix(x: Int, y: Float) -> Float {
          return x + y;
        }
    "#;
    let rep = check_source(bad_int_plus_float);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for Int + Float, got: {:?}",
        rep.diagnostics
    );

    // 4b. Implicit `Float < Int` and `Int == Float` MUST fail with `E-Type-Mismatch`
    let bad_cmp_eq = r#"
        fn bad_cmp(x: Int, y: Float) -> Bool {
          let a: Bool = y < x;
          let b: Bool = x == y;
          return a && b;
        }
    "#;
    let rep = check_source(bad_cmp_eq);
    let mismatches = rep
        .diagnostics
        .iter()
        .filter(|d| d.code == "E-Type-Mismatch")
        .count();
    assert!(
        mismatches >= 2,
        "expected >= 2 E-Type-Mismatch diagnostics for Float<Int and Int==Float, got: {:?}",
        rep.diagnostics
    );

    // 4c. `Float` inside `secret` operations MUST fail with `E-CT-VarTimeOp` (ADR-019)
    let bad_secret_float_param = r#"
        fn leak_fp(s: secret Float) -> Float {
          return sqrt_f64(s + 1.0);
        }
    "#;
    let rep = check_source(bad_secret_float_param);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-CT-VarTimeOp"),
        "expected E-CT-VarTimeOp for secret Float, got: {:?}",
        rep.diagnostics
    );

    let bad_secret_int_to_float = r#"
        fn leak_conv(k: secret Int) -> Float {
          return int_to_float(k);
        }
    "#;
    let rep = check_source(bad_secret_int_to_float);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-CT-VarTimeOp"),
        "expected E-CT-VarTimeOp for secret int_to_float, got: {:?}",
        rep.diagnostics
    );

    // 4d. `Float` stays strictly outside exact integer `qme-smt` LIA lowering (ADR-019)
    //     and fails closed with `E-SMT-Unproved` (never silently accepted, never spurious `E-SMT-Refuted`)
    let float_smt_isolated = r#"
        fn fp_no_lia(x: Float) -> Float {
          let y: Float = x + 1.5;
          proof { assert x == y; }
          return abs_f64(y - 1.5);
        }
    "#;
    let rep = check_source(float_smt_isolated);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-SMT-Unproved"),
        "Float proof assert must fail closed with E-SMT-Unproved: {:?}",
        rep.diagnostics
    );
    assert!(
        !rep.diagnostics.iter().any(|d| d.code == "E-SMT-Refuted"),
        "Float formulas must bypass exact integer LIA lowering without spurious E-SMT-Refuted: {:?}",
        rep.diagnostics
    );
    assert_eq!(
        rep.smt_discharged, 0,
        "Float assertion must not be lowered to integer LIA"
    );

    // 4e. Generic unification type mismatch MUST fail with `E-Type-Mismatch`
    let bad_generic_call = r#"
        enum Maybe<T> { Nothing, Just(T) }
        fn unwrap_or<T>(m: Maybe<T>, default: T) -> T {
          return match m {
            Maybe::Nothing => default,
            Maybe::Just(v) => v,
          };
        }
        fn bad() -> Int {
          return unwrap_or(Maybe::Just(42), true);
        }
    "#;
    let rep = check_source(bad_generic_call);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for unwrap_or(Maybe::Just(42), true), got: {:?}",
        rep.diagnostics
    );

    // 4f. Fixed-width integer cross-width mixing (`U8 + U32`) MUST fail with `E-Type-Mismatch`
    let bad_width_mix = r#"
        fn bad_widths(a: U8, b: U32) -> U32 {
          return a + b;
        }
    "#;
    let rep = check_source(bad_width_mix);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "E-Type-Mismatch"),
        "expected E-Type-Mismatch for U8 + U32, got: {:?}",
        rep.diagnostics
    );

    // 4g. Valid fixed-width integers (`U8`, `U32`, `U64`, `I64`, `Usize`) + explicit float conversions
    //     MUST check cleanly, evaluate cleanly, and compile to native Rust `u8`/`u32`/`u64`/`i64`/`usize`!
    let valid_fixed_and_float = r#"
        fn fixed_width_kernel(a: U8, b: U32, c: U64, d: I64, n: Usize) -> (U8, U32, U64, I64, Int) {
          let a2: U8 = a + 1;
          let b2: U32 = b * 2;
          let mut acc: U64 = c;
          for i in 0..n {
            acc = acc + 3;
          }
          let d2: I64 = d - 5;
          let flt: Float = int_to_float(d2) + 2.75;
          let truncated: Int = float_to_int(abs_f64(-flt));
          return (a2, b2, acc, d2, truncated);
        }

        fn demo_fixed_widths() -> (U8, U32, U64, I64, Int) {
          return fixed_width_kernel(10, 20, 100, 15, 4);
        }
    "#;
    let rep = check_source(valid_fixed_and_float);
    assert!(
        rep.diagnostics.is_empty(),
        "expected 0 diagnostics for fixed_width_kernel, got: {:?}",
        rep.diagnostics
    );

    let prog = parse_program(valid_fixed_and_float).expect("parse fixed_width_kernel");
    let (orig_fns, _) = build_fn_tables(&prog);
    let eval_res =
        eval_zero_arg_in_program(&orig_fns["demo_fixed_widths"], &orig_fns).expect("eval fixed");
    assert_eq!(eval_res.to_string(), "(11, 40, 112, 10, 12)");

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted = emit_rust_binary_source(
        valid_fixed_and_float,
        r#"println!("{:?}", demo_fixed_widths());"#,
        &opts,
    )
    .expect("emit fixed_width_kernel rust");
    assert!(emitted.rust_source.contains("a: u8"));
    assert!(emitted.rust_source.contains("b: u32"));
    assert!(emitted.rust_source.contains("c: u64"));
    assert!(emitted.rust_source.contains("d: i64"));
    assert!(emitted.rust_source.contains("n: usize"));

    let rs_path = dir.join("fixed_widths.rs");
    let bin_path = dir.join("fixed_widths");
    fs::write(&rs_path, &emitted.rust_source).expect("write rs");
    compile_rust_binary(&rs_path, &bin_path, false);
    assert_eq!(run_binary_stdout(&bin_path), "(11, 40, 112, 10, 12)");

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 5: Paired 3-Trial ABBA `--release` CLBG `f64` Benchmarks vs. Rust
// ============================================================================

const RUST_NBODY_BASELINE: &str = r#"
#![forbid(unsafe_code)]

fn init_solar_system() -> Vec<f64> {
    let pi: f64 = 3.141592653589793;
    let solar_mass: f64 = 4.0 * pi * pi;
    let days_per_year: f64 = 365.24;
    let mut s = vec![0.0_f64; 35];

    s[30] = solar_mass;

    s[1] = 4.84143144246472090e+00;
    s[6] = -1.16032004402742839e+00;
    s[11] = -1.03622044471123109e-01;
    s[16] = 1.66007664274403694e-03 * days_per_year;
    s[21] = 7.69901118419740425e-03 * days_per_year;
    s[26] = -6.90460016972063023e-05 * days_per_year;
    s[31] = 9.54791938424326609e-04 * solar_mass;

    s[2] = 8.34336671824457987e+00;
    s[7] = 4.12479856412430479e+00;
    s[12] = -4.03523417114321381e-01;
    s[17] = -2.76742510726862411e-03 * days_per_year;
    s[22] = 4.99852801234917238e-03 * days_per_year;
    s[27] = 2.30417297573763929e-05 * days_per_year;
    s[32] = 2.85885980666130812e-04 * solar_mass;

    s[3] = 1.28943695621391310e+01;
    s[8] = -1.51111514016986312e+01;
    s[13] = -2.23307578892655734e-01;
    s[18] = 2.96460137564761618e-03 * days_per_year;
    s[23] = 2.37847173959480950e-03 * days_per_year;
    s[28] = -2.96589568540237556e-05 * days_per_year;
    s[33] = 4.36624404335156298e-05 * solar_mass;

    s[4] = 1.53796971148509165e+01;
    s[9] = -2.59193146099879641e+01;
    s[14] = 1.79258772950371181e-01;
    s[19] = 2.68067772490389322e-03 * days_per_year;
    s[24] = 1.62824170038242295e-03 * days_per_year;
    s[29] = -9.51592254519715870e-05 * days_per_year;
    s[34] = 5.15138902046611451e-05 * solar_mass;

    let (mut px, mut py, mut pz) = (0.0_f64, 0.0_f64, 0.0_f64);
    for i in 0..5 {
        let m = s[30 + i];
        px += s[15 + i] * m;
        py += s[20 + i] * m;
        pz += s[25 + i] * m;
    }
    s[15] = -px / solar_mass;
    s[20] = -py / solar_mass;
    s[25] = -pz / solar_mass;
    s
}

fn energy(s: &[f64]) -> f64 {
    let mut e = 0.0_f64;
    for i in 0..5 {
        let vx = s[15 + i];
        let vy = s[20 + i];
        let vz = s[25 + i];
        let mi = s[30 + i];
        e += 0.5 * mi * (vx * vx + vy * vy + vz * vz);
        for j in (i + 1)..5 {
            let dx = s[i] - s[j];
            let dy = s[5 + i] - s[5 + j];
            let dz = s[10 + i] - s[10 + j];
            let dist = (dx * dx + dy * dy + dz * dz).sqrt();
            e -= (mi * s[30 + j]) / dist;
        }
    }
    e
}

fn advance(mut b: Vec<f64>, dt: f64) -> Vec<f64> {
    for i in 0..5 {
        let xi = b[i];
        let yi = b[5 + i];
        let zi = b[10 + i];
        let mut vxi = b[15 + i];
        let mut vyi = b[20 + i];
        let mut vzi = b[25 + i];
        let mi = b[30 + i];
        for j in (i + 1)..5 {
            let dx = xi - b[j];
            let dy = yi - b[5 + j];
            let dz = zi - b[10 + j];
            let dsq = dx * dx + dy * dy + dz * dz;
            let dist = dsq.sqrt();
            let mag = dt / (dsq * dist);

            let mj = b[30 + j];
            let fi = mj * mag;
            vxi -= dx * fi;
            vyi -= dy * fi;
            vzi -= dz * fi;

            let fj = mi * mag;
            b[15 + j] += dx * fj;
            b[20 + j] += dy * fj;
            b[25 + j] += dz * fj;
        }
        b[15 + i] = vxi;
        b[20 + i] = vyi;
        b[25 + i] = vzi;
    }
    for i in 0..5 {
        b[i] += dt * b[15 + i];
        b[5 + i] += dt * b[20 + i];
        b[10 + i] += dt * b[25 + i];
    }
    b
}

pub fn run_nbody(steps: i64) -> f64 {
    let mut state = init_solar_system();
    let dt = 0.01_f64;
    for _ in 0..(steps as usize) {
        state = advance(state, dt);
    }
    energy(&state)
}
"#;

const RUST_SPECTRAL_NORM_BASELINE: &str = r#"
#![forbid(unsafe_code)]

#[inline(always)]
fn eval_a(i: usize, j: usize) -> f64 {
    let ij = i + j;
    1.0_f64 / (((ij * (ij + 1)) / 2 + i + 1) as f64)
}

fn eval_a_times_u(n: usize, u: &[f64], mut dst: Vec<f64>) -> Vec<f64> {
    for i in 0..n {
        let mut sum = 0.0_f64;
        for j in 0..n {
            sum += eval_a(i, j) * u[j];
        }
        dst[i] = sum;
    }
    dst
}

fn eval_at_times_u(n: usize, u: &[f64], mut dst: Vec<f64>) -> Vec<f64> {
    for i in 0..n {
        let mut sum = 0.0_f64;
        for j in 0..n {
            sum += eval_a(j, i) * u[j];
        }
        dst[i] = sum;
    }
    dst
}

pub fn spectral_norm(n: i64) -> f64 {
    let nu = n as usize;
    let mut u = vec![1.0_f64; nu];
    let mut v = vec![0.0_f64; nu];
    let mut tmp = vec![0.0_f64; nu];
    for _ in 0..10 {
        tmp = eval_a_times_u(nu, &u, tmp);
        v = eval_at_times_u(nu, &tmp, v);
        tmp = eval_a_times_u(nu, &v, tmp);
        u = eval_at_times_u(nu, &tmp, u);
    }
    let mut vbv = 0.0_f64;
    let mut vv = 0.0_f64;
    for i in 0..nu {
        let vi = v[i];
        vbv += u[i] * vi;
        vv += vi * vi;
    }
    (vbv / vv).sqrt()
}
"#;

fn run_timed_binary(bin: &Path) -> (String, f64) {
    let out = run_binary_stdout(bin);
    let mut parts = out.split_whitespace();
    let checksum = parts.next().expect("checksum token").to_string();
    let nanos: u128 = parts
        .next()
        .expect("nanos token")
        .parse()
        .expect("parse nanos");
    (checksum, (nanos as f64) / 1_000_000.0)
}

#[test]
fn paired_abba_clbg_f64_benchmarks_vs_rust() {
    let _guard = BENCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = unique_temp_dir("clbg_f64_bench");
    let is_release = !cfg!(debug_assertions);
    let nbody_steps: i64 = if is_release { 500_000 } else { 10_000 };
    let spec_n: i64 = if is_release { 500 } else { 100 };

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };

    // 1. Build CLBG n-body binaries (QME vs hand-written Rust)
    let nbody_src =
        fs::read_to_string(examples_dir().join("clbg_nbody.qme")).expect("read clbg_nbody");
    let nbody_main = format!(
        r#"
let steps = std::hint::black_box({nbody_steps}_i64);
std::hint::black_box(run_nbody(std::hint::black_box(1_000_i64)));
let t0 = std::time::Instant::now();
let e = run_nbody(steps);
let ns = t0.elapsed().as_nanos();
println!("{{:.9}} {{}}", std::hint::black_box(e), ns);
"#
    );
    let nbody_qme = emit_rust_binary_source(&nbody_src, &nbody_main, &opts).expect("emit nbody");
    let nbody_qme_rs = dir.join("nbody_qme.rs");
    let nbody_qme_bin = dir.join("nbody_qme");
    fs::write(&nbody_qme_rs, &nbody_qme.rust_source).expect("write nbody_qme.rs");
    compile_rust_binary(&nbody_qme_rs, &nbody_qme_bin, true);

    let nbody_rust_rs = dir.join("nbody_rust.rs");
    let nbody_rust_bin = dir.join("nbody_rust");
    fs::write(
        &nbody_rust_rs,
        format!("{RUST_NBODY_BASELINE}\nfn main() {{\n{nbody_main}\n}}\n"),
    )
    .expect("write nbody_rust.rs");
    compile_rust_binary(&nbody_rust_rs, &nbody_rust_bin, true);

    // 2. Build CLBG spectral-norm binaries (QME vs hand-written Rust)
    let spec_src = fs::read_to_string(examples_dir().join("clbg_spectral_norm.qme"))
        .expect("read clbg_spectral_norm");
    let spec_main = format!(
        r#"
let n = std::hint::black_box({spec_n}_i64);
std::hint::black_box(spectral_norm(std::hint::black_box(20_i64)));
let t0 = std::time::Instant::now();
let norm = spectral_norm(n);
let ns = t0.elapsed().as_nanos();
println!("{{:.9}} {{}}", std::hint::black_box(norm), ns);
"#
    );
    let spec_qme = emit_rust_binary_source(&spec_src, &spec_main, &opts).expect("emit spec");
    let spec_qme_rs = dir.join("spec_qme.rs");
    let spec_qme_bin = dir.join("spec_qme");
    fs::write(&spec_qme_rs, &spec_qme.rust_source).expect("write spec_qme.rs");
    compile_rust_binary(&spec_qme_rs, &spec_qme_bin, true);

    let spec_rust_rs = dir.join("spec_rust.rs");
    let spec_rust_bin = dir.join("spec_rust");
    fs::write(
        &spec_rust_rs,
        format!("{RUST_SPECTRAL_NORM_BASELINE}\nfn main() {{\n{spec_main}\n}}\n"),
    )
    .expect("write spec_rust.rs");
    compile_rust_binary(&spec_rust_rs, &spec_rust_bin, true);

    // 3. Run 3-trial paired ABBA for both kernels
    println!(
        "\n=== Core-QME M4 CLBG IEEE-754 f64 Benchmarks (3-trial paired ABBA, -O3 -C target-cpu=native) ==="
    );
    println!(
        "{:<24} | {:>10} | {:>10} | {:>9} | {:<14} | {:<14}",
        "Benchmark", "QME (ms)", "Rust (ms)", "Ratio", "QME Checksum", "Rust Checksum"
    );
    println!("{}", "-".repeat(96));

    for (label, qme_bin, rust_bin) in [
        (format!("clbg_nbody({nbody_steps})"), &nbody_qme_bin, &nbody_rust_bin),
        (format!("clbg_spectral_norm({spec_n})"), &spec_qme_bin, &spec_rust_bin),
    ] {
        let mut qme_ms = Vec::new();
        let mut rust_ms = Vec::new();
        let mut qme_chk = String::new();
        let mut rust_chk = String::new();

        for _trial in 0..3 {
            // A-B-B-A pairing eliminates thermal/CPU drift bias
            let (qc1, qt1) = run_timed_binary(qme_bin);
            let (rc1, rt1) = run_timed_binary(rust_bin);
            let (rc2, rt2) = run_timed_binary(rust_bin);
            let (qc2, qt2) = run_timed_binary(qme_bin);
            assert_eq!(qc1, rc1, "checksum mismatch in {label}");
            assert_eq!(qc2, rc2, "checksum mismatch in {label}");
            assert_eq!(qc1, qc2, "non-deterministic checksum in {label}");
            qme_chk = qc1;
            rust_chk = rc1;
            qme_ms.push(qt1);
            qme_ms.push(qt2);
            rust_ms.push(rt1);
            rust_ms.push(rt2);
        }

        let med_qme = median_f64(qme_ms);
        let med_rust = median_f64(rust_ms);
        let ratio = med_qme / med_rust;
        println!(
            "{:<24} | {:>10.3} | {:>10.3} | {:>8.3}x | {:<14} | {:<14}",
            label, med_qme, med_rust, ratio, qme_chk, rust_chk
        );
    }
    println!();

    let _ = fs::remove_dir_all(&dir);
}
