//! M4 Wave 3 Track B: Direct Native x86-64 Machine-Code Backend (`cranelift-object`)
//! Verification, Parity, `0 B` Grade-0 `.o` Proof, Dev Latency Benchmark, & CLI E2E Tests.

#![forbid(unsafe_code)]

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, build_fn_tables, eval_zero_arg_in_program, fold_comptime_program, parse_program,
};
use qme_harness::codegen_cranelift::{
    CraneliftOptions, compile_and_run_cranelift, compile_to_native_binary, compile_to_object,
    ensure_runtime_shim_object, select_entry_fn,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn eval_qme_entry(source: &str, entry: Option<&str>) -> EvalValue {
    let parsed = parse_program(source).expect("parse program");
    let folded = fold_comptime_program(&parsed);
    assert!(
        folded.is_ok(),
        "comptime fold diagnostics: {:?}",
        folded.diagnostics
    );
    let entry_fn = select_entry_fn(&folded.program, entry).expect("select entry");
    let (_orig, erased) = build_fn_tables(&folded.program);
    let f = &erased[&entry_fn.name];
    eval_zero_arg_in_program(f, &erased).expect("eval zero-arg entry")
}

fn assert_eval_output_parity(label: &str, expected: &EvalValue, actual_stdout: &str) {
    let trimmed = actual_stdout.trim();
    match expected {
        EvalValue::Int(n) => {
            assert_eq!(
                trimmed,
                n.to_string(),
                "{label}: Int parity mismatch (eval={n}, cranelift={trimmed})"
            );
        }
        EvalValue::Bool(b) => {
            assert_eq!(
                trimmed,
                b.to_string(),
                "{label}: Bool parity mismatch (eval={b}, cranelift={trimmed})"
            );
        }
        EvalValue::Float(ef) => {
            let af: f64 = trimmed.parse().unwrap_or_else(|e| {
                panic!("{label}: failed parsing Cranelift float `{trimmed}`: {e}")
            });
            assert_eq!(
                af.to_bits(),
                ef.to_bits(),
                "{label}: bit-exact IEEE-754 f64 parity mismatch (eval={ef:?} [0x{:016x}], cranelift={af:?} [0x{:016x}])",
                ef.to_bits(),
                af.to_bits()
            );
        }
        EvalValue::Tuple(elems) => {
            assert!(
                trimmed.starts_with('(') && trimmed.ends_with(')'),
                "{label}: expected tuple output `(...)`, got `{trimmed}`"
            );
            let inner = &trimmed[1..trimmed.len() - 1];
            let parts: Vec<&str> = inner.split(", ").collect();
            assert_eq!(
                parts.len(),
                elems.len(),
                "{label}: tuple arity mismatch (eval={}, cranelift={})",
                elems.len(),
                parts.len()
            );
            for (idx, (ev, part)) in elems.iter().zip(parts.iter()).enumerate() {
                assert_eval_output_parity(&format!("{label}.tuple[{idx}]"), ev, part);
            }
        }
        other => {
            assert_eq!(trimmed, other.to_string(), "{label}: output mismatch");
        }
    }
}

#[test]
fn cranelift_parity_on_real_compute_benchmarks() {
    let root = repo_root();
    let benchmarks = [
        ("sieve_of_eratosthenes", "examples/sieve_of_eratosthenes.qme", None),
        ("clbg_nbody", "examples/clbg_nbody.qme", None),
        ("clbg_spectral_norm", "examples/clbg_spectral_norm.qme", None),
        ("clbg_fannkuch", "examples/clbg_fannkuch.qme", None),
        ("binary_search", "examples/binary_search.qme", None),
        ("insertion_sort", "examples/insertion_sort.qme", None),
    ];

    println!("\n=== Cranelift Direct Native Execution Parity vs eval.rs ===");
    for (name, rel_path, entry) in benchmarks {
        let path = root.join(rel_path);
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let expected = eval_qme_entry(&source, entry);
        let run = compile_and_run_cranelift(&source, entry)
            .unwrap_or_else(|e| panic!("{name}: cranelift compile/run failed: {e}"));
        assert_eq!(
            run.exit_code, 0,
            "{name}: non-zero exit code {} (stderr: {})",
            run.exit_code, run.stderr
        );
        assert_eval_output_parity(name, &expected, &run.stdout);
        println!(
            "  [PASS] {:<24} entry={:<22} eval={:<44} cranelift={} (o={:.2}ms link={:.2}ms run={:.2}ms)",
            name,
            run.entry_fn,
            expected.to_string(),
            run.stdout.trim(),
            run.compile_o_ms,
            run.link_ms,
            run.run_ms
        );
    }
}

#[test]
fn cranelift_scalars_recursion_math_bitwise_and_arrays() {
    let src = r#"
fn fib(n: Int) -> Int {
  if n <= 1 {
    return n;
  }
  return fib(n - 1) + fib(n - 2);
}

fn demo_features() -> (Int, U8, U32, U64, Float) {
  let a: U8 = 200;
  let b: U8 = 50;
  let u8_sum: U8 = a + b;
  let c: U32 = 1000;
  let d: U32 = 300;
  let u32_diff: U32 = c - d;
  let e: U64 = 1024;
  let u64_shift: U64 = (e >> 2) | 7;

  let mut arr: unique Array<Int, 4> = Array::fill(4, 10);
  arr[0] = 3;
  arr[1] = 5;
  arr[2] = 7;
  arr[3] = 11;
  let cloned: unique Array<Int, 4> = Array::clone(arr);
  arr[0] = 99;
  let mut sum: Int = 0;
  for i in 0..cloned.len() {
    sum = sum + cloned[i];
  }

  let mut bc_acc: Int = 0;
  for k in 0..10 {
    if k == 2 {
      continue;
    }
    if k == 6 {
      break;
    }
    bc_acc = bc_acc + k;
  }

  let f: Float = sqrt_f64(abs_f64(-81.0)) + int_to_float(float_to_int(3.9));
  let bits: Int = (255 & 15) ^ (1 << 4);
  let res0: Int = fib(7) + sum + bits + bc_acc + arr[0];
  return (res0, u8_sum, u32_diff, u64_shift, f);
}
"#;
    let expected = eval_qme_entry(src, Some("demo_features"));
    let run = compile_and_run_cranelift(src, Some("demo_features")).expect("cranelift run");
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eval_output_parity("demo_features", &expected, &run.stdout);
}

#[test]
fn cranelift_fail_closed_rejects_ill_typed_or_mode_violating_program() {
    let bad_src = r#"
fn bad() -> Int {
  let x: Int = true;
  return x;
}
"#;
    let err = compile_to_object(bad_src, &CraneliftOptions::default())
        .expect_err("ill-typed program must fail closed before Cranelift IR lowering");
    assert!(
        err.contains("static check failed"),
        "expected static check failure, got: {err}"
    );
}

#[test]
fn cranelift_zero_byte_grade0_object_file_overhead() {
    let root = repo_root();
    let targets = [
        ("sieve_of_eratosthenes.qme", "examples/sieve_of_eratosthenes.qme"),
        ("clbg_fannkuch.qme", "examples/clbg_fannkuch.qme"),
        ("clbg_nbody.qme", "examples/clbg_nbody.qme"),
        ("clbg_spectral_norm.qme", "examples/clbg_spectral_norm.qme"),
    ];

    println!("\n=== 0 B Grade-0 ELF `.o` Object Overhead Verification ===");
    for (label, rel_path) in targets {
        let with_obs = fs::read_to_string(root.join(rel_path)).expect("read qme");
        let without_obs: String = with_obs
            .lines()
            .filter(|line| !line.trim_start().starts_with("obs {"))
            .collect::<Vec<_>>()
            .join("\n");
        assert_ne!(
            with_obs.len(),
            without_obs.len(),
            "{label}: expected obs block to be stripped for comparison"
        );

        let opts = CraneliftOptions {
            emit_main: true,
            ..CraneliftOptions::default()
        };
        let obj_with = compile_to_object(&with_obs, &opts).expect("compile with obs");
        let obj_without = compile_to_object(&without_obs, &opts).expect("compile without obs");

        assert!(
            obj_with.erased_obs_stmts > 0,
            "{label}: expected erased_obs_stmts > 0 with obs blocks"
        );
        assert_eq!(
            obj_without.erased_obs_stmts, 0,
            "{label}: expected erased_obs_stmts == 0 without obs blocks"
        );
        assert_eq!(
            obj_with.object_bytes.len(),
            obj_without.object_bytes.len(),
            "{label}: `.o` byte length must be identical WITH vs WITHOUT Grade-0 obs blocks"
        );
        assert_eq!(
            obj_with.sha256_hex, obj_without.sha256_hex,
            "{label}: `.o` SHA-256 must be byte-for-byte identical WITH vs WITHOUT Grade-0 obs blocks"
        );

        println!(
            "  [0 B] {:<26} erased_obs={} | obj_bytes={} | delta=0 B | sha256={}",
            label,
            obj_with.erased_obs_stmts,
            obj_with.object_bytes.len(),
            obj_with.sha256_hex
        );
    }
}

fn compile_rustc_ms(source: &str, entry_name: &str, opt_level: &str, tag: &str) -> f64 {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp_rs = std::env::temp_dir().join(format!("qme_bench_{tag}_{pid}_{seq}.rs"));
    let tmp_bin = std::env::temp_dir().join(format!("qme_bench_{tag}_{pid}_{seq}"));

    let t0 = Instant::now();
    let codegen_opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
    };
    let main_body = format!("println!(\"{{:?}}\", {entry_name}());");
    let emitted =
        emit_rust_binary_source(source, &main_body, &codegen_opts).expect("emit rust source");
    fs::write(&tmp_rs, &emitted.rust_source).expect("write temp rs");

    let out = Command::new("rustc")
        .arg("-C")
        .arg(format!("opt-level={opt_level}"))
        .arg("--edition=2024")
        .arg("-o")
        .arg(&tmp_bin)
        .arg(&tmp_rs)
        .output()
        .expect("spawn rustc");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let _ = fs::remove_file(&tmp_rs);
    let _ = fs::remove_file(&tmp_bin);
    assert!(
        out.status.success(),
        "rustc -O{opt_level} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    elapsed_ms
}

#[test]
fn cranelift_vs_rustc_dev_compile_latency_benchmark() {
    // Ensure the tiny fixed runtime shim `.o` is pre-cached once (amortized dev workflow).
    let _ = ensure_runtime_shim_object().expect("pre-cache runtime shim");

    let root = repo_root();
    let cases = [
        ("sieve_of_eratosthenes", "examples/sieve_of_eratosthenes.qme", "demo_sieve_20"),
        ("clbg_nbody", "examples/clbg_nbody.qme", "demo_nbody_1000"),
        ("clbg_spectral_norm", "examples/clbg_spectral_norm.qme", "demo_spectral_norm_20"),
        ("clbg_fannkuch", "examples/clbg_fannkuch.qme", "demo_fannkuch_7"),
    ];

    println!("\n=== Dev Compile+Link Latency: Cranelift (`cranelift-object` + `cc`) vs `rustc -O0` vs `rustc -O3` ===");
    println!(
        "| {:<22} | {:>10} | {:>9} | {:>11} | {:>10} | {:>10} | {:>9} | {:>9} |",
        "Benchmark",
        "CL .o (ms)",
        "Link (ms)",
        "CL Tot (ms)",
        "rustc -O0",
        "rustc -O3",
        "vs -O0",
        "vs -O3"
    );
    println!(
        "|{:-<24}|{:-<12}|{:-<11}|{:-<13}|{:-<12}|{:-<12}|{:-<11}|{:-<11}|",
        "", "", "", "", "", "", "", ""
    );

    let pid = std::process::id();
    for (name, rel_path, entry) in cases {
        let source = fs::read_to_string(root.join(rel_path)).expect("read qme");

        // Measure 3 Cranelift compile+link runs and take median.
        let mut cl_runs = Vec::new();
        for _ in 0..3 {
            let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
            let tmp_bin = std::env::temp_dir().join(format!("qme_cl_bench_{name}_{pid}_{seq}"));
            let opts = CraneliftOptions {
                entry: Some(entry.to_string()),
                ..CraneliftOptions::default()
            };
            let art = compile_to_native_binary(&source, &opts, &tmp_bin)
                .unwrap_or_else(|e| panic!("cranelift compile {name}: {e}"));
            let _ = fs::remove_file(&tmp_bin);
            cl_runs.push((art.compile_o_ms, art.link_ms, art.total_ms));
        }
        cl_runs.sort_by(|a, b| a.2.total_cmp(&b.2));
        let (cl_o_ms, cl_link_ms, cl_tot_ms) = cl_runs[1];

        let rustc_o0_ms = compile_rustc_ms(&source, entry, "0", &format!("{name}_o0"));
        let rustc_o3_ms = compile_rustc_ms(&source, entry, "3", &format!("{name}_o3"));

        let speedup_o0 = rustc_o0_ms / cl_tot_ms;
        let speedup_o3 = rustc_o3_ms / cl_tot_ms;

        println!(
            "| {:<22} | {:>10.2} | {:>9.2} | {:>11.2} | {:>8.2}ms | {:>8.2}ms | {:>8.2}x | {:>8.2}x |",
            name, cl_o_ms, cl_link_ms, cl_tot_ms, rustc_o0_ms, rustc_o3_ms, speedup_o0, speedup_o3
        );

        assert!(
            cl_tot_ms < rustc_o0_ms,
            "{name}: expected Cranelift ({cl_tot_ms:.2}ms) faster than rustc -O0 ({rustc_o0_ms:.2}ms)"
        );
        assert!(
            cl_tot_ms < rustc_o3_ms,
            "{name}: expected Cranelift ({cl_tot_ms:.2}ms) faster than rustc -O3 ({rustc_o3_ms:.2}ms)"
        );
    }
}

#[test]
fn cli_compile_and_run_subcommands_end_to_end() {
    let bin = env!("CARGO_BIN_EXE_qme-harness");
    let root = repo_root();
    let fannkuch = root.join("examples/clbg_fannkuch.qme");
    let sieve = root.join("examples/sieve_of_eratosthenes.qme");
    let nbody = root.join("examples/clbg_nbody.qme");

    let pid = std::process::id();
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin = std::env::temp_dir().join(format!("qme_cli_fannkuch_{pid}_{seq}"));

    // 1. `qme-harness compile <file> --backend cranelift -o <bin>`
    let comp = Command::new(bin)
        .arg("compile")
        .arg(&fannkuch)
        .arg("--backend")
        .arg("cranelift")
        .arg("-o")
        .arg(&out_bin)
        .output()
        .expect("run compile --backend cranelift");
    assert!(
        comp.status.success(),
        "compile --backend cranelift failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );
    assert!(out_bin.is_file(), "compiled Cranelift binary should exist");

    let exec = Command::new(&out_bin).output().expect("exec compiled bin");
    let _ = fs::remove_file(&out_bin);
    assert!(exec.status.success());
    assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "(228, 16)");

    // 2. `qme-harness run <file> --backend eval|cranelift|rust`
    for backend in ["eval", "cranelift", "rust"] {
        let out = Command::new(bin)
            .arg("run")
            .arg(&sieve)
            .arg("--backend")
            .arg(backend)
            .output()
            .unwrap_or_else(|e| panic!("run --backend {backend} spawn failed: {e}"));
        assert!(
            out.status.success(),
            "run --backend {backend} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        let last_line = stdout.lines().last().unwrap_or("").trim();
        assert_eq!(
            last_line, "8",
            "run --backend {backend} expected final output `8`, got:\n{stdout}"
        );
    }

    // 3. `qme-harness run examples/clbg_nbody.qme --backend cranelift --entry demo_nbody_1000`
    let nbody_out = Command::new(bin)
        .arg("run")
        .arg(&nbody)
        .arg("--backend")
        .arg("cranelift")
        .arg("--entry")
        .arg("demo_nbody_1000")
        .output()
        .expect("run clbg_nbody cranelift");
    assert!(nbody_out.status.success());
    let expected_nbody = eval_qme_entry(&fs::read_to_string(&nbody).unwrap(), Some("demo_nbody_1000"));
    assert_eval_output_parity(
        "cli_nbody_cranelift",
        &expected_nbody,
        &String::from_utf8_lossy(&nbody_out.stdout),
    );
}
