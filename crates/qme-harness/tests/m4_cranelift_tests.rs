//! M4 Wave 3 & Wave 4 Track B: Direct Native x86-64 Machine-Code Backend (`cranelift-object`)
//! Verification, Parity, B1-B5 Regression Suite, `0 B` Grade-0 `.o` Proof,
//! Dev Compile Latency (`none` & `speed` vs `rustc`), Runtime Speed vs `rustc -O3`, & CLI E2E Tests.

#![forbid(unsafe_code)]

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, build_fn_tables, eval_zero_arg_in_program, fold_comptime_program, parse_program,
};
use qme_harness::codegen_cranelift::{
    CraneliftOptions, compile_and_run_cranelift, compile_and_run_cranelift_with_opts,
    compile_to_native_binary, compile_to_object, ensure_runtime_shim_object, select_entry_fn,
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
        (
            "sieve_of_eratosthenes",
            "examples/sieve_of_eratosthenes.qme",
            None,
        ),
        ("clbg_nbody", "examples/clbg_nbody.qme", None),
        (
            "clbg_spectral_norm",
            "examples/clbg_spectral_norm.qme",
            None,
        ),
        ("clbg_fannkuch", "examples/clbg_fannkuch.qme", None),
        ("binary_search", "examples/binary_search.qme", None),
        ("insertion_sort", "examples/insertion_sort.qme", None),
    ];

    println!("\n=== Cranelift Direct Native Execution Parity vs eval.rs (QME_CHECK_LEAKS=1) ===");
    for (name, rel_path, entry) in benchmarks {
        let path = root.join(rel_path);
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let expected = eval_qme_entry(&source, entry);
        let opts = CraneliftOptions {
            entry: entry.map(ToString::to_string),
            ..CraneliftOptions::default()
        };
        let run = compile_and_run_cranelift_with_opts(&source, &opts, &[("QME_CHECK_LEAKS", "1")])
            .unwrap_or_else(|e| panic!("{name}: cranelift compile/run failed: {e}"));
        assert_eq!(
            run.signal, None,
            "{name}: unexpected signal {:?} (stderr: {})",
            run.signal, run.stderr
        );
        assert_eq!(
            run.exit_code, 0,
            "{name}: non-zero exit code {} (stderr: {})",
            run.exit_code, run.stderr
        );
        assert_eval_output_parity(name, &expected, &run.stdout);
        println!(
            "  [PASS] {:<24} entry={:<22} eval={:<44} cranelift={} (o={:.2}ms link={:.2}ms run={:.2}ms, 0 leaks)",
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
    let opts = CraneliftOptions {
        entry: Some("demo_features".to_string()),
        ..CraneliftOptions::default()
    };
    let run = compile_and_run_cranelift_with_opts(src, &opts, &[("QME_CHECK_LEAKS", "1")])
        .expect("cranelift run");
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eq!(run.signal, None);
    assert_eval_output_parity("demo_features", &expected, &run.stdout);
}

#[test]
fn cranelift_b1_tail_if_value_parity() {
    let src = r#"
fn choose(b: Bool) -> Int {
  if b { 42 } else { 99 }
}

fn classify(x: Int) -> Int {
  if x < 0 {
    -1
  } else if x == 0 {
    0
  } else {
    1
  }
}

fn choose_pair(b: Bool) -> (Int, Float) {
  if b {
    (7, 2.5)
  } else {
    (13, 4.25)
  }
}

fn demo_b1() -> (Int, Int, Int, Int, Int, Float) {
  let p: (Int, Float) = choose_pair(false);
  return (choose(true), choose(false), classify(-5), classify(0), p.0, p.1);
}
"#;
    let expected = eval_qme_entry(src, Some("demo_b1"));
    let run = compile_and_run_cranelift(src, Some("demo_b1")).expect("cranelift b1");
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eval_output_parity("b1_tail_if", &expected, &run.stdout);
    assert_eq!(run.stdout.trim(), "(42, 99, -1, 0, 13, 4.25)");
}

#[test]
fn cranelift_b2_unsigned_u64_u32_u8_usize_ops() {
    let src = r#"
fn demo_b2() -> (Bool, Bool, U64, U64, U64, Bool, U32, Bool, U8) {
  let big: U64 = 18446744073709551615;
  let lt_ok: Bool = 0 < big;
  let gt_ok: Bool = big > 100;
  let q: U64 = big / 3;
  let r: U64 = big % 10;
  let s: U64 = big >> 1;

  let hi32: U32 = 4000000000;
  let u32_ok: Bool = 1 < hi32;
  let u32_div: U32 = hi32 / 4;

  let hi8: U8 = 250;
  let u8_ok: Bool = 10 < hi8;
  let u8_div: U8 = hi8 / 5;

  return (lt_ok, gt_ok, q, r, s, u32_ok, u32_div, u8_ok, u8_div);
}
"#;
    let expected = eval_qme_entry(src, Some("demo_b2"));
    let run = compile_and_run_cranelift(src, Some("demo_b2")).expect("cranelift b2");
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eval_output_parity("b2_unsigned", &expected, &run.stdout);
    assert_eq!(
        run.stdout.trim(),
        "(true, true, 6148914691236517205, 5, 9223372036854775807, true, 1000000000, true, 50)"
    );
}

#[test]
fn cranelift_b3_abort_only_defer_semantics() {
    let src = r#"
fn demo_b3() -> Int {
  let mut x: Int = 10;
  defer x => { x = x + 100; } {
    x = x + 1;
  }
  return x;
}
"#;
    let expected = eval_qme_entry(src, Some("demo_b3"));
    let run = compile_and_run_cranelift(src, Some("demo_b3")).expect("cranelift b3");
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eval_output_parity("b3_defer", &expected, &run.stdout);
    assert_eq!(run.stdout.trim(), "11");
}

#[test]
fn cranelift_b4_oob_array_and_div_zero_clean_trap_no_sigsegv() {
    // 1. Positive OOB read (previously SIGSEGV / exit 139).
    let oob_pos = r#"
fn read_at(idx: Int) -> Int {
  let a: unique Array<Int, 4> = Array::fill(4, 1);
  return a[idx];
}

fn demo_oob_pos() -> Int {
  return read_at(10000000);
}
"#;
    let r1 = compile_and_run_cranelift(oob_pos, Some("demo_oob_pos")).expect("compile oob_pos");
    assert_eq!(
        r1.signal, None,
        "OOB read must NOT die with SIGSEGV/signal, got signal {:?}, stderr={}",
        r1.signal, r1.stderr
    );
    assert_eq!(r1.exit_code, 101, "expected clean bounds exit 101");
    assert!(
        r1.stderr.contains("out of bounds"),
        "expected bounds diagnostic on stderr, got: {}",
        r1.stderr
    );

    // 2. Negative OOB write.
    let oob_neg = r#"
fn write_at(idx: Int) -> Int {
  let mut a: unique Array<Int, 4> = Array::fill(4, 1);
  a[idx] = 7;
  return a[0];
}

fn demo_oob_neg() -> Int {
  return write_at(-1);
}
"#;
    let r2 = compile_and_run_cranelift(oob_neg, Some("demo_oob_neg")).expect("compile oob_neg");
    assert_eq!(r2.signal, None, "negative OOB must NOT SIGSEGV");
    assert_eq!(r2.exit_code, 101);
    assert!(r2.stderr.contains("out of bounds"));

    // 3. Integer division by zero (must exit cleanly with 101, NOT SIGFPE).
    let div_zero = r#"
fn div_by(d: Int) -> Int {
  return 42 / d;
}

fn demo_div_zero() -> Int {
  return div_by(0);
}
"#;
    let r3 = compile_and_run_cranelift(div_zero, Some("demo_div_zero")).expect("compile div_zero");
    assert_eq!(r3.signal, None, "div-by-zero must NOT die with SIGFPE");
    assert_eq!(r3.exit_code, 101);
    assert!(
        r3.stderr.contains("division or remainder by zero"),
        "expected div-by-zero stderr, got: {}",
        r3.stderr
    );
}

#[test]
fn cranelift_r5_1_block_nested_loop_array_reassign_no_uaf_and_bounded_peak() {
    // Roast #5 R5-1 exact repro: reassign outer array inside a nested `Expr::Block` in a loop.
    let nested_src = r#"
fn demo_r5_1_nested() -> Int {
  let mut a: unique Array<Int, 5000000> = Array::fill(5000000, 1);
  for i in 0..3 {
    let _: Int = {
      a = Array::fill(5000000, 1000 + i);
      0
    };
  }
  return a[0];
}
"#;
    let opts1 = CraneliftOptions {
        entry: Some("demo_r5_1_nested".to_string()),
        ..CraneliftOptions::default()
    };
    let r1 = compile_and_run_cranelift_with_opts(
        nested_src,
        &opts1,
        &[("QME_CHECK_LEAKS", "1"), ("QME_REPORT_MEM", "1")],
    )
    .expect("compile & run r5_1 nested");
    assert_eq!(
        r1.signal, None,
        "R5-1 must NOT UAF/SIGSEGV (stderr: {})",
        r1.stderr
    );
    assert_eq!(r1.exit_code, 0, "stderr: {}", r1.stderr);
    assert_eq!(r1.stdout.trim(), "1002");

    // Secondary R5-1 check: direct loop reassignment over 500 iterations keeps O(1) peak memory
    // (~240 KB, NOT 40 MB!).
    let direct_src = r#"
fn demo_r5_1_direct() -> Int {
  let mut a: unique Array<Int, 10000> = Array::fill(10000, 1);
  for i in 0..500 {
    a = Array::fill(10000, i);
  }
  return a[0];
}
"#;
    let opts2 = CraneliftOptions {
        entry: Some("demo_r5_1_direct".to_string()),
        ..CraneliftOptions::default()
    };
    let r2 = compile_and_run_cranelift_with_opts(
        direct_src,
        &opts2,
        &[("QME_CHECK_LEAKS", "1"), ("QME_REPORT_MEM", "1")],
    )
    .expect("compile & run r5_1 direct");
    assert_eq!(r2.signal, None, "stderr: {}", r2.stderr);
    assert_eq!(r2.exit_code, 0, "stderr: {}", r2.stderr);
    assert_eq!(r2.stdout.trim(), "499");
    let mem_line = r2
        .stderr
        .lines()
        .find(|l| l.starts_with("QME_MEM "))
        .unwrap_or_else(|| panic!("missing QME_MEM line: {}", r2.stderr));
    let peak_bytes: i64 = mem_line
        .split_whitespace()
        .find_map(|tok| tok.strip_prefix("peak_bytes="))
        .expect("peak_bytes token")
        .parse()
        .expect("parse peak_bytes");
    assert!(
        peak_bytes > 0 && peak_bytes < 512_000,
        "expected O(1) bounded peak (< 512 KB vs 40 MB naive) for 500 loop array reassignments, got {peak_bytes} B"
    );
}

#[test]
fn cranelift_r5_2_alloc_overflow_and_signed_div_min_neg1_clean_trap() {
    // R5-2a: `2^61 * 8 == 0 mod 2^64` multiplication overflow must cleanly exit 101 (no SIGSEGV).
    let alloc_ovf = r#"
fn demo_alloc_ovf() -> Int {
  let n: Int = 2305843009213693952;
  let a: unique Array<Int, n> = Array::fill(n, 0);
  return a[0];
}
"#;
    let r1 =
        compile_and_run_cranelift(alloc_ovf, Some("demo_alloc_ovf")).expect("compile alloc_ovf");
    assert_eq!(
        r1.signal, None,
        "alloc overflow must NOT SIGSEGV/SIGABRT, got {:?}, stderr: {}",
        r1.signal, r1.stderr
    );
    assert_eq!(r1.exit_code, 101, "expected clean exit 101");
    assert!(
        r1.stderr.contains("overflow"),
        "expected allocation overflow message, got: {}",
        r1.stderr
    );

    // R5-2b: `i64::MIN / -1` and `i64::MIN % -1` must cleanly exit 101 (no hardware SIGFPE).
    let div_ovf = r#"
fn demo_div_ovf() -> Int {
  let lo: Int = -9223372036854775807 - 1;
  let d: Int = -1;
  return lo / d;
}
"#;
    let r2 = compile_and_run_cranelift(div_ovf, Some("demo_div_ovf")).expect("compile div_ovf");
    assert_eq!(
        r2.signal, None,
        "INT64_MIN / -1 must NOT die with SIGFPE, got {:?}, stderr: {}",
        r2.signal, r2.stderr
    );
    assert_eq!(r2.exit_code, 101, "expected clean exit 101");
    assert!(
        r2.stderr.contains("overflow"),
        "expected signed div overflow message, got: {}",
        r2.stderr
    );

    let rem_ovf = r#"
fn demo_rem_ovf() -> Int {
  let lo: Int = -9223372036854775807 - 1;
  let d: Int = -1;
  return lo % d;
}
"#;
    let r3 = compile_and_run_cranelift(rem_ovf, Some("demo_rem_ovf")).expect("compile rem_ovf");
    assert_eq!(
        r3.signal, None,
        "INT64_MIN % -1 must NOT die with SIGFPE, got {:?}, stderr: {}",
        r3.signal, r3.stderr
    );
    assert_eq!(r3.exit_code, 101, "expected clean exit 101");
    assert!(r3.stderr.contains("overflow"));
}

#[test]
fn cranelift_b5_zero_leak_sieve_100k_x500() {
    let sieve_src =
        fs::read_to_string(repo_root().join("examples/sieve_of_eratosthenes.qme")).expect("read");
    let full_src = format!(
        r#"{sieve_src}

fn demo_sieve_100k_x500() -> Int {{
  let mut total: Int = 0;
  for _iter in 0..500 {{
    let flags: unique Array<Bool, 100000> = sieve_inplace(100000);
    if flags[99991] {{
      total = total + 1;
    }}
  }}
  return total;
}}
"#
    );

    let opts = CraneliftOptions {
        entry: Some("demo_sieve_100k_x500".to_string()),
        opt_level: "speed".to_string(),
        ..CraneliftOptions::default()
    };
    let run = compile_and_run_cranelift_with_opts(
        &full_src,
        &opts,
        &[("QME_CHECK_LEAKS", "1"), ("QME_REPORT_MEM", "1")],
    )
    .expect("run sieve 100k x500");
    assert_eq!(run.signal, None, "stderr: {}", run.stderr);
    assert_eq!(
        run.exit_code, 0,
        "expected 0 exit (no leak), stderr: {}",
        run.stderr
    );
    assert_eq!(run.stdout.trim(), "500");

    // Parse `QME_MEM live_allocs=0 live_bytes=0 peak_bytes=<N>` from stderr.
    let mem_line = run
        .stderr
        .lines()
        .find(|l| l.starts_with("QME_MEM "))
        .unwrap_or_else(|| panic!("missing QME_MEM line in stderr: {}", run.stderr));
    let mut live_allocs: i64 = -1;
    let mut live_bytes: i64 = -1;
    let mut peak_bytes: i64 = -1;
    for tok in mem_line.split_whitespace().skip(1) {
        if let Some(v) = tok.strip_prefix("live_allocs=") {
            live_allocs = v.parse().unwrap();
        } else if let Some(v) = tok.strip_prefix("live_bytes=") {
            live_bytes = v.parse().unwrap();
        } else if let Some(v) = tok.strip_prefix("peak_bytes=") {
            peak_bytes = v.parse().unwrap();
        }
    }
    assert_eq!(live_allocs, 0, "expected 0 live allocations at exit");
    assert_eq!(live_bytes, 0, "expected 0 leaked bytes at exit");
    assert!(
        peak_bytes > 0 && peak_bytes < 512_000,
        "expected constant ~100 KB peak memory across 500x100KB iterations (got {peak_bytes} bytes)"
    );
    println!(
        "\n=== B5 Zero-Leak Verification: sieve_inplace(100_000) x 500 ===\n  result={} | live_allocs={} | live_bytes={} B | peak_bytes={} B (< 512 KB vs 50 MB naive) | run={:.2} ms",
        run.stdout.trim(),
        live_allocs,
        live_bytes,
        peak_bytes,
        run.run_ms
    );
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
        (
            "sieve_of_eratosthenes.qme",
            "examples/sieve_of_eratosthenes.qme",
        ),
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

fn compile_rustc_binary(
    source: &str,
    entry_name: &str,
    opt_level: &str,
    tag: &str,
) -> (PathBuf, f64) {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp_rs = std::env::temp_dir().join(format!("qme_bench_{tag}_{pid}_{seq}.rs"));
    let tmp_bin = std::env::temp_dir().join(format!("qme_bench_{tag}_{pid}_{seq}"));

    let t0 = Instant::now();
    let codegen_opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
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
    assert!(
        out.status.success(),
        "rustc -O{opt_level} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    (tmp_bin, elapsed_ms)
}

fn median_exec_ms(bin: &Path, runs: usize) -> (f64, String) {
    let mut times = Vec::with_capacity(runs);
    let mut last_stdout = String::new();
    for _ in 0..runs {
        let t0 = Instant::now();
        let out = Command::new(bin).output().expect("exec benchmark bin");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert!(
            out.status.success(),
            "benchmark bin failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        last_stdout = String::from_utf8_lossy(&out.stdout).trim().to_string();
        times.push(ms);
    }
    times.sort_by(f64::total_cmp);
    (times[runs / 2], last_stdout)
}

#[test]
fn cranelift_vs_rustc_dev_compile_latency_and_runtime_benchmark() {
    // Pre-cache tiny fixed runtime shim `.o` once (amortized dev workflow).
    let _ = ensure_runtime_shim_object().expect("pre-cache runtime shim");

    let root = repo_root();
    let cases = [
        (
            "sieve_of_eratosthenes",
            "examples/sieve_of_eratosthenes.qme",
            "demo_sieve_20",
        ),
        ("clbg_nbody", "examples/clbg_nbody.qme", "demo_nbody_1000"),
        (
            "clbg_spectral_norm",
            "examples/clbg_spectral_norm.qme",
            "demo_spectral_norm_20",
        ),
        (
            "clbg_fannkuch",
            "examples/clbg_fannkuch.qme",
            "demo_fannkuch_7",
        ),
    ];

    println!("\n=== Dev Compile+Link Latency: Cranelift (`none` & `speed`) vs `rustc -O0` vs `rustc -O3` ===");
    println!(
        "| {:<22} | {:>10} | {:>11} | {:>10} | {:>10} | {:>9} | {:>9} |",
        "Benchmark",
        "CL none",
        "CL speed",
        "rustc -O0",
        "rustc -O3",
        "none/O0",
        "spd/O3"
    );
    println!(
        "|{:-<24}|{:-<12}|{:-<13}|{:-<12}|{:-<12}|{:-<11}|{:-<11}|",
        "", "", "", "", "", "", ""
    );

    let pid = std::process::id();
    for (name, rel_path, entry) in cases {
        let source = fs::read_to_string(root.join(rel_path)).expect("read qme");

        let measure_cl = |opt_level: &str| -> f64 {
            let mut runs = Vec::new();
            for _ in 0..3 {
                let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
                let tmp_bin = std::env::temp_dir()
                    .join(format!("qme_cl_bench_{name}_{opt_level}_{pid}_{seq}"));
                let opts = CraneliftOptions {
                    entry: Some(entry.to_string()),
                    opt_level: opt_level.to_string(),
                    ..CraneliftOptions::default()
                };
                let art = compile_to_native_binary(&source, &opts, &tmp_bin)
                    .unwrap_or_else(|e| panic!("cranelift compile {name}: {e}"));
                let _ = fs::remove_file(&tmp_bin);
                runs.push(art.total_ms);
            }
            runs.sort_by(f64::total_cmp);
            runs[1]
        };

        let cl_none_ms = measure_cl("none");
        let cl_speed_ms = measure_cl("speed");

        let (b_o0, rustc_o0_ms) = compile_rustc_binary(&source, entry, "0", &format!("{name}_o0"));
        let _ = fs::remove_file(&b_o0);
        let (b_o3, rustc_o3_ms) = compile_rustc_binary(&source, entry, "3", &format!("{name}_o3"));
        let _ = fs::remove_file(&b_o3);

        println!(
            "| {:<22} | {:>8.2}ms | {:>9.2}ms | {:>8.2}ms | {:>8.2}ms | {:>8.2}x | {:>8.2}x |",
            name,
            cl_none_ms,
            cl_speed_ms,
            rustc_o0_ms,
            rustc_o3_ms,
            rustc_o0_ms / cl_none_ms,
            rustc_o3_ms / cl_speed_ms
        );

        // Wall-clock Cranelift vs `rustc` speedup is meaningful only when Cranelift itself
        // is compiled in `--release` (debug `cranelift-codegen` is ~5x slower than release `rustc`).
        #[cfg(not(debug_assertions))]
        {
            assert!(
                cl_none_ms < rustc_o0_ms,
                "{name}: expected Cranelift none ({cl_none_ms:.2}ms) faster than rustc -O0 ({rustc_o0_ms:.2}ms)"
            );
            assert!(
                cl_speed_ms < rustc_o3_ms,
                "{name}: expected Cranelift speed ({cl_speed_ms:.2}ms) faster than rustc -O3 ({rustc_o3_ms:.2}ms)"
            );
        }
    }

    // Heavy runtime benchmark: Cranelift `opt_level="none"` vs `opt_level="speed"` vs `rustc -O3`
    // on `sieve(100k)x500`, `nbody(500k)`, and `fannkuch(10)`.
    let sieve_base = fs::read_to_string(root.join("examples/sieve_of_eratosthenes.qme")).unwrap();
    let nbody_base = fs::read_to_string(root.join("examples/clbg_nbody.qme")).unwrap();
    let fannkuch_base = fs::read_to_string(root.join("examples/clbg_fannkuch.qme")).unwrap();

    let heavy_cases = [
        (
            "sieve(100k)x500",
            format!(
                "{sieve_base}\nfn bench_heavy() -> Int {{\n  let mut t: Int = 0;\n  for _i in 0..500 {{\n    let f: unique Array<Bool, 100000> = sieve_inplace(100000);\n    if f[99991] {{ t = t + 1; }}\n  }}\n  return t;\n}}\n"
            ),
        ),
        (
            "nbody(500k)",
            format!(
                "{nbody_base}\nfn bench_heavy() -> Float {{\n  return run_nbody(500000);\n}}\n"
            ),
        ),
        (
            "fannkuch(10)",
            format!(
                "{fannkuch_base}\nfn bench_heavy() -> (Int, Int) {{\n  return fannkuch_redux(10);\n}}\n"
            ),
        ),
    ];

    println!("\n=== Execution Runtime: Cranelift (`none` vs `speed`) vs `rustc -O3` ===");
    println!(
        "| {:<18} | {:>11} | {:>12} | {:>11} | {:>11} | {:>10} |",
        "Workload",
        "CL none ms",
        "CL speed ms",
        "rustc -O3",
        "spd / O3",
        "Parity"
    );
    println!(
        "|{:-<20}|{:-<13}|{:-<14}|{:-<13}|{:-<13}|{:-<12}|",
        "", "", "", "", "", ""
    );

    for (label, src) in heavy_cases {
        let seq1 = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let bin_none = std::env::temp_dir().join(format!("qme_rt_none_{pid}_{seq1}"));
        let opts_none = CraneliftOptions {
            entry: Some("bench_heavy".to_string()),
            opt_level: "none".to_string(),
            ..CraneliftOptions::default()
        };
        compile_to_native_binary(&src, &opts_none, &bin_none).expect("compile cl none");
        let (none_ms, out_none) = median_exec_ms(&bin_none, 3);
        let _ = fs::remove_file(&bin_none);

        let seq2 = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let bin_speed = std::env::temp_dir().join(format!("qme_rt_speed_{pid}_{seq2}"));
        let opts_speed = CraneliftOptions {
            entry: Some("bench_heavy".to_string()),
            opt_level: "speed".to_string(),
            ..CraneliftOptions::default()
        };
        compile_to_native_binary(&src, &opts_speed, &bin_speed).expect("compile cl speed");
        let (speed_ms, out_speed) = median_exec_ms(&bin_speed, 3);
        let _ = fs::remove_file(&bin_speed);

        let (bin_o3, _) = compile_rustc_binary(&src, "bench_heavy", "3", "heavy_o3");
        let (o3_ms, out_o3) = median_exec_ms(&bin_o3, 3);
        let _ = fs::remove_file(&bin_o3);

        assert_eq!(out_none, out_speed, "{label}: none vs speed output mismatch");
        if label == "nbody(500k)" {
            let f_cl: f64 = out_speed.parse().unwrap();
            let f_rs: f64 = out_o3.parse().unwrap();
            assert_eq!(
                f_cl.to_bits(),
                f_rs.to_bits(),
                "{label}: bit-exact f64 mismatch"
            );
        } else {
            assert_eq!(out_speed, out_o3, "{label}: cranelift vs rustc -O3 mismatch");
        }

        println!(
            "| {:<18} | {:>9.2}ms | {:>10.2}ms | {:>9.2}ms | {:>10.2}x | {:>10} |",
            label,
            none_ms,
            speed_ms,
            o3_ms,
            speed_ms / o3_ms,
            "EXACT"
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

    // 1. `qme-harness compile <file> --backend cranelift --opt-level speed -o <bin>`
    let comp = Command::new(bin)
        .arg("compile")
        .arg(&fannkuch)
        .arg("--backend")
        .arg("cranelift")
        .arg("--opt-level")
        .arg("speed")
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

    // 3. `qme-harness run examples/clbg_nbody.qme --backend cranelift --opt-level none --entry demo_nbody_1000`
    let nbody_out = Command::new(bin)
        .arg("run")
        .arg(&nbody)
        .arg("--backend")
        .arg("cranelift")
        .arg("--opt-level")
        .arg("none")
        .arg("--entry")
        .arg("demo_nbody_1000")
        .output()
        .expect("run clbg_nbody cranelift");
    assert!(nbody_out.status.success());
    let expected_nbody =
        eval_qme_entry(&fs::read_to_string(&nbody).unwrap(), Some("demo_nbody_1000"));
    assert_eval_output_parity(
        "cli_nbody_cranelift",
        &expected_nbody,
        &String::from_utf8_lossy(&nbody_out.stdout),
    );
}

/// ADR-030: `+`/`-`/`*`/unary `-` overflow must exit 101 instead of wrapping, so a
/// `qme-smt`-discharged `assert y > x` is never observed false in Cranelift-compiled code.
#[test]
fn cranelift_adr030_integer_overflow_traps_instead_of_wrapping() {
    let cases = [
        ("demo_add", "bump(9223372036854775807)"),
        ("demo_sub", "let x: Int = -9223372036854775807;\n  x - 2"),
        ("demo_mul", "let x: Int = 3037000500;\n  x * x"),
        ("demo_neg", "let x: Int = -9223372036854775807 - 1;\n  -x"),
        ("demo_u8", "let x: U8 = 255;\n  let y: U8 = x + 1;\n  if y == 0 { 1 } else { 0 }"),
    ];
    for (name, body) in cases {
        let src = format!(
            "fn bump(x: Int) -> Int {{\n  let y: Int = x + 1;\n  proof {{ assert y > x; }}\n  if y > x {{ 1 }} else {{ 0 }}\n}}\nfn {name}() -> Int {{\n  {body}\n}}\n"
        );
        let trap = compile_and_run_cranelift(&src, Some(name)).expect("compile trap");
        assert_eq!(trap.signal, None, "{name}: stderr={}", trap.stderr);
        assert_eq!(trap.exit_code, 101, "{name}: stdout={} stderr={}", trap.stdout, trap.stderr);
        assert!(trap.stderr.contains("qme runtime error: integer overflow"), "{name}: {}", trap.stderr);
        assert!(trap.stdout.trim().is_empty(), "{name}: no value may be observed: {}", trap.stdout);

        let opts = CraneliftOptions {
            entry: Some(name.to_string()),
            overflow_trap: false,
            ..CraneliftOptions::default()
        };
        let wrap = compile_and_run_cranelift_with_opts(&src, &opts, &[]).expect("compile wrap");
        assert_eq!(wrap.exit_code, 0, "{name}: explicit wrap opt-out still runs: {}", wrap.stderr);
    }

    let ok = "fn demo_ok() -> Int {\n  let x: Int = 9223372036854775806;\n  let m: Int = 3037000499;\n  (x + 1) - (m * m)\n}\n";
    let run = compile_and_run_cranelift(ok, Some("demo_ok")).expect("compile ok");
    assert_eq!(run.exit_code, 0, "{}", run.stderr);
    assert_eq!(run.stdout.trim(), (i64::MAX - 3_037_000_499_i64 * 3_037_000_499).to_string());
}

/// ADR-030: Cranelift shifts follow mathematical semantics (`<<` traps on lost bits or an
/// amount past the width, `>>` sign-fills) instead of masking the shift amount.
#[test]
fn cranelift_adr030_shifts_trap_or_sign_fill_instead_of_masking() {
    let fns = "fn shl(x: Int, k: Int) -> Int { x << k }\nfn shr(x: Int, k: Int) -> Int { x >> k }\n";
    for (name, body) in [
        ("demo_shl64", "shl(1, 64)"),
        ("demo_shl63", "shl(1, 63)"),
        ("demo_shl_lost", "shl(3, 62)"),
        ("demo_shl_neg", "shl(1, 0 - 1)"),
        ("demo_shr_neg", "shr(1, 0 - 1)"),
    ] {
        let src = format!("{fns}fn {name}() -> Int {{\n  {body}\n}}\n");
        let run = compile_and_run_cranelift(&src, Some(name)).expect("compile");
        assert_eq!(run.signal, None, "{name}: {}", run.stderr);
        assert_eq!(run.exit_code, 101, "{name}: stdout={} stderr={}", run.stdout, run.stderr);
        assert!(run.stdout.trim().is_empty(), "{name}: no value may be observed");
    }
    for (name, body, expected) in [
        ("demo_shl_ok", "shl(1, 62)", (1_i64 << 62).to_string()),
        ("demo_shl_negval", "shl(0 - 1, 3)", "-8".to_string()),
        ("demo_shr_floor", "shr(0 - 8, 1)", "-4".to_string()),
        ("demo_shr_past", "shr(5, 64)", "0".to_string()),
        ("demo_shr_past_neg", "shr(0 - 5, 64)", "-1".to_string()),
        ("demo_shr_huge", "shr(5, 1000)", "0".to_string()),
    ] {
        let src = format!("{fns}fn {name}() -> Int {{\n  {body}\n}}\n");
        let run = compile_and_run_cranelift(&src, Some(name)).expect("compile");
        assert_eq!(run.exit_code, 0, "{name}: {}", run.stderr);
        assert_eq!(run.stdout.trim(), expected, "{name}");
    }
}

#[test]
fn cranelift_carry_split_signed_parity_i64_and_i128() {
    let src = r#"
fn split4(x: Int) -> (Int, Int) {
  return carry_split_signed(x, 4);
}

fn demo_carry_split_signed() -> (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int) {
  let (l0, h0): (Int, Int) = split4(0);
  let (l1, h1): (Int, Int) = split4(8);
  let (l2, h2): (Int, Int) = split4(9);
  let (l3, h3): (Int, Int) = split4(-1);
  let (l4, h4): (Int, Int) = split4(-8);
  let (l5, h5): (Int, Int) = split4(-9);
  return (l0, h0, l1, h1, l2, h2, l3, h3, l4, h4, l5, h5);
}

fn demo_carry_split_signed_wide() -> (Int, Int, Int, Int) {
  let (la, ha): (Int, Int) = carry_split_signed(-17, 4);
  let (lb, hb): (Int, Int) = carry_split_signed(-100000000, 25);
  return (la, ha, lb, hb);
}
"#;
    for width in [IntWidth::I64, IntWidth::I128] {
        for entry in ["demo_carry_split_signed", "demo_carry_split_signed_wide"] {
            let expected = eval_qme_entry(src, Some(entry));
            let opts = CraneliftOptions {
                entry: Some(entry.to_string()),
                int_width: width,
                ..CraneliftOptions::default()
            };
            let run = compile_and_run_cranelift_with_opts(src, &opts, &[])
                .unwrap_or_else(|e| panic!("{entry} ({width:?}) failed: {e}"));
            assert_eq!(run.signal, None, "{entry} ({width:?}): stderr={}", run.stderr);
            assert_eq!(run.exit_code, 0, "{entry} ({width:?}): stderr={}", run.stderr);
            assert_eval_output_parity(&format!("{entry}_{width:?}"), &expected, &run.stdout);
        }
    }
}

#[test]
fn cranelift_i128_wide_arithmetic_and_arrays() {
    let src = r#"
fn wide_mul_and_split(a: Int, b: Int) -> (Int, Int) {
  let prod: Int = a * b;
  return carry_split_signed(prod, 26);
}

fn demo_i128_wide() -> (Int, Int, Int, Int, Int, Int, Bool) {
  let half: Int = 1 << 62;
  let big: Int = half * half;
  let neg_big: Int = -big;
  let (lo, hi): (Int, Int) = wide_mul_and_split(half, 1000000000);
  let q: Int = big / 1000000000;
  let r: Int = big % 97;
  let mut arr: unique Array<Int, 3> = Array::fill(3, big);
  arr[1] = neg_big;
  let ok: Bool = big > neg_big && arr[0] == big && arr[1] == neg_big;
  return (big, neg_big, lo, hi, q, r, ok);
}
"#;
    let expected = eval_qme_entry(src, Some("demo_i128_wide"));
    let opts = CraneliftOptions {
        entry: Some("demo_i128_wide".to_string()),
        int_width: IntWidth::I128,
        ..CraneliftOptions::default()
    };
    let run = compile_and_run_cranelift_with_opts(src, &opts, &[("QME_CHECK_LEAKS", "1")])
        .expect("compile/run i128 wide");
    assert_eq!(run.signal, None, "stderr: {}", run.stderr);
    assert_eq!(run.exit_code, 0, "stderr: {}", run.stderr);
    assert_eval_output_parity("demo_i128_wide", &expected, &run.stdout);
}

#[test]
fn cranelift_carry_split_signed_invalid_width_traps() {
    let cases = [
        ("width_zero_i64", IntWidth::I64, 0),
        ("width_62_i64", IntWidth::I64, 62),
        ("width_64_i64", IntWidth::I64, 64),
        ("width_zero_i128", IntWidth::I128, 0),
        ("width_126_i128", IntWidth::I128, 126),
    ];
    for (name, int_width, w) in cases {
        let src = format!(
            r#"
fn bad_split() -> (Int, Int) {{
  return carry_split_signed(42, {w});
}}
"#
        );
        let opts = CraneliftOptions {
            entry: Some("bad_split".to_string()),
            int_width,
            ..CraneliftOptions::default()
        };
        let run = compile_and_run_cranelift_with_opts(&src, &opts, &[])
            .unwrap_or_else(|e| panic!("{name} failed to compile/run: {e}"));
        assert_eq!(run.signal, None, "{name}: stderr={}", run.stderr);
        assert_eq!(
            run.exit_code, 101,
            "{name}: expected exit 101, got {} (stdout={}, stderr={})",
            run.exit_code, run.stdout, run.stderr
        );
    }
}

#[test]
fn cranelift_array_fill_i128_len_overflow_traps() {
    let src = r#"
fn bad_fill() -> Int {
  let len: Int = 1 << 64;
  let arr: unique Array<Int, len> = Array::fill(len, 0);
  return arr[0];
}
"#;
    let opts = CraneliftOptions {
        entry: Some("bad_fill".to_string()),
        int_width: IntWidth::I128,
        ..CraneliftOptions::default()
    };
    let run = compile_and_run_cranelift_with_opts(src, &opts, &[])
        .expect("compile/run array_fill i128 len overflow");
    assert_eq!(run.signal, None, "stderr={}", run.stderr);
    assert_eq!(
        run.exit_code, 101,
        "expected exit 101, got {} (stdout={}, stderr={})",
        run.exit_code, run.stdout, run.stderr
    );
}
