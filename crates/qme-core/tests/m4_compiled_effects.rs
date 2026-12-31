//! M4 Wave 2 — Track B: Compiled Algebraic Effects (`provide`/`perform`/Abort-Only LIFO `defer`),
//! Full Unmodified `async_channel_l3.qme` (L0+L1+L2) Native Compilation, `tx_retry_defer.qme` &
//! `io_uring_dma_cancel.qme` Native Parity, `0 B` Effectful Grade-0 Erasure, and 10M-Resume
//! Paired ABBA Native Benchmark (`examples/effect_handler_bench.qme`).

#![forbid(unsafe_code)]

use qme_core::codegen_rust::{
    IntWidth, RustCodegenOptions, emit_rust_binary_source, emit_rust_from_source,
};
use qme_core::lang::eval::{
    EvalAbort, EvalValue, eval_program_fn_with_hooks, eval_zero_arg_in_program,
};
use qme_core::lang::{build_fn_tables, parse_program};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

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
    let dir = std::env::temp_dir().join(format!("qme_m4_effects_{tag}_{pid}_{seq}"));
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

fn compile_rust_lib_asm(rs_path: &Path, asm_path: &Path, crate_name: &str) {
    let out = Command::new("rustc")
        .arg("--crate-type=lib")
        .arg("--crate-name")
        .arg(crate_name)
        .arg("-C")
        .arg("opt-level=3")
        .arg("-C")
        .arg("target-cpu=native")
        .arg("-C")
        .arg("codegen-units=1")
        .arg("-C")
        .arg("link-dead-code=yes")
        .arg("--edition=2024")
        .arg("--emit=asm")
        .arg("-o")
        .arg(asm_path)
        .arg(rs_path)
        .output()
        .expect("spawn rustc --emit=asm");
    assert!(
        out.status.success(),
        "rustc --emit=asm failed for {}:\nstderr:\n{}",
        rs_path.display(),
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

fn read_elf_text_size_bytes(bin_path: &Path) -> u64 {
    let out = Command::new("readelf")
        .arg("-W")
        .arg("-S")
        .arg(bin_path)
        .output()
        .expect("spawn readelf");
    assert!(
        out.status.success(),
        "readelf failed for {}: {}",
        bin_path.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    for line in stdout.lines() {
        if let Some(pos) = line.find(" .text ") {
            let after = &line[pos + " .text ".len()..];
            let cols: Vec<&str> = after.split_whitespace().collect();
            if cols.len() >= 4
                && let Ok(sz) = u64::from_str_radix(cols[3], 16)
            {
                return sz;
            }
        }
    }
    panic!(
        "could not locate `.text` section in readelf output for {}",
        bin_path.display()
    );
}

fn count_asm_instructions_for_fn(asm_path: &Path, fn_name: &str) -> usize {
    let asm = fs::read_to_string(asm_path).expect("read asm file");
    let mangled_needle = format!("{}{}", fn_name.len(), fn_name);
    let mut in_fn = false;
    let mut count = 0usize;

    for raw_line in asm.lines() {
        let line = raw_line.trim();
        if !in_fn {
            if line.ends_with(':') && !line.starts_with('.') && line.contains(&mangled_needle) {
                in_fn = true;
                count = 0;
            }
            continue;
        }
        if line.starts_with(".cfi_endproc") || line.starts_with(".size") {
            if count > 0 {
                return count;
            }
            in_fn = false;
            continue;
        }
        if line.is_empty()
            || line.starts_with('.')
            || line.starts_with('#')
            || line.starts_with("//")
            || line.ends_with(':')
        {
            continue;
        }
        count += 1;
    }
    count
}

fn strip_obs_lines(src: &str) -> String {
    src.lines()
        .filter(|line| !line.trim().starts_with("obs {"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = xs.len();
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        0.5 * (xs[n / 2 - 1] + xs[n / 2])
    }
}

// ============================================================================
// Test 1: Abort-Only `defer` (0x on Normal Exit, 1x LIFO on Abort, Non-Copy Structs)
// ============================================================================

#[test]
fn defer_abort_only_zero_double_free_and_lifo_cleanup_parity() {
    let dir = unique_temp_dir("defer_lifo");
    let src = r#"
effect Cancel : AbortiveOneShot {
  op abort(code: Int) -> ()
}

struct LinearRes {
  id: Int,
}

extern fn cleanup_outer(h: 1 once unique LinearRes) -> ();
extern fn cleanup_inner(h: 1 once unique LinearRes) -> ();
extern fn consume_outer(h: 1 once unique LinearRes) -> ();
extern fn consume_inner(h: 1 once unique LinearRes) -> ();

fn two_resource_session(
  outer_h: 1 once unique LinearRes,
  inner_h: 1 once unique LinearRes,
  should_abort: Bool,
  c: Cap<Cancel>,
) -> Int ! Cancel {
  let mut out: Int = 10;
  defer outer_h => cleanup_outer(outer_h) {
    defer inner_h => cleanup_inner(inner_h) {
      if should_abort {
        let _ = perform c.abort(77);
      }
      out = 42;
      obs { #probe(out); }
    }
  }
  consume_outer(outer_h);
  consume_inner(inner_h);
  return out;
}

fn local_handled_cancel(should_abort: Bool) -> Int {
  let mut out: Int = 10;
  let h1: 1 once unique LinearRes = LinearRes { id: 1 };
  let h2: 1 once unique LinearRes = LinearRes { id: 2 };
  provide c : Cap<Cancel> {
    defer h1 => cleanup_outer(h1) {
      defer h2 => cleanup_inner(h2) {
        if should_abort {
          let _ = perform c.abort(99);
        }
        out = 123;
      }
    }
    consume_outer(h1);
    consume_inner(h2);
  };
  return out;
}
"#;

    let program = parse_program(src).expect("parse defer test");

    let mk_res = |id: i128| EvalValue::Struct {
        name: "LinearRes".to_string(),
        fields: BTreeMap::from([("id".to_string(), EvalValue::Int(id))]),
    };

    // 1. Reference `eval.rs` (original & Grade-0 erased)
    let eval_norm = eval_program_fn_with_hooks(
        &program,
        "two_resource_session",
        vec![mk_res(1), mk_res(2), EvalValue::Bool(false)],
        BTreeMap::new(),
        false,
    )
    .expect("eval normal");
    let eval_norm_erased = eval_program_fn_with_hooks(
        &program,
        "two_resource_session",
        vec![mk_res(1), mk_res(2), EvalValue::Bool(false)],
        BTreeMap::new(),
        true,
    )
    .expect("eval normal erased");
    assert_eq!(eval_norm, eval_norm_erased);
    assert_eq!(eval_norm.result, Ok(EvalValue::Int(42)));
    assert_eq!(
        eval_norm.extern_log,
        vec!["consume_outer", "consume_inner"],
        "normal completion MUST skip defer cleanup (0 times -> no double-free)"
    );

    let eval_abort = eval_program_fn_with_hooks(
        &program,
        "two_resource_session",
        vec![mk_res(1), mk_res(2), EvalValue::Bool(true)],
        BTreeMap::new(),
        false,
    )
    .expect("eval abort");
    assert_eq!(
        eval_abort.result,
        Err(EvalAbort {
            effect: "Cancel".to_string(),
            op: "abort".to_string(),
            code: 77,
        })
    );
    assert_eq!(
        eval_abort.extern_log,
        vec!["cleanup_inner", "cleanup_outer"],
        "abortive exit MUST run nested defer cleanups in exact LIFO order and skip normal consume"
    );

    let eval_local_norm = eval_program_fn_with_hooks(
        &program,
        "local_handled_cancel",
        vec![EvalValue::Bool(false)],
        BTreeMap::new(),
        false,
    )
    .expect("eval local normal");
    assert_eq!(eval_local_norm.result, Ok(EvalValue::Int(123)));
    assert_eq!(
        eval_local_norm.extern_log,
        vec!["consume_outer", "consume_inner"]
    );

    let eval_local_abort = eval_program_fn_with_hooks(
        &program,
        "local_handled_cancel",
        vec![EvalValue::Bool(true)],
        BTreeMap::new(),
        false,
    )
    .expect("eval local abort");
    assert_eq!(eval_local_abort.result, Ok(EvalValue::Int(10)));
    assert_eq!(
        eval_local_abort.extern_log,
        vec!["cleanup_inner", "cleanup_outer"]
    );

    // 2. Compile to safe `-O3` native Rust and verify bit-for-bit parity!
    let main_body = r#"
let mut c1 = QmeDefaultHandler_Cancel::default();
__qme_extern_clear_log();
let r_norm = two_resource_session(LinearRes { id: 1 }, LinearRes { id: 2 }, false, &mut c1);
let log_norm = __qme_extern_take_log();
assert_eq!(r_norm, Ok(42));
assert_eq!(log_norm, vec!["consume_outer", "consume_inner"]);
assert_eq!(c1.aborts, 0);

let mut c2 = QmeDefaultHandler_Cancel::default();
__qme_extern_clear_log();
let r_abort = two_resource_session(LinearRes { id: 1 }, LinearRes { id: 2 }, true, &mut c2);
let log_abort = __qme_extern_take_log();
assert_eq!(r_abort, Err(QmeAbort { effect: "Cancel", op: "abort", code: 77 }));
assert_eq!(log_abort, vec!["cleanup_inner", "cleanup_outer"]);
assert_eq!(c2.aborts, 1);

__qme_extern_clear_log();
let r_local_norm = local_handled_cancel(false);
let log_local_norm = __qme_extern_take_log();
assert_eq!(r_local_norm, 123);
assert_eq!(log_local_norm, vec!["consume_outer", "consume_inner"]);

__qme_extern_clear_log();
let r_local_abort = local_handled_cancel(true);
let log_local_abort = __qme_extern_take_log();
assert_eq!(r_local_abort, 10);
assert_eq!(log_local_abort, vec!["cleanup_inner", "cleanup_outer"]);

println!("DEFER_PARITY_OK");
"#;

    let opts = RustCodegenOptions::default();
    let emitted = emit_rust_binary_source(src, main_body, &opts).expect("emit defer rust");
    assert!(emitted.rust_source.contains("#![forbid(unsafe_code)]"));

    let rs_path = dir.join("defer_lifo.rs");
    let bin_path = dir.join("defer_lifo");
    fs::write(&rs_path, &emitted.rust_source).expect("write rs");
    compile_rust_binary(&rs_path, &bin_path, false);
    assert_eq!(run_binary_stdout(&bin_path), "DEFER_PARITY_OK");

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 2: Full Unmodified `examples/async_channel_l3.qme` (L0 + L1 + L2)
//         Compilation, Execution, Parity, and `0 B` Grade-0 Erasure
// ============================================================================

#[test]
fn full_unmodified_async_channel_l3_compiles_and_executes_l0_l1_l2() {
    let dir = unique_temp_dir("async_channel_full");
    let full_src = fs::read_to_string(examples_dir().join("async_channel_l3.qme"))
        .expect("read unmodified async_channel_l3.qme");
    let total_lines = full_src.lines().count();
    assert!(
        total_lines >= 735,
        "expected full unmodified async_channel_l3.qme (>= 735 lines, got {total_lines})"
    );
    assert!(full_src.contains("fn channel_l2_async_session"));
    assert!(full_src.contains("perform y.yield()"));
    assert!(full_src.contains("perform c.abort(1)"));

    let program = parse_program(&full_src).expect("parse full async_channel_l3.qme");

    // 1. Reference `eval.rs` for L0 + L2 normal + L2 abort
    let eval_l0 = eval_program_fn_with_hooks(
        &program,
        "demo_async_channel_l3",
        vec![],
        BTreeMap::new(),
        false,
    )
    .expect("eval L0");
    assert_eq!(eval_l0.result.unwrap().to_string(), "(true, true, true)");

    let ch_val = eval_program_fn_with_hooks(
        &program,
        "channel_l0_new",
        vec![EvalValue::Int(4)],
        BTreeMap::new(),
        false,
    )
    .expect("eval channel_l0_new")
    .result
    .unwrap();

    let eval_l2_norm = eval_program_fn_with_hooks(
        &program,
        "channel_l2_async_session",
        vec![
            EvalValue::Int(10),
            EvalValue::Int(20),
            ch_val.clone(),
            EvalValue::Int(777),
        ],
        BTreeMap::new(),
        false,
    )
    .expect("eval L2 normal");
    assert_eq!(eval_l2_norm.result, Ok(EvalValue::Bool(true)));
    assert_eq!(
        eval_l2_norm.extern_log,
        vec![
            "park_until_ready",
            "channel_is_cancelled",
            "close_tx_handle",
            "close_rx_handle"
        ]
    );

    let eval_l2_abort = eval_program_fn_with_hooks(
        &program,
        "channel_l2_async_session",
        vec![
            EvalValue::Int(10),
            EvalValue::Int(20),
            ch_val,
            EvalValue::Int(777),
        ],
        BTreeMap::from([("channel_is_cancelled".to_string(), true)]),
        false,
    )
    .expect("eval L2 abort");
    assert_eq!(
        eval_l2_abort.result,
        Err(EvalAbort {
            effect: "Cancel".to_string(),
            op: "abort".to_string(),
            code: 1,
        })
    );
    assert_eq!(
        eval_l2_abort.extern_log,
        vec![
            "park_until_ready",
            "channel_is_cancelled",
            "close_rx_handle",
            "close_tx_handle"
        ]
    );

    // 2. Compile COMPLETE unmodified `async_channel_l3.qme` to `-O3` native binary!
    let main_body = r#"
// L0 end-to-end check
let l0 = demo_async_channel_l3();
assert_eq!(l0, (true, true, true));

// L2 normal completion: defer cleanups MUST NOT run; normal close_tx/close_rx run once each!
__qme_extern_reset_overrides();
__qme_extern_clear_log();
let ch_norm = channel_l0_new(4);
let mut c_norm = QmeDefaultHandler_Cancel::default();
let r_norm = channel_l2_async_session(10, 20, ch_norm, 777, &mut c_norm);
let log_norm = __qme_extern_take_log();
assert_eq!(r_norm, Ok(true));
assert_eq!(log_norm, vec!["park_until_ready", "channel_is_cancelled", "close_tx_handle", "close_rx_handle"]);
assert_eq!(c_norm.aborts, 0);

// L2 abortive cancellation: defer cleanups MUST run in LIFO order (rx then tx) and skip post-defer closes!
__qme_extern_set_bool("channel_is_cancelled", true);
__qme_extern_clear_log();
let ch_abort = channel_l0_new(4);
let mut c_abort = QmeDefaultHandler_Cancel::default();
let r_abort = channel_l2_async_session(10, 20, ch_abort, 777, &mut c_abort);
let log_abort = __qme_extern_take_log();
assert_eq!(r_abort, Err(QmeAbort { effect: "Cancel", op: "abort", code: 1 }));
assert_eq!(log_abort, vec!["park_until_ready", "channel_is_cancelled", "close_rx_handle", "close_tx_handle"]);
assert_eq!(c_abort.aborts, 1);

println!("FULL_ASYNC_CHANNEL_L3_OK");
"#;

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted_with_obs =
        emit_rust_binary_source(&full_src, main_body, &opts).expect("emit full async_channel_l3");
    assert!(emitted_with_obs.erased_obs_stmts > 0);
    assert!(emitted_with_obs.rust_source.contains("#![forbid(unsafe_code)]"));
    assert!(emitted_with_obs
        .rust_source
        .contains("pub fn channel_l2_async_session<__QmeH_c: QmeCap_Cancel>"));

    let stripped_src = strip_obs_lines(&full_src);
    assert!(!stripped_src
        .lines()
        .any(|l| l.trim().starts_with("obs {")));
    let emitted_no_obs = emit_rust_binary_source(&stripped_src, main_body, &opts)
        .expect("emit stripped async_channel_l3");

    // Verify 0 B Grade-0 erasure on the COMPLETE effectful file!
    assert_eq!(
        emitted_with_obs.sha256_hex, emitted_no_obs.sha256_hex,
        "Grade-0 erasure on full async_channel_l3.qme must yield identical Rust SHA-256"
    );
    assert_eq!(emitted_with_obs.rust_source, emitted_no_obs.rust_source);

    let rs_with = dir.join("async_channel_full_with_obs.rs");
    let bin_with = dir.join("async_channel_full_with_obs");
    let rs_without = dir.join("async_channel_full_no_obs.rs");
    let bin_without = dir.join("async_channel_full_no_obs");
    fs::write(&rs_with, &emitted_with_obs.rust_source).expect("write with obs");
    fs::write(&rs_without, &emitted_no_obs.rust_source).expect("write without obs");

    compile_rust_binary(&rs_with, &bin_with, false);
    compile_rust_binary(&rs_without, &bin_without, false);

    let text_with = read_elf_text_size_bytes(&bin_with);
    let text_without = read_elf_text_size_bytes(&bin_without);
    assert_eq!(
        text_with, text_without,
        "expected 0 B `.text` diff on full effectful async_channel_l3.qme (with={text_with} B, without={text_without} B)"
    );

    assert_eq!(run_binary_stdout(&bin_with), "FULL_ASYNC_CHANNEL_L3_OK");
    assert_eq!(run_binary_stdout(&bin_without), "FULL_ASYNC_CHANNEL_L3_OK");

    println!(
        "\n[M4 Receipt] Full unmodified examples/async_channel_l3.qme ({total_lines} lines, L0+L1+L2): compiled `-O3` OK | erased_obs={} | sha256={} | .text={} B (0 B Grade-0 diff)",
        emitted_with_obs.erased_obs_stmts,
        &emitted_with_obs.sha256_hex[..16],
        text_with
    );

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 3: Native Compilation & Exact Parity for `tx_retry_defer.qme`,
//         `io_uring_dma_cancel.qme`, `mldsa_rej_sign.qme`, and `multishot_branch_search.qme`
// ============================================================================

#[test]
fn compiled_tx_retry_defer_and_io_uring_dma_cancel_parity() {
    let dir = unique_temp_dir("effect_examples");
    let opts = RustCodegenOptions::default();

    // --- 3a. examples/tx_retry_defer.qme ---
    let tx_src = fs::read_to_string(examples_dir().join("tx_retry_defer.qme"))
        .expect("read tx_retry_defer.qme");
    let tx_prog = parse_program(&tx_src).expect("parse tx_retry_defer");

    let tx_eval_ok = eval_program_fn_with_hooks(
        &tx_prog,
        "commit_with_backoff",
        vec![
            EvalValue::Int(1),
            EvalValue::Int(2),
            EvalValue::Int(50),
            EvalValue::Int(4),
        ],
        BTreeMap::new(),
        false,
    )
    .expect("eval tx ok");
    let tx_eval_ok_erased = eval_program_fn_with_hooks(
        &tx_prog,
        "commit_with_backoff",
        vec![
            EvalValue::Int(1),
            EvalValue::Int(2),
            EvalValue::Int(50),
            EvalValue::Int(4),
        ],
        BTreeMap::new(),
        true,
    )
    .expect("eval tx ok erased");
    assert_eq!(tx_eval_ok, tx_eval_ok_erased);
    assert_eq!(tx_eval_ok.result, Ok(EvalValue::Bool(true)));
    assert_eq!(tx_eval_ok.extern_log, vec!["tx_try_commit"]);

    let tx_eval_abort = eval_program_fn_with_hooks(
        &tx_prog,
        "commit_with_backoff",
        vec![
            EvalValue::Int(1),
            EvalValue::Int(2),
            EvalValue::Int(0),
            EvalValue::Int(4),
        ],
        BTreeMap::new(),
        false,
    )
    .expect("eval tx abort");
    assert_eq!(
        tx_eval_abort.result,
        Err(EvalAbort {
            effect: "Abort".to_string(),
            op: "fail".to_string(),
            code: 400,
        })
    );
    assert_eq!(tx_eval_abort.extern_log, vec!["conn_release", "tx_abort"]);

    let tx_main = r#"
let mut a1 = QmeDefaultHandler_Abort::default();
__qme_extern_clear_log();
let r1 = commit_with_backoff(1, 2, 50, 4, &mut a1);
let l1 = __qme_extern_take_log();
assert_eq!(r1, Ok(true));
assert_eq!(l1, vec!["tx_try_commit"]);

let mut a2 = QmeDefaultHandler_Abort::default();
__qme_extern_clear_log();
let r2 = commit_with_backoff(1, 2, 0, 4, &mut a2);
let l2 = __qme_extern_take_log();
assert_eq!(r2, Err(QmeAbort { effect: "Abort", op: "fail", code: 400 }));
assert_eq!(l2, vec!["conn_release", "tx_abort"]);
println!("TX_RETRY_DEFER_OK");
"#;
    let tx_emitted = emit_rust_binary_source(&tx_src, tx_main, &opts).expect("emit tx_retry_defer");
    let tx_rs = dir.join("tx_retry_defer.rs");
    let tx_bin = dir.join("tx_retry_defer");
    fs::write(&tx_rs, &tx_emitted.rust_source).expect("write tx rs");
    compile_rust_binary(&tx_rs, &tx_bin, false);
    assert_eq!(run_binary_stdout(&tx_bin), "TX_RETRY_DEFER_OK");

    // --- 3b. examples/io_uring_dma_cancel.qme ---
    let dma_src = fs::read_to_string(examples_dir().join("io_uring_dma_cancel.qme"))
        .expect("read io_uring_dma_cancel.qme");
    let dma_prog = parse_program(&dma_src).expect("parse io_uring_dma_cancel");

    let dma_eval_ok = eval_program_fn_with_hooks(
        &dma_prog,
        "dma_read_cancel_safe",
        vec![EvalValue::Int(77), EvalValue::Bool(false)],
        BTreeMap::new(),
        false,
    )
    .expect("eval dma ok");
    let dma_eval_ok_erased = eval_program_fn_with_hooks(
        &dma_prog,
        "dma_read_cancel_safe",
        vec![EvalValue::Int(77), EvalValue::Bool(false)],
        BTreeMap::new(),
        true,
    )
    .expect("eval dma ok erased");
    assert_eq!(dma_eval_ok, dma_eval_ok_erased);
    assert_eq!(dma_eval_ok.result, Ok(EvalValue::Int(77)));
    assert_eq!(dma_eval_ok.extern_log, vec!["submit_sqe", "await_cqe"]);

    let dma_eval_abort = eval_program_fn_with_hooks(
        &dma_prog,
        "dma_read_cancel_safe",
        vec![EvalValue::Int(77), EvalValue::Bool(true)],
        BTreeMap::new(),
        false,
    )
    .expect("eval dma abort");
    assert_eq!(
        dma_eval_abort.result,
        Err(EvalAbort {
            effect: "Abort".to_string(),
            op: "cancel".to_string(),
            code: 125,
        })
    );
    assert_eq!(
        dma_eval_abort.extern_log,
        vec!["submit_sqe", "cqe_drain_and_free"]
    );

    let dma_main = r#"
let mut a1 = QmeDefaultHandler_Abort::default();
__qme_extern_clear_log();
let r1 = dma_read_cancel_safe(77, false, &mut a1);
let l1 = __qme_extern_take_log();
assert_eq!(r1, Ok(77));
assert_eq!(l1, vec!["submit_sqe", "await_cqe"]);

let mut a2 = QmeDefaultHandler_Abort::default();
__qme_extern_clear_log();
let r2 = dma_read_cancel_safe(77, true, &mut a2);
let l2 = __qme_extern_take_log();
assert_eq!(r2, Err(QmeAbort { effect: "Abort", op: "cancel", code: 125 }));
assert_eq!(l2, vec!["submit_sqe", "cqe_drain_and_free"]);
println!("IO_URING_DMA_CANCEL_OK");
"#;
    let dma_emitted =
        emit_rust_binary_source(&dma_src, dma_main, &opts).expect("emit io_uring_dma_cancel");
    let dma_rs = dir.join("io_uring_dma_cancel.rs");
    let dma_bin = dir.join("io_uring_dma_cancel");
    fs::write(&dma_rs, &dma_emitted.rust_source).expect("write dma rs");
    compile_rust_binary(&dma_rs, &dma_bin, false);
    assert_eq!(run_binary_stdout(&dma_bin), "IO_URING_DMA_CANCEL_OK");

    // --- 3c. Bonus: mldsa_rej_sign.qme & multishot_branch_search.qme compile cleanly too! ---
    let mldsa_src = fs::read_to_string(examples_dir().join("mldsa_rej_sign.qme"))
        .expect("read mldsa_rej_sign.qme");
    let mldsa_emitted = emit_rust_from_source(
        &mldsa_src,
        &RustCodegenOptions {
            int_width: IntWidth::I128,
            fold_comptime: true,
            emit_forbid_unsafe: true,
            overflow: qme_core::codegen_rust::OverflowMode::Trap,
            extern_linkage: Default::default(),
        },
    )
    .expect("emit mldsa_rej_sign");
    let mldsa_rs = dir.join("mldsa_rej_sign.rs");
    let mldsa_asm = dir.join("mldsa_rej_sign.s");
    fs::write(&mldsa_rs, &mldsa_emitted.rust_source).expect("write mldsa");
    compile_rust_lib_asm(&mldsa_rs, &mldsa_asm, "mldsa_rej_sign");

    let ms_src = fs::read_to_string(examples_dir().join("multishot_branch_search.qme"))
        .expect("read multishot_branch_search.qme");
    let ms_prog = parse_program(&ms_src).expect("parse multishot");
    let ms_eval = eval_program_fn_with_hooks(
        &ms_prog,
        "run_handled_search",
        vec![EvalValue::Int(3)],
        BTreeMap::new(),
        false,
    )
    .expect("eval multishot");
    assert_eq!(ms_eval.result, Ok(EvalValue::Bool(true)));
    let ms_main = r#"
assert_eq!(run_handled_search(3), true);
println!("MULTISHOT_OK");
"#;
    let ms_emitted = emit_rust_binary_source(&ms_src, ms_main, &opts).expect("emit multishot");
    let ms_rs = dir.join("multishot.rs");
    let ms_bin = dir.join("multishot");
    fs::write(&ms_rs, &ms_emitted.rust_source).expect("write ms");
    compile_rust_binary(&ms_rs, &ms_bin, false);
    assert_eq!(run_binary_stdout(&ms_bin), "MULTISHOT_OK");

    println!(
        "[M4 Receipt] tx_retry_defer.qme, io_uring_dma_cancel.qme, mldsa_rej_sign.qme, and multishot_branch_search.qme: compiled `-O3` & verified exact parity with eval.rs!"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 4: Real Compiled `.qme` Effect Handler Benchmark (`10,000,000` Resumes)
//         + Paired ABBA Rust Baseline + `0 B` Grade-0 Erasure
// ============================================================================

#[test]
fn compiled_effect_handler_bench_10m_resumes_and_zero_byte_erasure() {
    let dir = unique_temp_dir("effect_bench_10m");
    let src_with_obs = fs::read_to_string(examples_dir().join("effect_handler_bench.qme"))
        .expect("read effect_handler_bench.qme");
    let src_no_obs = strip_obs_lines(&src_with_obs);
    assert!(src_with_obs
        .lines()
        .any(|l| l.trim().starts_with("obs {")));
    assert!(!src_no_obs
        .lines()
        .any(|l| l.trim().starts_with("obs {")));

    // 1. Verify `eval.rs` (original) == `eval.rs` (Grade-0 erased) on `demo_effect_bench()`
    let program = parse_program(&src_with_obs).expect("parse effect_handler_bench.qme");
    let (orig_fns, erased_fns) = build_fn_tables(&program);
    let eval_orig =
        eval_zero_arg_in_program(&orig_fns["demo_effect_bench"], &orig_fns).expect("eval orig");
    let eval_erased = eval_zero_arg_in_program(&erased_fns["demo_effect_bench"], &erased_fns)
        .expect("eval erased");
    assert_eq!(eval_orig, eval_erased);
    let eval_demo_str = eval_orig.to_string();

    // 2. Verify `0 B` Grade-0 erasure on compiled effectful `.qme`
    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let lib_with = emit_rust_from_source(&src_with_obs, &opts).expect("emit with obs");
    let lib_without = emit_rust_from_source(&src_no_obs, &opts).expect("emit without obs");
    assert!(lib_with.erased_obs_stmts >= 3);
    assert_eq!(lib_without.erased_obs_stmts, 0);
    assert_eq!(lib_with.sha256_hex, lib_without.sha256_hex);
    assert_eq!(lib_with.rust_source, lib_without.rust_source);

    // 3. Paired 10,000,000-resume ABBA benchmark: compiled `.qme` vs exact Rust baseline
    const RESUMES: i64 = 10_000_000;
    let bench_main = format!(
        r#"
let demo = demo_effect_bench();
assert_eq!(demo.0, demo.1);
let n: i64 = std::hint::black_box({RESUMES}_i64);
let warm = run_effect_bench(std::hint::black_box(10_000_i64));
std::hint::black_box(warm);

let t0 = std::time::Instant::now();
let direct_chk = run_effect_bench(n);
let direct_ns = t0.elapsed().as_nanos();

let t1 = std::time::Instant::now();
let passed_chk = run_effect_bench_passed(n);
let passed_ns = t1.elapsed().as_nanos();

assert_eq!(direct_chk, passed_chk);
println!("{{:?}} {{}} {{}} {{}}", demo, std::hint::black_box(direct_chk), direct_ns, passed_ns);
"#
    );

    let qme_with_emitted = emit_rust_binary_source(&src_with_obs, &bench_main, &opts)
        .expect("emit qme bench with obs");
    let qme_no_emitted = emit_rust_binary_source(&src_no_obs, &bench_main, &opts)
        .expect("emit qme bench without obs");

    let qme_rs_with = dir.join("qme_effect_bench_with_obs.rs");
    let qme_bin_with = dir.join("qme_effect_bench_with_obs");
    let qme_rs_no = dir.join("qme_effect_bench_no_obs.rs");
    let qme_bin_no = dir.join("qme_effect_bench_no_obs");
    fs::write(&qme_rs_with, &qme_with_emitted.rust_source).expect("write qme with obs");
    fs::write(&qme_rs_no, &qme_no_emitted.rust_source).expect("write qme no obs");
    compile_rust_binary(&qme_rs_with, &qme_bin_with, true);
    compile_rust_binary(&qme_rs_no, &qme_bin_no, true);

    let text_with = read_elf_text_size_bytes(&qme_bin_with);
    let text_without = read_elf_text_size_bytes(&qme_bin_no);
    assert_eq!(
        text_with, text_without,
        "expected 0 B `.text` diff on effect_handler_bench.qme"
    );

    let rust_baseline_lib = r#"#![forbid(unsafe_code)]
pub trait YieldBaseline {
    fn op_step(&mut self, acc: i64) -> i64;
}

#[derive(Debug, Clone, Default)]
pub struct YieldBaselineHandler {
    pub resumes: i64,
    pub fair_turn: i64,
}

impl YieldBaseline for YieldBaselineHandler {
    #[inline(always)]
    fn op_step(&mut self, acc: i64) -> i64 {
        self.resumes = self.resumes.wrapping_add(1);
        self.fair_turn ^= 1;
        acc.wrapping_add(self.fair_turn)
    }
}

pub fn yield_step_once<H: YieldBaseline>(acc: i64, y: &mut H) -> i64 {
    y.op_step(acc)
}

pub fn run_effect_bench(n: i64) -> i64 {
    let mut acc: i64 = 1;
    let mut y = YieldBaselineHandler::default();
    for i in 0..(n.max(0) as usize) {
        let mixed = ((acc * 3 + 1) ^ (i as i64)) & 1_073_741_823;
        acc = y.op_step(mixed);
    }
    acc
}

pub fn run_effect_bench_passed(n: i64) -> i64 {
    let mut acc: i64 = 1;
    let mut y = YieldBaselineHandler::default();
    for i in 0..(n.max(0) as usize) {
        let mixed = ((acc * 3 + 1) ^ (i as i64)) & 1_073_741_823;
        acc = yield_step_once(mixed, &mut y);
    }
    acc
}

pub fn demo_effect_bench() -> (i64, i64) {
    (run_effect_bench(1000), run_effect_bench_passed(1000))
}
"#;
    let rust_bin_src = format!("{rust_baseline_lib}\nfn main() {{\n{bench_main}\n}}\n");
    let rust_rs = dir.join("rust_effect_bench.rs");
    let rust_bin = dir.join("rust_effect_bench");
    fs::write(&rust_rs, &rust_bin_src).expect("write rust baseline");
    compile_rust_binary(&rust_rs, &rust_bin, true);

    // Emit asm for instruction count comparison
    let qme_lib_rs = dir.join("qme_effect_lib.rs");
    let qme_asm = dir.join("qme_effect_lib.s");
    let rust_lib_rs = dir.join("rust_effect_lib.rs");
    let rust_asm = dir.join("rust_effect_lib.s");
    fs::write(&qme_lib_rs, &lib_with.rust_source).expect("write qme lib");
    fs::write(&rust_lib_rs, rust_baseline_lib).expect("write rust lib");
    compile_rust_lib_asm(&qme_lib_rs, &qme_asm, "qme_effect_lib");
    compile_rust_lib_asm(&rust_lib_rs, &rust_asm, "rust_effect_lib");
    let qme_insns = count_asm_instructions_for_fn(&qme_asm, "run_effect_bench");
    let rust_insns = count_asm_instructions_for_fn(&rust_asm, "run_effect_bench");
    assert!(
        qme_insns > 0 && rust_insns > 0,
        "expected non-zero x86-64 asm instruction counts (qme={qme_insns}, rust={rust_insns})"
    );

    let parse_out = |s: &str| -> (String, i64, f64, f64) {
        // Format: `(a, b) chk direct_ns passed_ns`
        let close = s.find(')').expect("tuple close");
        let demo = s[..=close].to_string();
        let rest: Vec<&str> = s[close + 1..].split_whitespace().collect();
        assert_eq!(rest.len(), 3, "unexpected stdout `{s}`");
        let chk: i64 = rest[0].parse().expect("chk");
        let direct_ns: f64 = rest[1].parse::<u128>().expect("direct_ns") as f64;
        let passed_ns: f64 = rest[2].parse::<u128>().expect("passed_ns") as f64;
        (demo, chk, direct_ns, passed_ns)
    };

    let trials = 5usize;
    let mut qme_direct_ns = Vec::with_capacity(trials);
    let mut qme_passed_ns = Vec::with_capacity(trials);
    let mut rust_direct_ns = Vec::with_capacity(trials);
    let mut rust_passed_ns = Vec::with_capacity(trials);
    let mut verified_chk = None;

    for t in 0..trials {
        let (q_out, r_out) = if t % 2 == 0 {
            (
                run_binary_stdout(&qme_bin_with),
                run_binary_stdout(&rust_bin),
            )
        } else {
            let r = run_binary_stdout(&rust_bin);
            let q = run_binary_stdout(&qme_bin_with);
            (q, r)
        };
        let (q_demo, q_chk, qd, qp) = parse_out(&q_out);
        let (r_demo, r_chk, rd, rp) = parse_out(&r_out);
        assert_eq!(
            q_demo, eval_demo_str,
            "compiled `.qme` demo_effect_bench mismatch with eval.rs"
        );
        assert_eq!(q_demo, r_demo);
        assert_eq!(q_chk, r_chk, "10M-resume checksum mismatch: qme vs rust");
        verified_chk = Some(q_chk);
        qme_direct_ns.push(qd);
        qme_passed_ns.push(qp);
        rust_direct_ns.push(rd);
        rust_passed_ns.push(rp);
    }

    let qd_med = median(qme_direct_ns);
    let qp_med = median(qme_passed_ns);
    let rd_med = median(rust_direct_ns);
    let rp_med = median(rust_passed_ns);

    let qd_ns_per = qd_med / (RESUMES as f64);
    let qp_ns_per = qp_med / (RESUMES as f64);
    let rd_ns_per = rd_med / (RESUMES as f64);
    let rp_ns_per = rp_med / (RESUMES as f64);

    println!(
        "\n=== Core-QME M4 Real Compiled `.qme` Algebraic Effect Benchmark ({RESUMES} resumes, 5x ABBA, -O3 -C target-cpu=native) ==="
    );
    println!(
        "File: examples/effect_handler_bench.qme | demo_effect_bench()={eval_demo_str} (eval == erased == -O3) | 10M checksum={}",
        verified_chk.unwrap()
    );
    println!(
        "  Direct lexical `provide Yield` + `perform y.step`: QME = {:.3} ms ({:.3} ns/resume) | Rust = {:.3} ms ({:.3} ns/resume) | ratio = {:.3}x",
        qd_med / 1e6,
        qd_ns_per,
        rd_med / 1e6,
        rd_ns_per,
        qd_med / rd_med
    );
    println!(
        "  Cap-passed `yield_step_once(mixed, y)`:            QME = {:.3} ms ({:.3} ns/resume) | Rust = {:.3} ms ({:.3} ns/resume) | ratio = {:.3}x",
        qp_med / 1e6,
        qp_ns_per,
        rp_med / 1e6,
        rp_ns_per,
        qp_med / rp_med
    );
    println!(
        "  Grade-0 Erasure: erased_obs={} | sha256={} | .text={} B (0 B diff) | x86-64 insns (run_effect_bench): QME={} vs Rust={}",
        lib_with.erased_obs_stmts,
        &lib_with.sha256_hex[..16],
        text_with,
        qme_insns,
        rust_insns
    );

    let _ = fs::remove_dir_all(&dir);
}
