#![forbid(unsafe_code)]
//! Flagship M3 4-Layer Colorless-Async Bounded FIFO Channel Verification & Differential Oracle.
//!
//! Verifies `examples/async_channel_l3.qme` against ALL frozen obligations in
//! `specs/async_channel_l3.md` and `benchmarks/frozen/benchmark_targets.toml`:
//!   1. Static checking (`0` diagnostics), real Tier-1 `qme-smt` (`oxiz`) discharge (`smt_discharged > 0`),
//!      3 verified zoom edges (`TS`, `LIVE`, `LIVE`), genuine AST-derived `defer`/`provide` verification,
//!      and composite `AsyncChannelFullChain` liveness badge == `LIVE` (via `ts_lifts_under_live`).
//!   2. Explicit Semantic Zoom LOC compression ratio `L0 LOC / L3 LOC >= 10.0x` (counting non-blank,
//!      non-comment code lines between `// === LAYER L0 START ===`..`END` and `L3 START`..`END`).
//!   3. Exact behavioral parity of `demo_async_channel_l3()` and `channel_l0_run_batch` across:
//!      - `eval.rs` original AST
//!      - `eval.rs` Grade-0 erased AST (`erase_fn_grade0`)
//!      - Compiled native `-O3` binary via `codegen_rust::emit_rust_binary_source` + `rustc`
//!      - Zero-byte Grade-0 source erasure overhead (identical emitted Rust SHA-256).
//!   4. `proptest` differential FIFO & drain oracle against Rust `VecDeque<i128>` over random
//!      capacities `1..=16` and random operation sequences (`Send`, `Recv`, `Peek`, `CloseTx`, `CloseRx`),
//!      verifying strict FIFO ordering, capacity bound `0 <= count <= cap`, wrap-around indexing,
//!      non-losing closed rejection `SendResult::Closed(v)`, and exact FIFO drain on `close_rx` (`ADR-013`).

use proptest::prelude::*;
use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::{
    EvalValue, FnDecl, build_fn_tables, check_program, check_source, eval_fn_call_in_program,
    eval_zero_arg_in_program, parse_program,
};
use qme_core::zoom::LivenessBadge;
use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

const L0_START_MARKER: &str = "// === LAYER L0 START ===";
const L0_END_MARKER: &str = "// === LAYER L0 END ===";
const L3_START_MARKER: &str = "// === LAYER L3 START ===";
const L3_END_MARKER: &str = "// === LAYER L3 END ===";

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct CachedChannelProgram {
    src: String,
    orig_fns: BTreeMap<String, FnDecl>,
    erased_fns: BTreeMap<String, FnDecl>,
}

static CHANNEL_CACHE: OnceLock<CachedChannelProgram> = OnceLock::new();

fn example_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/async_channel_l3.qme")
}

fn cached_channel() -> &'static CachedChannelProgram {
    CHANNEL_CACHE.get_or_init(|| {
        let src = fs::read_to_string(example_path()).expect("read examples/async_channel_l3.qme");
        let prog = parse_program(&src).expect("parse examples/async_channel_l3.qme");
        let report = check_program(&prog);
        assert!(
            report.is_ok(),
            "async_channel_l3.qme failed static check: {:?}",
            report.diagnostics
        );
        let (orig_fns, erased_fns) = build_fn_tables(&prog);
        CachedChannelProgram {
            src,
            orig_fns,
            erased_fns,
        }
    })
}

fn extract_section<'a>(src: &'a str, start_marker: &str, end_marker: &str) -> &'a str {
    let start_idx = src
        .find(start_marker)
        .unwrap_or_else(|| panic!("missing start marker `{start_marker}`"))
        + start_marker.len();
    let after_start = &src[start_idx..];
    let end_rel = after_start
        .find(end_marker)
        .unwrap_or_else(|| panic!("missing end marker `{end_marker}`"));
    after_start[..end_rel].trim()
}

fn count_code_lines(section: &str) -> usize {
    section
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with("//"))
        .count()
}

fn eval_both(
    orig: &BTreeMap<String, FnDecl>,
    erased: &BTreeMap<String, FnDecl>,
    fn_name: &str,
    args: Vec<EvalValue>,
) -> EvalValue {
    let v_orig = eval_fn_call_in_program(fn_name, args.clone(), orig)
        .unwrap_or_else(|e| panic!("eval orig `{fn_name}` failed: {e}"));
    let v_erased = eval_fn_call_in_program(fn_name, args, erased)
        .unwrap_or_else(|e| panic!("eval erased `{fn_name}` failed: {e}"));
    assert_eq!(
        v_orig, v_erased,
        "Grade-0 erasure changed semantics of `{fn_name}`"
    );
    v_orig
}

fn unique_temp_dir(tag: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("qme_m3_channel_{tag}_{pid}_{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn extract_struct_fields(val: &EvalValue) -> &BTreeMap<String, EvalValue> {
    match val {
        EvalValue::Struct { name, fields } => {
            assert_eq!(name, "ChannelL0", "expected ChannelL0 struct, got `{name}`");
            fields
        }
        other => panic!("expected ChannelL0 struct, got `{other}`"),
    }
}

fn field_int(fields: &BTreeMap<String, EvalValue>, key: &str) -> i128 {
    match fields.get(key) {
        Some(EvalValue::Int(v)) => *v,
        other => panic!("expected Int field `{key}`, got `{other:?}`"),
    }
}

fn field_bool(fields: &BTreeMap<String, EvalValue>, key: &str) -> bool {
    match fields.get(key) {
        Some(EvalValue::Bool(v)) => *v,
        other => panic!("expected Bool field `{key}`, got `{other:?}`"),
    }
}

// ============================================================================
// 1. Static Verification, Tier-1 SMT Discharge, Zoom Chain & LOC Compression
// ============================================================================

#[test]
fn async_channel_l3_static_smt_zoom_and_compression_ratio() {
    let cached = cached_channel();
    let report = check_source(&cached.src);

    assert!(
        report.is_ok(),
        "expected 0 diagnostics for async_channel_l3.qme, got: {:?}",
        report.diagnostics
    );
    assert!(
        report.smt_discharged > 0,
        "expected Tier-1 oxiz SMT to discharge linear channel invariants, got smt_discharged={}",
        report.smt_discharged
    );

    // Verify 3 zoom edges (`TS`, `LIVE`, `LIVE`) and continuous chain earning composite `LIVE`
    assert_eq!(
        report.verified_edges.len(),
        3,
        "expected 3 verified zoom edges (L0<=L1, L1<=L2, L2<=L3), got {}",
        report.verified_edges.len()
    );
    let badges: Vec<LivenessBadge> = report.verified_edges.iter().map(|e| e.badge()).collect();
    assert_eq!(
        badges,
        vec![LivenessBadge::Ts, LivenessBadge::Live, LivenessBadge::Live],
        "expected [TS, LIVE, LIVE] zoom badges, got {badges:?}"
    );
    assert!(
        badges.iter().all(|b| *b != LivenessBadge::Ti),
        "zero TI edges permitted in M3 channel chain"
    );

    // Verify M2.5 non-honor-system AST checks on `ChannelL2ToL3`
    let e23 = report.verified_edges[2].edge();
    assert_eq!(e23.name, "ChannelL2ToL3");
    assert_eq!(e23.source_layer, "channel_l2_async_session");
    assert_eq!(e23.target_layer, "AsyncChannelL3");
    for handle in ["tx", "rx"] {
        let mb = e23
            .mode_boundaries
            .iter()
            .find(|m| m.name == handle)
            .unwrap_or_else(|| panic!("missing mode boundary `{handle}` in ChannelL2ToL3"));
        assert!(
            mb.lexical_discharge_proved,
            "handle `{handle}` must have AST-verified lexical defer discharge"
        );
    }
    let yield_eb = e23
        .effect_boundaries
        .iter()
        .find(|eb| eb.name == "Yield")
        .expect("missing Yield effect boundary in ChannelL2ToL3");
    assert!(
        yield_eb.is_private_provide && yield_eb.outer_context_cannot_intercept && !yield_eb.retained_in_high,
        "Yield must be collapsed via AST-verified context-local provide"
    );

    assert_eq!(
        report.verified_chains.len(),
        1,
        "expected 1 verified zoom chain (AsyncChannelFullChain)"
    );
    let chain = &report.verified_chains[0];
    assert_eq!(chain.composite_badge(), LivenessBadge::Live);
    assert!(
        chain.used_ts_lift_under_live(),
        "expected valid lower-prefix TS-under-LIVE lift"
    );

    // Measure L0 / L3 non-blank, non-comment LOC compression ratio
    let l0_section = extract_section(&cached.src, L0_START_MARKER, L0_END_MARKER);
    let l3_section = extract_section(&cached.src, L3_START_MARKER, L3_END_MARKER);
    let l0_loc = count_code_lines(l0_section);
    let l3_loc = count_code_lines(l3_section);
    let ratio = (l0_loc as f64) / (l3_loc as f64);

    println!(
        "[M3-CHANNEL-METRICS] L0_LOC={l0_loc} L3_LOC={l3_loc} RATIO={ratio:.2}x smt_discharged={} edges=3 composite_badge={:?}",
        report.smt_discharged,
        chain.composite_badge()
    );

    assert!(
        l0_loc >= 220,
        "expected L0 non-blank non-comment LOC >= 220, got {l0_loc}"
    );
    assert!(
        l3_loc <= 20,
        "expected L3 non-blank non-comment LOC <= 20, got {l3_loc}"
    );
    assert!(
        ratio >= 10.0,
        "expected L0/L3 compression ratio >= 10.0x, got {ratio:.2}x ({l0_loc}/{l3_loc})"
    );
}

// ============================================================================
// 2. Eval.rs (Original & Grade-0 Erased) + Compiled Native -O3 Parity
// ============================================================================

#[test]
fn demo_async_channel_l3_eval_erasure_and_native_o3_parity() {
    let cached = cached_channel();

    // 1. Evaluate `demo_async_channel_l3()` in `eval.rs` (original AND Grade-0 erased!)
    let demo_orig = eval_zero_arg_in_program(&cached.orig_fns["demo_async_channel_l3"], &cached.orig_fns)
        .expect("eval original demo_async_channel_l3");
    let demo_erased = eval_zero_arg_in_program(
        &cached.erased_fns["demo_async_channel_l3"],
        &cached.erased_fns,
    )
    .expect("eval erased demo_async_channel_l3");

    let expected_demo = EvalValue::Tuple(vec![
        EvalValue::Bool(true),
        EvalValue::Bool(true),
        EvalValue::Bool(true),
    ]);
    assert_eq!(demo_orig, expected_demo);
    assert_eq!(demo_orig, demo_erased);

    // Also evaluate `channel_l0_run_batch(4, 24)` and `channel_l0_run_batch(1, 10)`
    let batch_cap4 = eval_both(
        &cached.orig_fns,
        &cached.erased_fns,
        "channel_l0_run_batch",
        vec![EvalValue::Int(4), EvalValue::Int(24)],
    );
    let batch_cap1 = eval_both(
        &cached.orig_fns,
        &cached.erased_fns,
        "channel_l0_run_batch",
        vec![EvalValue::Int(1), EvalValue::Int(10)],
    );

    // 2. Compile the COMPLETE, UNMODIFIED `examples/async_channel_l3.qme` (L0 + L1 + L2)
    //    via `codegen_rust::emit_rust_binary_source` + `rustc -C opt-level=3`
    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let main_body = r#"
let d = demo_async_channel_l3();
let b4 = channel_l0_run_batch(4, 24);
let b1 = channel_l0_run_batch(1, 10);
println!("{:?}|{:?}|{:?}", d, b4, b1);
"#;
    let emitted = emit_rust_binary_source(&cached.src, main_body, &opts)
        .expect("emit native Rust binary for full unmodified async_channel_l3.qme");
    assert!(
        emitted.rust_source.contains("pub fn channel_l1_owned_step")
            && emitted.rust_source.contains("pub fn channel_l2_async_session"),
        "expected full L0+L1+L2 compilation of unmodified async_channel_l3.qme"
    );
    assert!(
        emitted.erased_obs_stmts >= 10,
        "expected >= 10 erased obs/proof statements across full async_channel_l3.qme, got {}",
        emitted.erased_obs_stmts
    );

    // Verify 0-byte Grade-0 source overhead on the complete unmodified file:
    // removing `obs { ... }` lines yields byte-for-byte identical Rust SHA-256!
    let full_no_obs: String = cached
        .src
        .lines()
        .filter(|line| !line.trim_start().starts_with("obs {"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let emitted_no_obs = emit_rust_binary_source(&full_no_obs, main_body, &opts)
        .expect("emit native Rust binary without obs");
    assert_eq!(
        emitted.sha256_hex, emitted_no_obs.sha256_hex,
        "Grade-0 obs erasure must produce byte-identical Rust output on full async_channel_l3.qme"
    );

    let dir = unique_temp_dir("native_o3");
    let rs_path = dir.join("async_channel_l0.rs");
    let bin_path = dir.join("async_channel_l0_bin");
    fs::write(&rs_path, &emitted.rust_source).expect("write emitted rust source");

    let compile = Command::new("rustc")
        .arg("-C")
        .arg("opt-level=3")
        .arg("--edition=2024")
        .arg("-o")
        .arg(&bin_path)
        .arg(&rs_path)
        .output()
        .expect("spawn rustc");
    assert!(
        compile.status.success(),
        "rustc -C opt-level=3 failed:\nstderr:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path).output().expect("run compiled binary");
    assert!(
        run.status.success(),
        "compiled native binary failed:\nstderr:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );

    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_string();
    let expected_stdout = format!("{demo_orig}|{batch_cap4}|{batch_cap1}");
    assert_eq!(
        stdout, expected_stdout,
        "native -O3 output mismatch vs eval.rs"
    );
    println!("[M3-NATIVE-O3-PARITY] stdout={stdout} (exact parity + 0B Grade-0 erasure SHA-256={})", &emitted.sha256_hex[..16]);
}

// ============================================================================
// 3. Proptest Differential FIFO & Drain Oracle vs. Rust `VecDeque<i128>`
// ============================================================================

#[derive(Debug, Clone)]
enum ChannelOp {
    Send(i128),
    Recv,
    Peek,
    CloseTx,
    CloseRx,
}

fn arb_channel_op() -> impl Strategy<Value = ChannelOp> {
    prop_oneof![
        4 => (-10_000i128..=10_000i128).prop_map(ChannelOp::Send),
        4 => Just(ChannelOp::Recv),
        1 => Just(ChannelOp::Peek),
        1 => Just(ChannelOp::CloseTx),
        1 => Just(ChannelOp::CloseRx),
    ]
}

fn assert_channel_invariants(
    orig: &BTreeMap<String, FnDecl>,
    erased: &BTreeMap<String, FnDecl>,
    ch: &EvalValue,
    ref_q: &VecDeque<i128>,
    ref_closed: bool,
    cap: usize,
) {
    let fields = extract_struct_fields(ch);
    let head = field_int(fields, "head");
    let tail = field_int(fields, "tail");
    let count = field_int(fields, "count");
    let ch_cap = field_int(fields, "cap");
    let closed = field_bool(fields, "closed");

    assert_eq!(ch_cap, cap as i128, "capacity must remain invariant");
    assert!(
        count >= 0 && count <= ch_cap,
        "capacity bound violated: count={count}, cap={ch_cap}"
    );
    assert!(
        head >= 0 && head < ch_cap,
        "head wrap bound violated: head={head}, cap={ch_cap}"
    );
    assert!(
        tail >= 0 && tail < ch_cap,
        "tail wrap bound violated: tail={tail}, cap={ch_cap}"
    );
    assert_eq!(
        count,
        ref_q.len() as i128,
        "channel count diverged from VecDeque reference"
    );
    assert_eq!(
        closed, ref_closed,
        "channel closed flag diverged from reference"
    );

    // Check query helpers against reference state
    let is_full = eval_both(orig, erased, "channel_l0_is_full", vec![ch.clone()]);
    assert_eq!(is_full, EvalValue::Bool(ref_q.len() == cap));

    let is_empty = eval_both(orig, erased, "channel_l0_is_empty", vec![ch.clone()]);
    assert_eq!(is_empty, EvalValue::Bool(ref_q.is_empty()));

    let avail = eval_both(orig, erased, "channel_l0_available_space", vec![ch.clone()]);
    assert_eq!(avail, EvalValue::Int((cap - ref_q.len()) as i128));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn prop_channel_l0_differential_fifo_and_drain_oracle(
        cap in 1usize..=16,
        ops in prop::collection::vec(arb_channel_op(), 1..=50),
    ) {
        let cached = cached_channel();
        let orig = &cached.orig_fns;
        let erased = &cached.erased_fns;

        let mut ch = eval_both(orig, erased, "channel_l0_new", vec![EvalValue::Int(cap as i128)]);
        let mut ref_q: VecDeque<i128> = VecDeque::with_capacity(cap);
        let mut ref_closed = false;

        assert_channel_invariants(orig, erased, &ch, &ref_q, ref_closed, cap);

        for op in ops {
            match op {
                ChannelOp::Send(v) => {
                    let out = eval_both(
                        orig,
                        erased,
                        "channel_l0_send",
                        vec![ch, EvalValue::Int(v)],
                    );
                    let EvalValue::Tuple(mut elems) = out else {
                        prop_assert!(false, "expected (ChannelL0, SendResult) tuple");
                        unreachable!();
                    };
                    prop_assert_eq!(elems.len(), 2);
                    let res = elems.pop().unwrap();
                    ch = elems.pop().unwrap();

                    if ref_closed {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "SendResult".to_string(),
                                variant: "Closed".to_string(),
                                fields: vec![EvalValue::Int(v)],
                            },
                            "send on closed channel MUST return SendResult::Closed(v) without losing payload"
                        );
                    } else if ref_q.len() == cap {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "SendResult".to_string(),
                                variant: "Full".to_string(),
                                fields: vec![EvalValue::Int(v)],
                            },
                            "send on full open channel MUST return SendResult::Full(v) without losing payload"
                        );
                    } else {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "SendResult".to_string(),
                                variant: "Ok".to_string(),
                                fields: Vec::new(),
                            }
                        );
                        ref_q.push_back(v);
                    }
                }
                ChannelOp::Recv => {
                    let out = eval_both(orig, erased, "channel_l0_recv", vec![ch]);
                    let EvalValue::Tuple(mut elems) = out else {
                        prop_assert!(false, "expected (ChannelL0, RecvResult) tuple");
                        unreachable!();
                    };
                    prop_assert_eq!(elems.len(), 2);
                    let res = elems.pop().unwrap();
                    ch = elems.pop().unwrap();

                    if let Some(expected_v) = ref_q.pop_front() {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "RecvResult".to_string(),
                                variant: "Some".to_string(),
                                fields: vec![EvalValue::Int(expected_v)],
                            },
                            "recv MUST return strict FIFO head element (even after close_tx)"
                        );
                    } else if ref_closed {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "RecvResult".to_string(),
                                variant: "None".to_string(),
                                fields: Vec::new(),
                            }
                        );
                    } else {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "RecvResult".to_string(),
                                variant: "Empty".to_string(),
                                fields: Vec::new(),
                            }
                        );
                    }
                }
                ChannelOp::Peek => {
                    let res = eval_both(orig, erased, "channel_l0_peek_head", vec![ch.clone()]);
                    if let Some(&front) = ref_q.front() {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "RecvResult".to_string(),
                                variant: "Some".to_string(),
                                fields: vec![EvalValue::Int(front)],
                            }
                        );
                    } else if ref_closed {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "RecvResult".to_string(),
                                variant: "None".to_string(),
                                fields: Vec::new(),
                            }
                        );
                    } else {
                        prop_assert_eq!(
                            res,
                            EvalValue::Enum {
                                enum_name: "RecvResult".to_string(),
                                variant: "Empty".to_string(),
                                fields: Vec::new(),
                            }
                        );
                    }
                }
                ChannelOp::CloseTx => {
                    ch = eval_both(orig, erased, "channel_l0_close_tx", vec![ch]);
                    ref_closed = true;
                }
                ChannelOp::CloseRx => {
                    let out = eval_both(orig, erased, "channel_l0_close_rx", vec![ch]);
                    let EvalValue::Tuple(mut elems) = out else {
                        prop_assert!(false, "expected (ChannelL0, Array, Nat) tuple");
                        unreachable!();
                    };
                    prop_assert_eq!(elems.len(), 3);
                    let EvalValue::Int(drained_len) = elems.pop().unwrap() else {
                        prop_assert!(false, "expected Int drained count");
                        unreachable!();
                    };
                    let EvalValue::Array(drained_arr) = elems.pop().unwrap() else {
                        prop_assert!(false, "expected Array drained buffer");
                        unreachable!();
                    };
                    ch = elems.pop().unwrap();

                    let expected_drained: Vec<i128> = ref_q.drain(..).collect();
                    ref_closed = true;

                    prop_assert_eq!(
                        drained_len,
                        expected_drained.len() as i128,
                        "close_rx drained count mismatch (zero silent drops permitted)"
                    );
                    let actual_prefix: Vec<i128> = drained_arr
                        .iter()
                        .take(drained_len as usize)
                        .map(|ev| match ev {
                            EvalValue::Int(x) => *x,
                            other => panic!("expected Int in drained array, got {other}"),
                        })
                        .collect();
                    prop_assert_eq!(
                        actual_prefix,
                        expected_drained,
                        "close_rx MUST drain ALL remaining buffered elements in strict FIFO order"
                    );
                }
            }

            assert_channel_invariants(orig, erased, &ch, &ref_q, ref_closed, cap);
        }
    }

    #[test]
    fn prop_channel_l0_cooperative_batch_scheduler_soundness(
        cap in 1usize..=12,
        n_items in 0usize..=32,
    ) {
        let cached = cached_channel();
        let out = eval_both(
            &cached.orig_fns,
            &cached.erased_fns,
            "channel_l0_run_batch",
            vec![EvalValue::Int(cap as i128), EvalValue::Int(n_items as i128)],
        );
        let expected_sum: i128 = (0..n_items as i128)
            .map(|k| (k + 1) * 10 + (k % 7))
            .sum();
        prop_assert_eq!(
            out,
            EvalValue::Tuple(vec![
                EvalValue::Int(expected_sum),
                EvalValue::Int(expected_sum),
                EvalValue::Bool(true),
            ])
        );
    }
}
