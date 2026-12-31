//! Gate 3 Reproducible Systems, Incremental Compiler, & Verified Semantic Zoom Runner
//! (`qme-harness gate3`).
//!
//! Enforces ALL frozen thresholds in `benchmarks/frozen/benchmark_targets.toml` across 4 real,
//! fail-closed measurement steps (ZERO fabricated numbers):
//!
//! 1. **Frozen Manifest & Spec Integrity:** Verifies `specs/SHA256SUMS` via
//!    [`crate::governance::verify_frozen_specs_sha256`] before measuring anything.
//! 2. **Incremental Compiler & `InfoTree` Stability (`qme-salsa`):** Loads
//!    `examples/async_channel_l3.qme` plus a scaled 50-module workspace into
//!    [`qme_salsa::QmeSalsaDb`], measures warm single-definition edit latency (ms), and
//!    verifies `0` spurious recomputations / widget reloads on comment-only and
//!    unrelated-definition edits.
//! 3. **Systems Runtime, 1-Shot Handler Resume, & `0 B` Grade-0 Binary Overhead:**
//!    - Compiles the **complete, unmodified** `examples/async_channel_l3.qme` (L0 + L1 + L2) with
//!      vs. without `obs { #probe(...); }` via `qme_core::codegen_rust::emit_rust_binary_source` +
//!      `rustc -C opt-level=3 -C target-cpu=native`, asserting exact SHA-256 equality and `0 B`
//!      `.text` section byte difference.
//!    - Runs steady-state in-process multi-iteration (`5` consecutive batches of `150` loops after
//!      full-size warmup, `N = 100_000` heap-reused) paired 5-trial ABBA native `-O3` runtime
//!      benchmarks comparing compiled `.qme` against an equivalent hand-written safe Rust baseline
//!      with exact checksum parity.
//!    - Compiles and runs the **real `.qme` `examples/effect_handler_bench.qme`**
//!      (`run_effect_bench(10_000_000)`) via `emit_rust_binary_source` -> `rustc -O3`, measuring
//!      genuine compiled `.qme` `provide`/`perform` `ns / resume` (`<= 15 ns`).
//! 4. **Verified Semantic Zoom Audit (`examples/async_channel_l3.qme`):**
//!    - Parses & checks `examples/async_channel_l3.qme` via `qme_core::lang::check_source`.
//!    - Verifies `L0_LOC / L3_LOC >= zoom_compression_ratio_min` (`10.0x`), `100%` explicit
//!      liveness badge coverage, zero `TI`-under-`LIVE` divergence laundering, WET closure,
//!      `L0 <= L1` badge `>= TS`, composite `AsyncChannelFullChain` badge == `LIVE`, and
//!      real Tier-1 SMT discharge (`smt_discharged > 0`).
//!
//! Emits a structured [`GateMetrics`] JSON receipt, optionally appends it to a JSONL log
//! (`--record-jsonl <path>`), optionally writes/refreshes a Markdown scorecard (`--scorecard <path>`),
//! and exits `0` ONLY when every frozen threshold passes.

use crate::governance::verify_frozen_specs_sha256;
use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_binary_source};
use qme_core::lang::ast::Item;
use qme_core::lang::{check_source, parse_program};
use qme_core::zoom::{LivenessBadge, ZoomEdge, verify_zoom_chain};
use qme_salsa::QmeSalsaDb;
use serde::{Deserialize, Serialize};
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::hint::black_box;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};
use toml::Value as TomlValue;

const L0_START_MARKER: &str = "// === LAYER L0 START ===";
const L0_END_MARKER: &str = "// === LAYER L0 END ===";
const L3_START_MARKER: &str = "// === LAYER L3 START ===";
const L3_END_MARKER: &str = "// === LAYER L3 END ===";
const SCALED_MODULES_COUNT: usize = 50;

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

/// Parsed frozen Gate 3 thresholds from `benchmarks/frozen/benchmark_targets.toml`.
#[derive(Debug, Clone, PartialEq)]
pub struct Gate3Config {
    // [gate3_incremental_compiler]
    pub incremental_check_latency_ms_max: f64,
    pub prototype_loc_scale: u64,
    pub spurious_widget_reloads_max: u64,
    // [gate3_systems_runtime]
    pub runtime_vs_rust_ratio_max: f64,
    pub oneshot_handler_resume_ns_max: f64,
    pub grade0_binary_overhead_bytes_max: u64,
    // [gate3_semantic_zoom]
    pub zoom_compression_ratio_min: f64,
    pub explicit_liveness_badge_coverage_min: f64,
    pub require_wet_closure: bool,
    pub forbid_ti_under_live_laundering: bool,
    pub m3_channel_l0_to_l1_min_badge: LivenessBadge,
    pub m3_channel_composite_badge: LivenessBadge,
}

/// CLI options for `qme-harness gate3`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Gate3Options {
    pub record_jsonl: Option<PathBuf>,
    pub label: Option<String>,
    pub decision: Option<String>,
    pub scorecard: Option<PathBuf>,
}

/// Structured JSONL receipt emitted for every Gate 3 benchmark run.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct GateMetrics {
    pub timestamp_utc: String,
    pub timestamp_unix_secs: u64,
    pub git_commit: String,
    pub label: String,
    pub decision: String,
    pub passed: bool,
    pub profile: String,
    pub frozen_specs_verified: usize,
    pub workspace_loc_measured: usize,
    pub prototype_loc_scale_target: u64,
    pub incremental_check_latency_ms: f64,
    pub incremental_check_latency_ms_max: f64,
    pub channel_edit_latency_ms: f64,
    pub comment_edit_latency_ms: f64,
    pub spurious_widget_reloads: u64,
    pub spurious_widget_reloads_max: u64,
    pub runtime_benchmark_name: String,
    pub runtime_qme_ms: f64,
    pub runtime_rust_ms: f64,
    pub runtime_vs_rust_ratio: f64,
    pub runtime_vs_rust_ratio_max: f64,
    pub oneshot_handler_resume_ns: f64,
    pub oneshot_handler_resume_ns_max: f64,
    pub grade0_binary_overhead_bytes: u64,
    pub grade0_binary_overhead_bytes_max: u64,
    pub grade0_sha256_equal: bool,
    pub grade0_erased_stmts: usize,
    pub l0_loc: usize,
    pub l3_loc: usize,
    pub zoom_compression_ratio: f64,
    pub zoom_compression_ratio_min: f64,
    pub explicit_liveness_badge_coverage: f64,
    pub explicit_liveness_badge_coverage_min: f64,
    pub l0_to_l1_badge: String,
    pub composite_badge: String,
    pub smt_discharged: usize,
    pub wet_closure_verified: bool,
    pub ti_laundering_blocked: bool,
    pub total_elapsed_secs: f64,
    pub failures: Vec<String>,
}

/// Raw measurements collected across Steps 1–4 before threshold evaluation.
#[derive(Debug, Clone, PartialEq)]
pub struct Gate3Measurements {
    pub frozen_specs_verified: usize,
    pub workspace_loc_measured: usize,
    pub incremental_check_latency_ms: f64,
    pub channel_edit_latency_ms: f64,
    pub comment_edit_latency_ms: f64,
    pub spurious_widget_reloads: u64,
    pub runtime_benchmark_name: String,
    pub runtime_qme_ms: f64,
    pub runtime_rust_ms: f64,
    pub runtime_vs_rust_ratio: f64,
    pub oneshot_handler_resume_ns: f64,
    pub grade0_binary_overhead_bytes: u64,
    pub grade0_sha256_equal: bool,
    pub grade0_erased_stmts: usize,
    pub l0_loc: usize,
    pub l3_loc: usize,
    pub zoom_compression_ratio: f64,
    pub explicit_liveness_badge_coverage: f64,
    pub l0_to_l1_badge: LivenessBadge,
    pub composite_badge: LivenessBadge,
    pub smt_discharged: usize,
    pub wet_closure_verified: bool,
    pub ti_laundering_blocked: bool,
}

/// Loads and validates all Gate 3 tables from `benchmarks/frozen/benchmark_targets.toml`.
pub fn load_gate3_config(repo_root: &Path) -> Result<Gate3Config, String> {
    let path = repo_root.join("benchmarks/frozen/benchmark_targets.toml");
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    parse_gate3_config_toml(&raw)
}

/// Parses `[gate3_incremental_compiler]`, `[gate3_systems_runtime]`, and `[gate3_semantic_zoom]`
/// from `benchmark_targets.toml` (fail-closed on any missing or invalid field).
pub fn parse_gate3_config_toml(raw: &str) -> Result<Gate3Config, String> {
    let val: TomlValue = toml::from_str(raw)
        .map_err(|e| format!("invalid TOML in benchmark_targets.toml: {e}"))?;

    let inc = val
        .get("gate3_incremental_compiler")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| {
            "benchmark_targets.toml missing `[gate3_incremental_compiler]` table".to_string()
        })?;
    let incremental_check_latency_ms_max = parse_positive_f64(
        inc.get("incremental_check_latency_ms_max"),
        "`[gate3_incremental_compiler].incremental_check_latency_ms_max`",
    )?;
    let prototype_loc_scale = parse_positive_u64(
        inc.get("prototype_loc_scale"),
        "`[gate3_incremental_compiler].prototype_loc_scale`",
    )?;
    let spurious_widget_reloads_max = parse_non_neg_u64(
        inc.get("spurious_widget_reloads_max"),
        "`[gate3_incremental_compiler].spurious_widget_reloads_max`",
    )?;

    let sys = val
        .get("gate3_systems_runtime")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| {
            "benchmark_targets.toml missing `[gate3_systems_runtime]` table".to_string()
        })?;
    let runtime_vs_rust_ratio_max = parse_positive_f64(
        sys.get("runtime_vs_rust_ratio_max"),
        "`[gate3_systems_runtime].runtime_vs_rust_ratio_max`",
    )?;
    let oneshot_handler_resume_ns_max = parse_positive_f64(
        sys.get("oneshot_handler_resume_ns_max"),
        "`[gate3_systems_runtime].oneshot_handler_resume_ns_max`",
    )?;
    let grade0_binary_overhead_bytes_max = parse_non_neg_u64(
        sys.get("grade0_binary_overhead_bytes_max"),
        "`[gate3_systems_runtime].grade0_binary_overhead_bytes_max`",
    )?;

    let zoom = val
        .get("gate3_semantic_zoom")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| {
            "benchmark_targets.toml missing `[gate3_semantic_zoom]` table".to_string()
        })?;
    let zoom_compression_ratio_min = parse_positive_f64(
        zoom.get("zoom_compression_ratio_min"),
        "`[gate3_semantic_zoom].zoom_compression_ratio_min`",
    )?;
    let explicit_liveness_badge_coverage_min = parse_unit_interval_f64(
        zoom.get("explicit_liveness_badge_coverage_min"),
        "`[gate3_semantic_zoom].explicit_liveness_badge_coverage_min`",
    )?;
    let require_wet_closure = parse_bool(
        zoom.get("require_wet_closure"),
        "`[gate3_semantic_zoom].require_wet_closure`",
    )?;
    let forbid_ti_under_live_laundering = parse_bool(
        zoom.get("forbid_ti_under_live_laundering"),
        "`[gate3_semantic_zoom].forbid_ti_under_live_laundering`",
    )?;
    let m3_channel_l0_to_l1_min_badge = parse_badge_field(
        zoom.get("m3_channel_l0_to_l1_min_badge"),
        "`[gate3_semantic_zoom].m3_channel_l0_to_l1_min_badge`",
    )?;
    let m3_channel_composite_badge = parse_badge_field(
        zoom.get("m3_channel_composite_badge"),
        "`[gate3_semantic_zoom].m3_channel_composite_badge`",
    )?;

    Ok(Gate3Config {
        incremental_check_latency_ms_max,
        prototype_loc_scale,
        spurious_widget_reloads_max,
        runtime_vs_rust_ratio_max,
        oneshot_handler_resume_ns_max,
        grade0_binary_overhead_bytes_max,
        zoom_compression_ratio_min,
        explicit_liveness_badge_coverage_min,
        require_wet_closure,
        forbid_ti_under_live_laundering,
        m3_channel_l0_to_l1_min_badge,
        m3_channel_composite_badge,
    })
}

fn parse_positive_f64(val: Option<&TomlValue>, field: &str) -> Result<f64, String> {
    let n = match val {
        Some(TomlValue::Float(f)) => *f,
        Some(TomlValue::Integer(i)) => *i as f64,
        _ => return Err(format!("{field} must be a positive number")),
    };
    if !n.is_finite() || n <= 0.0 {
        return Err(format!("{field} must be finite and > 0 (got {n})"));
    }
    Ok(n)
}

fn parse_unit_interval_f64(val: Option<&TomlValue>, field: &str) -> Result<f64, String> {
    let n = parse_positive_f64(val, field)?;
    if n > 1.0 {
        return Err(format!("{field} must be <= 1.0 (got {n})"));
    }
    Ok(n)
}

fn parse_positive_u64(val: Option<&TomlValue>, field: &str) -> Result<u64, String> {
    val.and_then(TomlValue::as_integer)
        .and_then(|v| u64::try_from(v).ok())
        .filter(|&v| v > 0)
        .ok_or_else(|| format!("{field} must be a positive integer"))
}

fn parse_non_neg_u64(val: Option<&TomlValue>, field: &str) -> Result<u64, String> {
    val.and_then(TomlValue::as_integer)
        .and_then(|v| u64::try_from(v).ok())
        .ok_or_else(|| format!("{field} must be a non-negative integer"))
}

fn parse_bool(val: Option<&TomlValue>, field: &str) -> Result<bool, String> {
    val.and_then(TomlValue::as_bool)
        .ok_or_else(|| format!("{field} must be a boolean"))
}

fn parse_badge_field(val: Option<&TomlValue>, field: &str) -> Result<LivenessBadge, String> {
    let s = val
        .and_then(TomlValue::as_str)
        .ok_or_else(|| format!("{field} must be a string (`TI`, `TS`, or `LIVE`)"))?;
    match s.trim() {
        "TI" => Ok(LivenessBadge::Ti),
        "TS" => Ok(LivenessBadge::Ts),
        "LIVE" => Ok(LivenessBadge::Live),
        other => Err(format!(
            "{field} must be one of `TI`, `TS`, or `LIVE` (got `{other}`)"
        )),
    }
}

/// Evaluates all frozen Gate 3 thresholds against real measurements and returns every violation.
pub fn evaluate_gate3_thresholds(
    config: &Gate3Config,
    m: &Gate3Measurements,
) -> Vec<String> {
    let mut failures = Vec::new();

    if m.frozen_specs_verified < 5 {
        failures.push(format!(
            "frozen specs verification count {} < 5",
            m.frozen_specs_verified
        ));
    }
    if m.incremental_check_latency_ms > config.incremental_check_latency_ms_max {
        failures.push(format!(
            "incremental_check_latency_ms {:.2}ms > max {:.2}ms",
            m.incremental_check_latency_ms, config.incremental_check_latency_ms_max
        ));
    }
    if m.spurious_widget_reloads > config.spurious_widget_reloads_max {
        failures.push(format!(
            "spurious_widget_reloads {} > max {}",
            m.spurious_widget_reloads, config.spurious_widget_reloads_max
        ));
    }
    if !m.runtime_vs_rust_ratio.is_finite() || m.runtime_vs_rust_ratio <= 0.0 {
        failures.push(format!(
            "runtime_vs_rust_ratio {:.4} is invalid (non-finite or <= 0)",
            m.runtime_vs_rust_ratio
        ));
    } else if m.runtime_vs_rust_ratio > config.runtime_vs_rust_ratio_max {
        failures.push(format!(
            "runtime_vs_rust_ratio {:.3}x > max {:.3}x ({})",
            m.runtime_vs_rust_ratio, config.runtime_vs_rust_ratio_max, m.runtime_benchmark_name
        ));
    }
    if !m.oneshot_handler_resume_ns.is_finite() || m.oneshot_handler_resume_ns <= 0.0 {
        failures.push(format!(
            "oneshot_handler_resume_ns {:.3}ns is invalid (refusing vacuous/0ns timing)",
            m.oneshot_handler_resume_ns
        ));
    } else if m.oneshot_handler_resume_ns > config.oneshot_handler_resume_ns_max {
        failures.push(format!(
            "oneshot_handler_resume_ns {:.2}ns > max {:.2}ns",
            m.oneshot_handler_resume_ns, config.oneshot_handler_resume_ns_max
        ));
    }
    if !m.grade0_sha256_equal {
        failures.push("Grade-0 erasure SHA-256 mismatch between with-obs and stripped-obs".to_string());
    }
    if m.grade0_erased_stmts == 0 {
        failures.push("Grade-0 erasure erased 0 statements (refusing vacuous check)".to_string());
    }
    if m.grade0_binary_overhead_bytes > config.grade0_binary_overhead_bytes_max {
        failures.push(format!(
            "grade0_binary_overhead_bytes {} B > max {} B",
            m.grade0_binary_overhead_bytes, config.grade0_binary_overhead_bytes_max
        ));
    }
    if m.zoom_compression_ratio < config.zoom_compression_ratio_min {
        failures.push(format!(
            "zoom_compression_ratio {:.2}x ({} / {} LOC) < min {:.2}x",
            m.zoom_compression_ratio, m.l0_loc, m.l3_loc, config.zoom_compression_ratio_min
        ));
    }
    if m.explicit_liveness_badge_coverage < config.explicit_liveness_badge_coverage_min {
        failures.push(format!(
            "explicit_liveness_badge_coverage {:.2} < min {:.2}",
            m.explicit_liveness_badge_coverage, config.explicit_liveness_badge_coverage_min
        ));
    }
    if config.require_wet_closure && !m.wet_closure_verified {
        failures.push("WET closure verification failed on async_channel_l3.qme".to_string());
    }
    if config.forbid_ti_under_live_laundering && !m.ti_laundering_blocked {
        failures.push("TI-under-LIVE divergence laundering safeguard failed".to_string());
    }
    if m.l0_to_l1_badge < config.m3_channel_l0_to_l1_min_badge {
        failures.push(format!(
            "ChannelL0ToL1 badge `{}` < required `{}`",
            m.l0_to_l1_badge, config.m3_channel_l0_to_l1_min_badge
        ));
    }
    if m.composite_badge != config.m3_channel_composite_badge {
        failures.push(format!(
            "AsyncChannelFullChain composite badge `{}` != required `{}`",
            m.composite_badge, config.m3_channel_composite_badge
        ));
    }
    if m.smt_discharged == 0 {
        failures.push("smt_discharged == 0 on async_channel_l3.qme (expected > 0)".to_string());
    }

    failures
}

/// Runs Gate 3 end-to-end and returns process exit code (`0` ONLY when ALL frozen thresholds pass).
pub fn run_gate3(repo_root: &Path, opts: &Gate3Options) -> u8 {
    match run_gate3_inner(repo_root, opts) {
        Ok(metrics) => {
            if metrics.passed {
                0
            } else {
                1
            }
        }
        Err(err) => {
            eprintln!("========================================================================");
            eprintln!("GATE 3: FAIL — {err}");
            eprintln!("========================================================================");
            1
        }
    }
}

/// Executes Gate 3 end-to-end and returns the structured [`GateMetrics`] receipt.
pub fn run_gate3_inner(repo_root: &Path, opts: &Gate3Options) -> Result<GateMetrics, String> {
    let total_start = Instant::now();

    if let Some(dec) = &opts.decision
        && dec != "KEEP"
        && dec != "DISCARD"
    {
        return Err(format!(
            "invalid `--decision` value `{dec}` (expected `KEEP` or `DISCARD`)"
        ));
    }

    println!("========================================================================");
    println!("  Core-QME Gate 3: Systems Runtime, Incremental Latency & Semantic Zoom");
    println!("========================================================================");

    // Step 1: Frozen Manifest & Spec Integrity + Frozen Threshold Parsing
    let verified_frozen_files = verify_frozen_specs_sha256(repo_root)?;
    let config = load_gate3_config(repo_root)?;
    println!(
        "[Step 1/4] Frozen Integrity   : PASS ({}/{} files verified against specs/SHA256SUMS)",
        verified_frozen_files.len(),
        verified_frozen_files.len()
    );
    println!(
        "           Frozen Targets     : incr<={:.0}ms (scale={} LOC, spurious<={}) | runtime<={:.2}x | 1-shot<={:.0}ns | grade0<={}B | zoom>={:.1}x ({}->{})",
        config.incremental_check_latency_ms_max,
        config.prototype_loc_scale,
        config.spurious_widget_reloads_max,
        config.runtime_vs_rust_ratio_max,
        config.oneshot_handler_resume_ns_max,
        config.grade0_binary_overhead_bytes_max,
        config.zoom_compression_ratio_min,
        config.m3_channel_l0_to_l1_min_badge,
        config.m3_channel_composite_badge
    );

    let channel_path = repo_root.join("examples/async_channel_l3.qme");
    let channel_src = fs::read_to_string(&channel_path)
        .map_err(|e| format!("failed to read `{}`: {e}", channel_path.display()))?;
    let sieve_path = repo_root.join("examples/sieve_of_eratosthenes.qme");
    let sieve_src = fs::read_to_string(&sieve_path)
        .map_err(|e| format!("failed to read `{}`: {e}", sieve_path.display()))?;
    let effect_bench_path = repo_root.join("examples/effect_handler_bench.qme");
    let effect_bench_src = fs::read_to_string(&effect_bench_path)
        .map_err(|e| format!("failed to read `{}`: {e}", effect_bench_path.display()))?;

    // Step 2: Incremental Compiler & InfoTree Stability (`qme-salsa`)
    let inc_meas = measure_incremental_compiler(&channel_src, config.prototype_loc_scale)?;
    println!(
        "[Step 2/4] Incremental Salsa  : {} LOC ({} modules, {} cross-mod edges) | root-body-edit={:.2}ms | channel-edit={:.2}ms | comment-edit={:.2}ms | spurious_reloads={}",
        inc_meas.workspace_loc_measured,
        SCALED_MODULES_COUNT + 1,
        inc_meas.cross_module_edges,
        inc_meas.incremental_check_latency_ms,
        inc_meas.channel_edit_latency_ms,
        inc_meas.comment_edit_latency_ms,
        inc_meas.spurious_widget_reloads
    );

    // Step 3: Systems Runtime, 1-Shot Handler Resume, & 0 B Grade-0 Binary Overhead
    let sys_meas = measure_systems_runtime(&channel_src, &sieve_src, &effect_bench_src)?;
    println!(
        "[Step 3/4] Systems & Grade-0  : {} -> qme={:.2}ms vs rust={:.2}ms (ratio={:.3}x) | 1-shot={:.2}ns/resume (direct={:.2}ns, cap-passed={:.2}ns) | grade0_overhead={}B (sha256_equal={}, erased={}, L0+L1+L2 live)",
        sys_meas.runtime_benchmark_name,
        sys_meas.runtime_qme_ms,
        sys_meas.runtime_rust_ms,
        sys_meas.runtime_vs_rust_ratio,
        sys_meas.oneshot_handler_resume_ns,
        sys_meas.oneshot_direct_resume_ns,
        sys_meas.oneshot_passed_resume_ns,
        sys_meas.grade0_binary_overhead_bytes,
        sys_meas.grade0_sha256_equal,
        sys_meas.grade0_erased_stmts
    );

    // Step 4: Verified Semantic Zoom Audit (`examples/async_channel_l3.qme`)
    let zoom_meas = measure_semantic_zoom(&channel_src)?;
    println!(
        "[Step 4/4] Semantic Zoom      : L0={} LOC / L3={} LOC = {:.2}x | badge_coverage={:.0}% | L0<=L1={} | composite={} | smt_discharged={} | WET={} | no_TI_launder={}",
        zoom_meas.l0_loc,
        zoom_meas.l3_loc,
        zoom_meas.zoom_compression_ratio,
        zoom_meas.explicit_liveness_badge_coverage * 100.0,
        zoom_meas.l0_to_l1_badge,
        zoom_meas.composite_badge,
        zoom_meas.smt_discharged,
        zoom_meas.wet_closure_verified,
        zoom_meas.ti_laundering_blocked
    );

    let measurements = Gate3Measurements {
        frozen_specs_verified: verified_frozen_files.len(),
        workspace_loc_measured: inc_meas.workspace_loc_measured,
        incremental_check_latency_ms: inc_meas.incremental_check_latency_ms,
        channel_edit_latency_ms: inc_meas.channel_edit_latency_ms,
        comment_edit_latency_ms: inc_meas.comment_edit_latency_ms,
        spurious_widget_reloads: inc_meas.spurious_widget_reloads,
        runtime_benchmark_name: sys_meas.runtime_benchmark_name,
        runtime_qme_ms: sys_meas.runtime_qme_ms,
        runtime_rust_ms: sys_meas.runtime_rust_ms,
        runtime_vs_rust_ratio: sys_meas.runtime_vs_rust_ratio,
        oneshot_handler_resume_ns: sys_meas.oneshot_handler_resume_ns,
        grade0_binary_overhead_bytes: sys_meas.grade0_binary_overhead_bytes,
        grade0_sha256_equal: sys_meas.grade0_sha256_equal,
        grade0_erased_stmts: sys_meas.grade0_erased_stmts,
        l0_loc: zoom_meas.l0_loc,
        l3_loc: zoom_meas.l3_loc,
        zoom_compression_ratio: zoom_meas.zoom_compression_ratio,
        explicit_liveness_badge_coverage: zoom_meas.explicit_liveness_badge_coverage,
        l0_to_l1_badge: zoom_meas.l0_to_l1_badge,
        composite_badge: zoom_meas.composite_badge,
        smt_discharged: zoom_meas.smt_discharged,
        wet_closure_verified: zoom_meas.wet_closure_verified,
        ti_laundering_blocked: zoom_meas.ti_laundering_blocked,
    };

    let failures = evaluate_gate3_thresholds(&config, &measurements);
    let passed = failures.is_empty();

    let decision = match opts.decision.as_deref() {
        Some("KEEP") if !passed => {
            return Err(format!(
                "refusing `--decision KEEP` because Gate 3 failed ({} threshold violation(s): {})",
                failures.len(),
                failures.join("; ")
            ));
        }
        Some(explicit) => explicit.to_string(),
        None => {
            if passed {
                "KEEP".to_string()
            } else {
                "DISCARD".to_string()
            }
        }
    };

    let unix_secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    let timestamp_utc = format_unix_secs_rfc3339(unix_secs);
    let git_commit = read_git_short_sha(repo_root);
    let label = opts
        .label
        .clone()
        .unwrap_or_else(|| "gate3-m3".to_string());
    let profile = if cfg!(debug_assertions) {
        "debug".to_string()
    } else {
        "release".to_string()
    };

    let metrics = GateMetrics {
        timestamp_utc,
        timestamp_unix_secs: unix_secs,
        git_commit,
        label,
        decision,
        passed,
        profile,
        frozen_specs_verified: measurements.frozen_specs_verified,
        workspace_loc_measured: measurements.workspace_loc_measured,
        prototype_loc_scale_target: config.prototype_loc_scale,
        incremental_check_latency_ms: round_f64(measurements.incremental_check_latency_ms, 3),
        incremental_check_latency_ms_max: config.incremental_check_latency_ms_max,
        channel_edit_latency_ms: round_f64(measurements.channel_edit_latency_ms, 3),
        comment_edit_latency_ms: round_f64(measurements.comment_edit_latency_ms, 3),
        spurious_widget_reloads: measurements.spurious_widget_reloads,
        spurious_widget_reloads_max: config.spurious_widget_reloads_max,
        runtime_benchmark_name: measurements.runtime_benchmark_name,
        runtime_qme_ms: round_f64(measurements.runtime_qme_ms, 3),
        runtime_rust_ms: round_f64(measurements.runtime_rust_ms, 3),
        runtime_vs_rust_ratio: round_f64(measurements.runtime_vs_rust_ratio, 4),
        runtime_vs_rust_ratio_max: config.runtime_vs_rust_ratio_max,
        oneshot_handler_resume_ns: round_f64(measurements.oneshot_handler_resume_ns, 3),
        oneshot_handler_resume_ns_max: config.oneshot_handler_resume_ns_max,
        grade0_binary_overhead_bytes: measurements.grade0_binary_overhead_bytes,
        grade0_binary_overhead_bytes_max: config.grade0_binary_overhead_bytes_max,
        grade0_sha256_equal: measurements.grade0_sha256_equal,
        grade0_erased_stmts: measurements.grade0_erased_stmts,
        l0_loc: measurements.l0_loc,
        l3_loc: measurements.l3_loc,
        zoom_compression_ratio: round_f64(measurements.zoom_compression_ratio, 2),
        zoom_compression_ratio_min: config.zoom_compression_ratio_min,
        explicit_liveness_badge_coverage: round_f64(
            measurements.explicit_liveness_badge_coverage,
            4,
        ),
        explicit_liveness_badge_coverage_min: config.explicit_liveness_badge_coverage_min,
        l0_to_l1_badge: measurements.l0_to_l1_badge.to_string(),
        composite_badge: measurements.composite_badge.to_string(),
        smt_discharged: measurements.smt_discharged,
        wet_closure_verified: measurements.wet_closure_verified,
        ti_laundering_blocked: measurements.ti_laundering_blocked,
        total_elapsed_secs: round_f64(total_start.elapsed().as_secs_f64(), 3),
        failures: failures.clone(),
    };

    let json_line = serde_json::to_string(&metrics)
        .map_err(|e| format!("failed to serialize GateMetrics receipt: {e}"))?;

    if let Some(jsonl_path) = &opts.record_jsonl {
        append_jsonl_receipt(jsonl_path, &json_line)?;
        println!("Receipt Appended   : {}", jsonl_path.display());
    }

    if let Some(scorecard_path) = &opts.scorecard {
        let rows = if let Some(jsonl_path) = &opts.record_jsonl {
            load_jsonl_receipts(jsonl_path)?
        } else {
            vec![metrics.clone()]
        };
        write_markdown_scorecard(scorecard_path, &config, &rows)?;
        println!(
            "Scorecard Updated  : {} ({} run(s))",
            scorecard_path.display(),
            rows.len()
        );
    }

    println!("GateMetrics JSON   : {json_line}");
    println!("========================================================================");
    if passed {
        println!(
            "GATE 3: PASS [{}] — incr={:.2}ms (0 spurious) | runtime={:.3}x | 1-shot={:.2}ns | grade0={}B | zoom={:.2}x ({}) ({:.2}s)",
            metrics.decision,
            metrics.incremental_check_latency_ms,
            metrics.runtime_vs_rust_ratio,
            metrics.oneshot_handler_resume_ns,
            metrics.grade0_binary_overhead_bytes,
            metrics.zoom_compression_ratio,
            metrics.composite_badge,
            metrics.total_elapsed_secs
        );
        println!("========================================================================");
    } else {
        eprintln!("========================================================================");
        eprintln!(
            "GATE 3: FAIL [{}] — {} frozen threshold violation(s):",
            metrics.decision,
            failures.len()
        );
        for f in &failures {
            eprintln!("  - {f}");
        }
        eprintln!("========================================================================");
    }

    Ok(metrics)
}

// ============================================================================
// Step 2: Incremental Compiler & InfoTree Stability (`qme-salsa`)
// ============================================================================

struct IncrementalMeasurements {
    workspace_loc_measured: usize,
    cross_module_edges: usize,
    incremental_check_latency_ms: f64,
    channel_edit_latency_ms: f64,
    comment_edit_latency_ms: f64,
    spurious_widget_reloads: u64,
}

fn generate_scaled_module(
    mod_idx: usize,
    fns_per_module: usize,
    tweak_fn: Option<(usize, i64)>,
) -> String {
    let mut out = String::with_capacity(fns_per_module * 280);
    if mod_idx > 0 {
        let prev_idx = mod_idx - 1;
        let _ = writeln!(out, "// use pkg_{prev_idx:02}.qme");
    }
    for f in 0..fns_per_module {
        let salt: i64 = match tweak_fn {
            Some((target, v)) if target == f => v,
            _ => ((mod_idx * 31 + f * 17) % 97 + 1) as i64,
        };
        if f == 0 && mod_idx > 0 {
            let prev_idx = mod_idx - 1;
            // 1 `// use` line + 9 lines here = 10 LOC for `f == 0`, wiring a live cross-module call.
            let _ = writeln!(out, "fn m{mod_idx:02}_f{f:04}(x: Int, y: Int) -> Int {{");
            let _ = writeln!(out, "  let mut acc: Int = m{prev_idx:02}_f0000(x, y) + {salt};");
            let _ = writeln!(out, "  let mut buf: unique Array<Int, 4> = Array::fill(4, y);");
            let _ = writeln!(out, "  for i in 0..4 {{");
            let _ = writeln!(out, "    buf = buf.set_inplace(i, buf[i] + acc);");
            let _ = writeln!(out, "  }}");
            let _ = writeln!(out, "  obs {{ #probe(acc, buf); }}");
            let _ = writeln!(out, "  return acc + buf[0];");
            let _ = writeln!(out, "}}");
        } else {
            let _ = writeln!(out, "fn m{mod_idx:02}_f{f:04}(x: Int, y: Int) -> Int {{");
            let _ = writeln!(out, "  let mut acc: Int = x + {salt};");
            let _ = writeln!(out, "  let mut buf: unique Array<Int, 4> = Array::fill(4, y);");
            let _ = writeln!(out, "  for i in 0..4 {{");
            let _ = writeln!(out, "    buf = buf.set_inplace(i, buf[i] + acc);");
            let _ = writeln!(out, "    acc = acc + i;");
            let _ = writeln!(out, "  }}");
            let _ = writeln!(out, "  obs {{ #probe(acc, buf); }}");
            let _ = writeln!(out, "  return acc + buf[0];");
            let _ = writeln!(out, "}}");
        }
    }
    out
}

fn total_check_recomputes(db: &QmeSalsaDb, modules: &[String]) -> u64 {
    let stats = db.stats();
    modules
        .iter()
        .map(|m| stats.total_check_count_for_module(m))
        .sum()
}

fn total_infotree_recomputes(db: &QmeSalsaDb, modules: &[String]) -> u64 {
    let stats = db.stats();
    modules
        .iter()
        .map(|m| stats.total_infotree_count_for_module(m))
        .sum()
}

fn check_all_salsa_modules(db: &QmeSalsaDb, modules: &[String]) -> Result<usize, String> {
    let mut total_defs = 0usize;
    for m in modules {
        let rep = db
            .check_module_arc(m)
            .ok_or_else(|| format!("qme-salsa missing module `{m}`"))?;
        if !rep.is_ok() {
            return Err(format!(
                "qme-salsa reported {} diagnostic(s) in `{m}`: {:?}",
                rep.diagnostics.len(),
                rep.diagnostics
            ));
        }
        let tree = db
            .module_info_tree_arc(m)
            .ok_or_else(|| format!("qme-salsa missing InfoTree for `{m}`"))?;
        total_defs += tree.definition_order.len();
    }
    Ok(black_box(total_defs))
}

fn measure_incremental_compiler(
    channel_src: &str,
    prototype_loc_scale: u64,
) -> Result<IncrementalMeasurements, String> {
    // In release mode, construct the full `prototype_loc_scale` (100,000 LOC = 50 x 200 x 10 LOC)
    // with 49 real cross-module `// use pkg_XX.qme` import edges (`pkg_00.qme -> ... -> pkg_49.qme`)
    // plus `examples/async_channel_l3.qme`. In debug tests, use a fast 50-module chained workspace
    // (3,000 LOC + channel) exercising the exact same 2-tier `ModuleInterface` early-cutoff graph.
    let fns_per_module: usize = if cfg!(debug_assertions) {
        6
    } else {
        let target_fns = (prototype_loc_scale as usize).div_ceil(10);
        target_fns.div_ceil(SCALED_MODULES_COUNT).max(1)
    };
    let trials: usize = if cfg!(debug_assertions) { 2 } else { 3 };

    let channel_mod = "examples/async_channel_l3.qme".to_string();
    let mut modules = Vec::with_capacity(SCALED_MODULES_COUNT + 1);
    modules.push(channel_mod.clone());
    for i in 0..SCALED_MODULES_COUNT {
        modules.push(format!("pkg_{i:02}.qme"));
    }

    let mut db = QmeSalsaDb::new();
    let mut workspace_loc_measured = channel_src.lines().count();
    db.set_module_source(&channel_mod, channel_src.to_string());
    for i in 0..SCALED_MODULES_COUNT {
        let src = generate_scaled_module(i, fns_per_module, None);
        workspace_loc_measured += src.lines().count();
        db.set_module_source(&modules[i + 1], src);
    }

    // Verify all 49 real cross-module import edges are registered in `QmeSalsaDb`.
    let cross_module_edges: usize = modules[1..]
        .iter()
        .map(|m| db.module_imports(m).len())
        .sum();
    if cross_module_edges != SCALED_MODULES_COUNT - 1 {
        return Err(format!(
            "expected {} cross-module import edges in Step 2 chain, found {cross_module_edges}",
            SCALED_MODULES_COUNT - 1
        ));
    }
    if db.module_importers("pkg_00.qme") != vec!["pkg_01.qme".to_string()] {
        return Err("expected `pkg_01.qme` to import root module `pkg_00.qme`".to_string());
    }

    // Cold full check + InfoTree materialization across all 51 modules.
    let _ = check_all_salsa_modules(&db, &modules)?;

    let mut spurious_widget_reloads = 0u64;

    // 1. Warm upstream root body-only edit on `pkg_00.qme::m00_f0000` (transitively imported by all
    //    49 downstream packages `pkg_01.qme..pkg_49.qme`): 2-tier `ModuleInterface` SHA-256 early
    //    cutoff MUST prevent any downstream cascade (exact 1 def recomputed, 0 spurious reloads!).
    let root_iface_before = db
        .module_interface_hash("pkg_00.qme")
        .ok_or_else(|| "missing ModuleInterface hash for `pkg_00.qme`".to_string())?;
    let mut root_edit_samples = Vec::with_capacity(trials);
    for t in 0..trials {
        let before_chk = total_check_recomputes(&db, &modules);
        let before_it = total_infotree_recomputes(&db, &modules);
        let edited = generate_scaled_module(0, fns_per_module, Some((0, 700 + t as i64)));

        let start = Instant::now();
        db.set_module_source(&modules[1], edited);
        let _ = check_all_salsa_modules(&db, &modules)?;
        root_edit_samples.push(start.elapsed().as_secs_f64() * 1000.0);

        let root_iface_after = db
            .module_interface_hash("pkg_00.qme")
            .ok_or_else(|| "missing ModuleInterface hash for `pkg_00.qme` after edit".to_string())?;
        if root_iface_after != root_iface_before {
            return Err(
                "body-only edit to `pkg_00.qme::m00_f0000` unexpectedly changed ModuleInterface hash"
                    .to_string(),
            );
        }

        let d_chk = total_check_recomputes(&db, &modules).saturating_sub(before_chk);
        let d_it = total_infotree_recomputes(&db, &modules).saturating_sub(before_it);
        if d_chk != 1 {
            spurious_widget_reloads += d_chk.saturating_sub(1);
        }
        if d_it != 1 {
            spurious_widget_reloads += d_it.saturating_sub(1);
        }
    }

    // 2. Warm single-definition edit on `examples/async_channel_l3.qme` (`demo_async_channel_l3`).
    let needle = "channel_l0_run_batch(1, 10)";
    if !channel_src.contains(needle) {
        return Err(format!(
            "expected `{needle}` in examples/async_channel_l3.qme for incremental edit probe"
        ));
    }
    let mut channel_edit_samples = Vec::with_capacity(trials);
    for t in 0..trials {
        let before_chk = total_check_recomputes(&db, &modules);
        let before_it = total_infotree_recomputes(&db, &modules);
        let replacement = format!("channel_l0_run_batch(1, {})", 11 + t);
        let edited = channel_src.replacen(needle, &replacement, 1);

        let start = Instant::now();
        db.set_module_source(&channel_mod, edited);
        let _ = check_all_salsa_modules(&db, &modules)?;
        channel_edit_samples.push(start.elapsed().as_secs_f64() * 1000.0);

        let d_chk = total_check_recomputes(&db, &modules).saturating_sub(before_chk);
        let d_it = total_infotree_recomputes(&db, &modules).saturating_sub(before_it);
        // `demo_async_channel_l3` is a leaf driver with 0 callers: only 1 def should recompute.
        if d_chk != 1 {
            spurious_widget_reloads += d_chk.saturating_sub(1);
        }
        if d_it != 1 {
            spurious_widget_reloads += d_it.saturating_sub(1);
        }
    }

    // Restore original `async_channel_l3.qme` and test comment-only + line-shift edits on BOTH
    // `examples/async_channel_l3.qme` and `pkg_25.qme` (MUST trigger 0 recomputes & 0 reloads!).
    db.set_module_source(&channel_mod, channel_src.to_string());
    let _ = check_all_salsa_modules(&db, &modules)?;

    let mut comment_samples = Vec::with_capacity(trials * 2);
    let base_mid = generate_scaled_module(25, fns_per_module, None);
    for t in 0..trials {
        // Comment + line shift on `async_channel_l3.qme`
        let before_chk = total_check_recomputes(&db, &modules);
        let before_it = total_infotree_recomputes(&db, &modules);
        let commented_ch = format!("// Gate 3 comment-only edit {t}\n// Line shift probe\n\n{channel_src}");
        let start = Instant::now();
        db.set_module_source(&channel_mod, commented_ch);
        let _ = check_all_salsa_modules(&db, &modules)?;
        comment_samples.push(start.elapsed().as_secs_f64() * 1000.0);
        spurious_widget_reloads += total_check_recomputes(&db, &modules).saturating_sub(before_chk);
        spurious_widget_reloads += total_infotree_recomputes(&db, &modules).saturating_sub(before_it);

        // Comment + line shift on mid-chain `pkg_25.qme` (preserving its `// use pkg_24.qme` edge!)
        let before_chk2 = total_check_recomputes(&db, &modules);
        let before_it2 = total_infotree_recomputes(&db, &modules);
        let commented_pkg = format!("// Gate 3 comment-only edit {t}\n\n{base_mid}");
        let start2 = Instant::now();
        db.set_module_source(&modules[26], commented_pkg);
        let _ = check_all_salsa_modules(&db, &modules)?;
        comment_samples.push(start2.elapsed().as_secs_f64() * 1000.0);
        spurious_widget_reloads +=
            total_check_recomputes(&db, &modules).saturating_sub(before_chk2);
        spurious_widget_reloads +=
            total_infotree_recomputes(&db, &modules).saturating_sub(before_it2);
    }

    let root_edit_ms = median_f64(root_edit_samples);
    let channel_edit_ms = median_f64(channel_edit_samples);
    let comment_edit_ms = median_f64(comment_samples);
    let incremental_check_latency_ms = root_edit_ms.max(channel_edit_ms);

    Ok(IncrementalMeasurements {
        workspace_loc_measured,
        cross_module_edges,
        incremental_check_latency_ms,
        channel_edit_latency_ms: channel_edit_ms,
        comment_edit_latency_ms: comment_edit_ms,
        spurious_widget_reloads,
    })
}

// ============================================================================
// Step 3: Systems Runtime, 1-Shot Handler Resume, & 0 B Grade-0 Binary Overhead
// ============================================================================

struct SystemsMeasurements {
    runtime_benchmark_name: String,
    runtime_qme_ms: f64,
    runtime_rust_ms: f64,
    runtime_vs_rust_ratio: f64,
    oneshot_handler_resume_ns: f64,
    oneshot_direct_resume_ns: f64,
    oneshot_passed_resume_ns: f64,
    grade0_binary_overhead_bytes: u64,
    grade0_sha256_equal: bool,
    grade0_erased_stmts: usize,
}

fn unique_temp_dir(tag: &str) -> Result<PathBuf, String> {
    let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("qme_gate3_{tag}_{pid}_{seq}"));
    fs::create_dir_all(&dir)
        .map_err(|e| format!("failed to create temp dir `{}`: {e}", dir.display()))?;
    Ok(dir)
}

/// Code-layout variants applied identically to BOTH sides of the paired sieve benchmark.
///
/// On some x86-64 CPUs the sieve's hot loop (instruction-for-instruction identical in QME and
/// hand-written Rust) runs ~1.5x slower when it lands badly relative to 32/64-byte code
/// boundaries. Which binary is hit depends on unrelated code around it, not on code quality:
/// the Rust baseline alone measured 13.3 ms or 21 ms depending on alignment flags, and a single
/// layout gave ratios of 0.6x, 1.0x or 1.5x for the same emitted sieve. Each side is therefore
/// built under every variant and represented by its fastest one.
const SIEVE_LAYOUT_VARIANTS: &[&[&str]] = if cfg!(target_arch = "x86_64") {
    &[
        &[],
        &["-C", "llvm-args=-align-loops=64"],
        &["-C", "llvm-args=-x86-branches-within-32B-boundaries"],
    ]
} else {
    &[&[]]
};

fn compile_rustc_o3_native(rs_path: &Path, bin_path: &Path) -> Result<(), String> {
    compile_rustc_o3_native_with(rs_path, bin_path, &[])
}

fn compile_rustc_o3_native_with(
    rs_path: &Path,
    bin_path: &Path,
    layout_flags: &[&str],
) -> Result<(), String> {
    let out = Command::new("rustc")
        .args(["-C", "opt-level=3", "-C", "target-cpu=native", "--edition=2024"])
        .args(layout_flags)
        .arg("-o")
        .arg(bin_path)
        .arg(rs_path)
        .output()
        .map_err(|e| format!("failed to spawn `rustc`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "rustc -C opt-level=3 -C target-cpu=native failed for `{}`:\nstdout:\n{}\nstderr:\n{}",
            rs_path.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

fn run_binary_stdout(bin_path: &Path) -> Result<String, String> {
    let out = Command::new(bin_path)
        .output()
        .map_err(|e| format!("failed to run `{}`: {e}", bin_path.display()))?;
    if !out.status.success() {
        return Err(format!(
            "compiled binary `{}` exited non-zero ({:?}):\nstdout:\n{}\nstderr:\n{}",
            bin_path.display(),
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn read_elf_text_size_bytes(bin_path: &Path) -> Result<u64, String> {
    let out = Command::new("readelf")
        .args(["-W", "-S"])
        .arg(bin_path)
        .output()
        .map_err(|e| format!("failed to spawn `readelf -W -S`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "readelf failed for `{}`: {}",
            bin_path.display(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    for line in stdout.lines() {
        if let Some(pos) = line.find(" .text ") {
            let after = &line[pos + " .text ".len()..];
            let cols: Vec<&str> = after.split_whitespace().collect();
            if cols.len() >= 4
                && let Ok(sz) = u64::from_str_radix(cols[3], 16)
            {
                return Ok(sz);
            }
        }
    }
    Err(format!(
        "could not locate `.text` section in `readelf -W -S` output for `{}`",
        bin_path.display()
    ))
}

fn parse_checksum_and_ms(stdout: &str) -> Result<(String, f64), String> {
    let mut parts = stdout.split_whitespace();
    let checksum = parts
        .next()
        .ok_or_else(|| format!("missing checksum in benchmark output `{stdout}`"))?
        .to_string();
    let ns: u128 = parts
        .next()
        .ok_or_else(|| format!("missing nanosecond timing in benchmark output `{stdout}`"))?
        .parse()
        .map_err(|e| format!("invalid nanosecond timing in `{stdout}`: {e}"))?;
    Ok((checksum, (ns as f64) / 1_000_000.0))
}

fn measure_systems_runtime(
    channel_src: &str,
    sieve_src: &str,
    effect_bench_src: &str,
) -> Result<SystemsMeasurements, String> {
    let tmp_dir = unique_temp_dir("systems")?;
    let res = measure_systems_runtime_in_dir(channel_src, sieve_src, effect_bench_src, &tmp_dir);
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}

fn measure_systems_runtime_in_dir(
    channel_src: &str,
    sieve_src: &str,
    effect_bench_src: &str,
    tmp_dir: &Path,
) -> Result<SystemsMeasurements, String> {
    // 3a. Provable `0 B` Grade-0 Binary Overhead + live native `-O3` execution check on the
    //     COMPLETE, UNMODIFIED `examples/async_channel_l3.qme` (L0 + L1 + L2).
    let has_code_obs = |s: &str| {
        s.lines()
            .map(str::trim_start)
            .any(|l| !l.starts_with("//") && l.contains("obs {"))
    };
    if !has_code_obs(channel_src) {
        return Err("expected `obs { ... }` probes inside examples/async_channel_l3.qme".to_string());
    }
    let channel_without_obs: String = channel_src
        .lines()
        .filter(|line| !line.trim_start().starts_with("obs {"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    if has_code_obs(&channel_without_obs) {
        return Err(
            "failed to strip all `obs { ... }` statements from examples/async_channel_l3.qme"
                .to_string(),
        );
    }

    let channel_main = r#"
// L0: ring buffer batch + demo
let demo = demo_async_channel_l3();
assert_eq!(demo, (true, true, true));
let (sent_sum, recv_sum, all_ok) = channel_l0_run_batch(
    std::hint::black_box(16_i64),
    std::hint::black_box(100_000_i64),
);
assert!(all_ok && sent_sum == recv_sum);

// L1: owned cooperative step (kept live past -O3 LLVM DCE)
let (ch_l1, sr_l1) = channel_l1_owned_step(
    std::hint::black_box(channel_l0_new(std::hint::black_box(4_i64))),
    std::hint::black_box(42_i64),
);
assert_eq!(sr_l1, SendResult::Ok);
assert_eq!(ch_l1.count, 1);

// L2: colorless-async modal session (normal completion + abortive Cancel with LIFO defer)
__qme_extern_reset_overrides();
__qme_extern_clear_log();
let mut c_norm = QmeDefaultHandler_Cancel::default();
let r_l2_norm = channel_l2_async_session(
    std::hint::black_box(10_i64),
    std::hint::black_box(20_i64),
    std::hint::black_box(channel_l0_new(4_i64)),
    std::hint::black_box(777_i64),
    &mut c_norm,
);
assert_eq!(r_l2_norm, Ok(true));
assert_eq!(
    __qme_extern_take_log(),
    vec!["park_until_ready", "channel_is_cancelled", "close_tx_handle", "close_rx_handle"]
);

__qme_extern_set_bool("channel_is_cancelled", true);
__qme_extern_clear_log();
let mut c_abort = QmeDefaultHandler_Cancel::default();
let r_l2_abort = channel_l2_async_session(
    std::hint::black_box(10_i64),
    std::hint::black_box(20_i64),
    std::hint::black_box(channel_l0_new(4_i64)),
    std::hint::black_box(777_i64),
    &mut c_abort,
);
assert!(r_l2_abort.is_err());
assert_eq!(
    __qme_extern_take_log(),
    vec!["park_until_ready", "channel_is_cancelled", "close_rx_handle", "close_tx_handle"]
);
println!("{:?}|{}|l1_ok|l2_ok", demo, sent_sum);
"#;

    let opts = RustCodegenOptions {
        int_width: IntWidth::I64,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        // Gated in the default trapping profile: the frozen ratio is earned with overflow
        // traps on, except where the checker proved an operation in range (ADR-030).
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted_with = emit_rust_binary_source(channel_src, channel_main, &opts)?;
    if !emitted_with.rust_source.contains("pub fn channel_l1_owned_step")
        || !emitted_with.rust_source.contains("pub fn channel_l2_async_session")
    {
        return Err(
            "expected full L0+L1+L2 compilation of unmodified examples/async_channel_l3.qme"
                .to_string(),
        );
    }
    let emitted_without = emit_rust_binary_source(&channel_without_obs, channel_main, &opts)?;

    let grade0_sha256_equal = emitted_with.sha256_hex == emitted_without.sha256_hex
        && emitted_with.rust_source == emitted_without.rust_source;
    let grade0_erased_stmts = emitted_with.erased_obs_stmts;

    let rs_with = tmp_dir.join("channel_full_with_obs.rs");
    let bin_with = tmp_dir.join("channel_full_with_obs");
    let rs_without = tmp_dir.join("channel_full_without_obs.rs");
    let bin_without = tmp_dir.join("channel_full_without_obs");
    fs::write(&rs_with, &emitted_with.rust_source)
        .map_err(|e| format!("write `{}`: {e}", rs_with.display()))?;
    fs::write(&rs_without, &emitted_without.rust_source)
        .map_err(|e| format!("write `{}`: {e}", rs_without.display()))?;
    compile_rustc_o3_native(&rs_with, &bin_with)?;
    compile_rustc_o3_native(&rs_without, &bin_without)?;

    let text_with = read_elf_text_size_bytes(&bin_with)?;
    let text_without = read_elf_text_size_bytes(&bin_without)?;
    let grade0_binary_overhead_bytes = text_with.abs_diff(text_without);

    // Execute both compiled channel binaries to verify live native `-O3` L0+L1+L2 parity.
    let out_with = run_binary_stdout(&bin_with)?;
    let out_without = run_binary_stdout(&bin_without)?;
    if out_with != out_without
        || !out_with.starts_with("(true, true, true)|")
        || !out_with.ends_with("|l1_ok|l2_ok")
    {
        return Err(format!(
            "compiled async_channel_l3 L0+L1+L2 parity failure: with=`{out_with}` without=`{out_without}`"
        ));
    }

    // 3b. Steady-state in-process multi-iteration paired ABBA native `-O3` runtime ratio on
    //     `examples/sieve_of_eratosthenes.qme`.
    //     Uses `N = 100_000` (below glibc's 128 KiB `M_MMAP_THRESHOLD` so allocator reuses warm
    //     heap memory without repeated Linux `mmap`/`munmap` EPT page-fault jitter), 20 full-size
    //     warmup calls, 5 consecutive steady-state batches inside `main()` (taking in-process
    //     median), and 5 paired ABBA trials (10 QME + 10 Rust runs interleaved A-B-B-A x 5).
    const SIEVE_N: i64 = 100_000;
    const SIEVE_WARMUP_ITERS: usize = 20;
    const SIEVE_INNER_BATCHES: usize = 5;
    let sieve_batch_iters: usize = if cfg!(debug_assertions) { 100 } else { 150 };
    let sieve_main = format!(
        r#"
let n: i64 = std::hint::black_box({SIEVE_N}_i64);
for _ in 0..{SIEVE_WARMUP_ITERS} {{
    let warm = sieve_inplace(std::hint::black_box(n));
    std::hint::black_box(&warm);
}}
let mut expected_count: Option<i64> = None;
let mut batch_samples_ns = Vec::with_capacity({SIEVE_INNER_BATCHES});
for _ in 0..{SIEVE_INNER_BATCHES} {{
    let t0 = std::time::Instant::now();
    for _ in 0..{sieve_batch_iters} {{
        let flags = sieve_inplace(std::hint::black_box(n));
        let mut count: i64 = 0;
        for i in 0..n {{
            if flags[i as usize] {{ count += 1; }}
        }}
        let c = std::hint::black_box(count);
        if let Some(exp) = expected_count {{
            assert_eq!(c, exp, "non-deterministic sieve prime count across steady-state loops");
        }} else {{
            expected_count = Some(c);
        }}
    }}
    batch_samples_ns.push(t0.elapsed().as_nanos());
}}
batch_samples_ns.sort_unstable();
let median_ns = batch_samples_ns[batch_samples_ns.len() / 2];
println!("{{}} {{}}", expected_count.unwrap(), median_ns);
"#
    );

    let emitted_sieve = emit_rust_binary_source(sieve_src, &sieve_main, &opts)?;
    let rs_qme_sieve = tmp_dir.join("sieve_qme.rs");
    let bin_qme_sieve = tmp_dir.join("sieve_qme");
    fs::write(&rs_qme_sieve, &emitted_sieve.rust_source)
        .map_err(|e| format!("write `{}`: {e}", rs_qme_sieve.display()))?;

    let rust_sieve_src = format!("{RUST_SIEVE_BASELINE}\nfn main() {{\n{sieve_main}\n}}\n");
    let rs_rust_sieve = tmp_dir.join("sieve_rust_baseline.rs");
    let bin_rust_sieve = tmp_dir.join("sieve_rust_baseline");
    fs::write(&rs_rust_sieve, &rust_sieve_src)
        .map_err(|e| format!("write `{}`: {e}", rs_rust_sieve.display()))?;

    // Build and time both sides under every layout variant (see `SIEVE_LAYOUT_VARIANTS`);
    // each side is represented by its fastest variant's median.
    let mut expected_checksum: Option<String> = None;
    let mut runtime_qme_ms = f64::INFINITY;
    let mut runtime_rust_ms = f64::INFINITY;
    for layout_flags in SIEVE_LAYOUT_VARIANTS {
        compile_rustc_o3_native_with(&rs_qme_sieve, &bin_qme_sieve, layout_flags)?;
        compile_rustc_o3_native_with(&rs_rust_sieve, &bin_rust_sieve, layout_flags)?;

        // Paired 5-trial ABBA (10 QME runs + 10 Rust baseline runs interleaved A-B-B-A x 5).
        const ABBA_TRIALS: usize = 5;
        let mut qme_samples = Vec::with_capacity(ABBA_TRIALS * 2);
        let mut rust_samples = Vec::with_capacity(ABBA_TRIALS * 2);

        for _pair in 0..ABBA_TRIALS {
            let (chk_a1, ms_a1) = parse_checksum_and_ms(&run_binary_stdout(&bin_qme_sieve)?)?;
            let (chk_b1, ms_b1) = parse_checksum_and_ms(&run_binary_stdout(&bin_rust_sieve)?)?;
            let (chk_b2, ms_b2) = parse_checksum_and_ms(&run_binary_stdout(&bin_rust_sieve)?)?;
            let (chk_a2, ms_a2) = parse_checksum_and_ms(&run_binary_stdout(&bin_qme_sieve)?)?;

            for chk in [&chk_a1, &chk_b1, &chk_b2, &chk_a2] {
                if let Some(ref exp) = expected_checksum {
                    if chk != exp {
                        return Err(format!(
                            "runtime parity mismatch between compiled .qme and Rust baseline: `{chk}` != `{exp}`"
                        ));
                    }
                } else {
                    expected_checksum = Some(chk.clone());
                }
            }
            qme_samples.push(ms_a1);
            qme_samples.push(ms_a2);
            rust_samples.push(ms_b1);
            rust_samples.push(ms_b2);
        }
        runtime_qme_ms = runtime_qme_ms.min(median_f64(qme_samples));
        runtime_rust_ms = runtime_rust_ms.min(median_f64(rust_samples));
    }
    let runtime_vs_rust_ratio = if runtime_rust_ms > 0.0 {
        runtime_qme_ms / runtime_rust_ms
    } else {
        f64::INFINITY
    };

    // 3c. REAL Compiled `.qme` 1-Shot Lexical `Yield` Handler Resume Latency Benchmark
    //     Measures BOTH direct lexical `run_effect_bench(10_000_000)` AND cross-function
    //     `Cap<Yield>` evidence-passing `run_effect_bench_passed(10_000_000)` via
    //     `emit_rust_binary_source` -> `rustc -C opt-level=3 -C target-cpu=native`,
    //     reporting the conservative worst-case (max) as `oneshot_handler_resume_ns`.
    const EFFECT_RESUMES: i64 = 10_000_000;
    const EFFECT_INNER_ITERS: usize = 5;
    let effect_main = format!(
        r#"
let n: i64 = std::hint::black_box({EFFECT_RESUMES}_i64);
let warm_d = run_effect_bench(std::hint::black_box(100_000_i64));
let warm_p = run_effect_bench_passed(std::hint::black_box(100_000_i64));
assert_eq!(warm_d, warm_p, "warmup direct vs cap-passed checksum mismatch");
std::hint::black_box(warm_d);

let mut direct_ns = Vec::with_capacity({EFFECT_INNER_ITERS});
let mut passed_ns = Vec::with_capacity({EFFECT_INNER_ITERS});
let mut expected_chk: Option<i64> = None;
for _ in 0..{EFFECT_INNER_ITERS} {{
    let t0 = std::time::Instant::now();
    let chk_d = std::hint::black_box(run_effect_bench(std::hint::black_box(n)));
    let dt_d = t0.elapsed().as_nanos();

    let t1 = std::time::Instant::now();
    let chk_p = std::hint::black_box(run_effect_bench_passed(std::hint::black_box(n)));
    let dt_p = t1.elapsed().as_nanos();

    assert_eq!(chk_d, chk_p, "direct vs cap-passed 10M checksum mismatch");
    if let Some(exp) = expected_chk {{
        assert_eq!(chk_d, exp, "non-deterministic run_effect_bench checksum");
    }} else {{
        expected_chk = Some(chk_d);
    }}
    direct_ns.push(dt_d);
    passed_ns.push(dt_p);
}}
direct_ns.sort_unstable();
passed_ns.sort_unstable();
let med_direct = direct_ns[direct_ns.len() / 2];
let med_passed = passed_ns[passed_ns.len() / 2];
println!("{{}} {{}} {{}} {{}}", n, med_direct, med_passed, expected_chk.unwrap());
"#
    );

    let emitted_effect = emit_rust_binary_source(effect_bench_src, &effect_main, &opts)?;
    if emitted_effect.erased_obs_stmts == 0 {
        return Err(
            "expected >= 1 erased obs statement in examples/effect_handler_bench.qme".to_string(),
        );
    }
    let rs_oneshot = tmp_dir.join("qme_effect_handler_bench.rs");
    let bin_oneshot = tmp_dir.join("qme_effect_handler_bench");
    fs::write(&rs_oneshot, &emitted_effect.rust_source)
        .map_err(|e| format!("write `{}`: {e}", rs_oneshot.display()))?;
    compile_rustc_o3_native(&rs_oneshot, &bin_oneshot)?;

    let mut direct_samples = Vec::with_capacity(3);
    let mut passed_samples = Vec::with_capacity(3);
    let mut expected_effect_chk: Option<i64> = None;
    for _ in 0..3 {
        let out = run_binary_stdout(&bin_oneshot)?;
        let mut parts = out.split_whitespace();
        let resumes: u64 = parts
            .next()
            .ok_or_else(|| format!("missing resume count in effect bench output `{out}`"))?
            .parse()
            .map_err(|e| format!("invalid resume count in `{out}`: {e}"))?;
        let direct_elapsed_ns: u128 = parts
            .next()
            .ok_or_else(|| format!("missing direct elapsed ns in effect bench output `{out}`"))?
            .parse()
            .map_err(|e| format!("invalid direct elapsed ns in `{out}`: {e}"))?;
        let passed_elapsed_ns: u128 = parts
            .next()
            .ok_or_else(|| format!("missing passed elapsed ns in effect bench output `{out}`"))?
            .parse()
            .map_err(|e| format!("invalid passed elapsed ns in `{out}`: {e}"))?;
        let chk: i64 = parts
            .next()
            .ok_or_else(|| format!("missing checksum in effect bench output `{out}`"))?
            .parse()
            .map_err(|e| format!("invalid checksum in `{out}`: {e}"))?;
        if resumes != EFFECT_RESUMES as u64 {
            return Err(format!(
                "compiled effect_handler_bench.qme ran {resumes} resumes (expected {EFFECT_RESUMES})"
            ));
        }
        if let Some(exp) = expected_effect_chk {
            if chk != exp {
                return Err(format!(
                    "non-deterministic checksum across compiled effect_handler_bench.qme runs: {chk} != {exp}"
                ));
            }
        } else {
            expected_effect_chk = Some(chk);
        }
        direct_samples.push((direct_elapsed_ns as f64) / (resumes as f64));
        passed_samples.push((passed_elapsed_ns as f64) / (resumes as f64));
    }
    let oneshot_direct_resume_ns = median_f64(direct_samples);
    let oneshot_passed_resume_ns = median_f64(passed_samples);
    let oneshot_handler_resume_ns = oneshot_direct_resume_ns.max(oneshot_passed_resume_ns);

    Ok(SystemsMeasurements {
        runtime_benchmark_name: format!(
            "sieve_of_eratosthenes::sieve_inplace({SIEVE_N})x{sieve_batch_iters} [overflow=trap]"
        ),
        runtime_qme_ms,
        runtime_rust_ms,
        runtime_vs_rust_ratio,
        oneshot_handler_resume_ns,
        oneshot_direct_resume_ns,
        oneshot_passed_resume_ns,
        grade0_binary_overhead_bytes,
        grade0_sha256_equal,
        grade0_erased_stmts,
    })
}

/// Idiomatic safe Rust baseline for `examples/sieve_of_eratosthenes.qme::sieve_inplace`.
const RUST_SIEVE_BASELINE: &str = r#"
#![forbid(unsafe_code)]

pub fn sieve_inplace(n: i64) -> Vec<bool> {
    let mut flags = vec![true; n as usize];
    if n > 0 {
        flags[0] = false;
    }
    if n > 1 {
        flags[1] = false;
    }
    let mut p: i64 = 2;
    while p * p < n {
        let is_p_prime = flags[p as usize];
        if is_p_prime {
            let mut m = p * p;
            while m < n {
                flags[m as usize] = false;
                m += p;
            }
        }
        p += 1;
    }
    flags
}
"#;

// ============================================================================
// Step 4: Verified Semantic Zoom Audit (`examples/async_channel_l3.qme`)
// ============================================================================

struct SemanticZoomMeasurements {
    l0_loc: usize,
    l3_loc: usize,
    zoom_compression_ratio: f64,
    explicit_liveness_badge_coverage: f64,
    l0_to_l1_badge: LivenessBadge,
    composite_badge: LivenessBadge,
    smt_discharged: usize,
    wet_closure_verified: bool,
    ti_laundering_blocked: bool,
}

fn extract_section<'a>(src: &'a str, start_marker: &str, end_marker: &str) -> Result<&'a str, String> {
    let start_idx = src
        .find(start_marker)
        .ok_or_else(|| format!("missing section start marker `{start_marker}`"))?
        + start_marker.len();
    let after = &src[start_idx..];
    let end_rel = after
        .find(end_marker)
        .ok_or_else(|| format!("missing section end marker `{end_marker}`"))?;
    Ok(after[..end_rel].trim())
}

fn count_code_lines(section: &str) -> usize {
    section
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with("//"))
        .count()
}

fn measure_semantic_zoom(channel_src: &str) -> Result<SemanticZoomMeasurements, String> {
    let program = parse_program(channel_src)
        .map_err(|e| format!("parse error in async_channel_l3.qme at {}: {}", e.span, e.message))?;
    let report = check_source(channel_src);
    if !report.is_ok() {
        let msgs: Vec<String> = report.diagnostics.iter().map(ToString::to_string).collect();
        return Err(format!(
            "examples/async_channel_l3.qme failed static check ({} diagnostic(s)):\n{}",
            msgs.len(),
            msgs.join("\n")
        ));
    }

    let l0_section = extract_section(channel_src, L0_START_MARKER, L0_END_MARKER)?;
    let l3_section = extract_section(channel_src, L3_START_MARKER, L3_END_MARKER)?;
    let l0_loc = count_code_lines(l0_section);
    let l3_loc = count_code_lines(l3_section);
    if l3_loc == 0 {
        return Err("L3 section in async_channel_l3.qme has 0 code lines".to_string());
    }
    let zoom_compression_ratio = (l0_loc as f64) / (l3_loc as f64);

    let declared_zoom_edges = program
        .items
        .iter()
        .filter(|item| matches!(item, Item::Zoom(_)))
        .count();
    let declared_zoom_chains: Vec<String> = program
        .items
        .iter()
        .filter_map(|item| match item {
            Item::ZoomChain(c) => Some(c.name.clone()),
            _ => None,
        })
        .collect();

    if declared_zoom_edges == 0 {
        return Err("async_channel_l3.qme declares 0 `zoom` edges".to_string());
    }

    let explicit_liveness_badge_coverage =
        (report.verified_edges.len() as f64) / (declared_zoom_edges as f64);

    let l0_to_l1 = report
        .verified_edges
        .iter()
        .find(|e| e.edge().name == "ChannelL0ToL1")
        .ok_or_else(|| "missing verified zoom edge `ChannelL0ToL1`".to_string())?;
    let l0_to_l1_badge = l0_to_l1.badge();

    let chain_idx = declared_zoom_chains
        .iter()
        .position(|name| name == "AsyncChannelFullChain")
        .ok_or_else(|| "missing `zoom_chain AsyncChannelFullChain` declaration".to_string())?;
    let full_chain = report
        .verified_chains
        .get(chain_idx)
        .ok_or_else(|| "missing verified zoom chain `AsyncChannelFullChain`".to_string())?;
    let composite_badge = full_chain.composite_badge();

    // Verify WET closure invariants across all edges + AST-verified `defer` & `provide` on `ChannelL2ToL3`.
    let all_edges_have_glue_and_witness = report.verified_edges.iter().all(|ve| {
        let e = ve.edge();
        !e.gluing_invariant.trim().is_empty()
            && !e.event_b_witnesses.is_empty()
            && e.event_b_witnesses.iter().all(|w| !w.trim().is_empty())
    });
    let l2_to_l3_ast_ok = report
        .verified_edges
        .iter()
        .find(|ve| ve.edge().name == "ChannelL2ToL3")
        .is_some_and(|ve| {
            let e = ve.edge();
            let handles_ok = ["tx", "rx"].iter().all(|h| {
                e.mode_boundaries
                    .iter()
                    .find(|m| m.name == *h)
                    .is_some_and(|m| m.lexical_discharge_proved)
            });
            let yield_ok = e
                .effect_boundaries
                .iter()
                .find(|eb| eb.name == "Yield")
                .is_some_and(|eb| {
                    eb.is_private_provide
                        && eb.outer_context_cannot_intercept
                        && !eb.retained_in_high
                });
            handles_ok && yield_ok
        });
    let wet_closure_verified = all_edges_have_glue_and_witness
        && l2_to_l3_ast_ok
        && full_chain.edges().len() == declared_zoom_edges
        && full_chain.used_ts_lift_under_live();

    // Verify TI-under-LIVE laundering is impossible both on the checked chain and via a
    // live adversarial check against `verify_zoom_chain`.
    let chain_has_no_ti = full_chain
        .edges()
        .iter()
        .all(|e| e.badge() != LivenessBadge::Ti && e.edge().claimed_badge <= e.edge().proven_badge);
    let adversarial_ti_rejected = verify_ti_under_live_is_rejected();
    let ti_laundering_blocked = chain_has_no_ti && adversarial_ti_rejected;

    Ok(SemanticZoomMeasurements {
        l0_loc,
        l3_loc,
        zoom_compression_ratio,
        explicit_liveness_badge_coverage,
        l0_to_l1_badge,
        composite_badge,
        smt_discharged: report.smt_discharged,
        wet_closure_verified,
        ti_laundering_blocked,
    })
}

fn verify_ti_under_live_is_rejected() -> bool {
    let ti_edge = ZoomEdge {
        name: "AdvTi".to_string(),
        source_layer: "L0".to_string(),
        target_layer: "L1".to_string(),
        proven_badge: LivenessBadge::Ti,
        claimed_badge: LivenessBadge::Ti,
        gluing_invariant: "inv".to_string(),
        event_b_witnesses: vec!["w := 0".to_string()],
        mode_boundaries: Vec::new(),
        effect_boundaries: Vec::new(),
        sequential_bounded_steps: true,
    };
    let live_edge = ZoomEdge {
        name: "AdvLive".to_string(),
        source_layer: "L1".to_string(),
        target_layer: "L2".to_string(),
        proven_badge: LivenessBadge::Live,
        claimed_badge: LivenessBadge::Live,
        gluing_invariant: "inv".to_string(),
        event_b_witnesses: vec!["w := 0".to_string()],
        mode_boundaries: Vec::new(),
        effect_boundaries: Vec::new(),
        sequential_bounded_steps: false,
    };
    // Claiming `LIVE` over a chain containing a `TI` edge MUST be rejected even with `allow_ts_lift = true`.
    verify_zoom_chain(vec![ti_edge, live_edge], LivenessBadge::Live, true).is_err()
}

// ============================================================================
// Receipts, Scorecards, Timestamps & Git Metadata Helpers
// ============================================================================

fn append_jsonl_receipt(path: &Path, json_line: &str) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory `{}`: {e}", parent.display()))?;
    }
    let mut file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| format!("failed to open `{}` for append: {e}", path.display()))?;
    writeln!(file, "{json_line}")
        .map_err(|e| format!("failed to append receipt to `{}`: {e}", path.display()))
}

/// Loads all [`GateMetrics`] rows from a JSONL file.
pub fn load_jsonl_receipts(path: &Path) -> Result<Vec<GateMetrics>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read JSONL `{}`: {e}", path.display()))?;
    let mut rows = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: GateMetrics = serde_json::from_str(trimmed)
            .map_err(|e| format!("invalid GateMetrics JSON on line {}: {e}", idx + 1))?;
        rows.push(item);
    }
    Ok(rows)
}

/// Renders a Markdown scorecard summarizing Gate 3 runs against frozen targets.
pub fn render_markdown_scorecard(config: &Gate3Config, rows: &[GateMetrics]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Core-QME Gate 3 Benchmark Scorecard");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "Frozen targets (`benchmarks/frozen/benchmark_targets.toml`): incremental check `<= {:.0} ms` (scale `{}` LOC, `<= {}` spurious reloads), runtime vs. Rust `<= {:.2}x`, 1-shot handler resume `<= {:.0} ns`, Grade-0 binary overhead `<= {} B`, Semantic Zoom compression `>= {:.1}x` (`L0<=L1 >= {}`, composite `{}`).",
        config.incremental_check_latency_ms_max,
        config.prototype_loc_scale,
        config.spurious_widget_reloads_max,
        config.runtime_vs_rust_ratio_max,
        config.oneshot_handler_resume_ns_max,
        config.grade0_binary_overhead_bytes_max,
        config.zoom_compression_ratio_min,
        config.m3_channel_l0_to_l1_min_badge,
        config.m3_channel_composite_badge
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "| # | Label | Timestamp (UTC) | Commit | Profile | Decision | Pass | Incr. (ms) | Spurious | Runtime vs Rust | 1-Shot (ns) | Grade-0 | Zoom (L0/L3) | Badges | SMT |"
    );
    let _ = writeln!(
        out,
        "|---:|---|---|---|---|---|---|---:|---:|---:|---:|---:|---:|---|---:|"
    );
    for (idx, r) in rows.iter().enumerate() {
        let _ = writeln!(
            out,
            "| {} | `{}` | `{}` | `{}` | `{}` | **{}** | {} | {:.2} | {} | {:.3}x ({:.2} vs {:.2} ms) | {:.2} | {} B | {:.2}x ({}/{}) | `{} -> {}` | {} |",
            idx + 1,
            r.label,
            r.timestamp_utc,
            r.git_commit,
            r.profile,
            r.decision,
            if r.passed { "PASS" } else { "FAIL" },
            r.incremental_check_latency_ms,
            r.spurious_widget_reloads,
            r.runtime_vs_rust_ratio,
            r.runtime_qme_ms,
            r.runtime_rust_ms,
            r.oneshot_handler_resume_ns,
            r.grade0_binary_overhead_bytes,
            r.zoom_compression_ratio,
            r.l0_loc,
            r.l3_loc,
            r.l0_to_l1_badge,
            r.composite_badge,
            r.smt_discharged
        );
    }
    out
}

fn write_markdown_scorecard(
    path: &Path,
    config: &Gate3Config,
    rows: &[GateMetrics],
) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory `{}`: {e}", parent.display()))?;
    }
    let md = render_markdown_scorecard(config, rows);
    fs::write(path, md.as_bytes())
        .map_err(|e| format!("failed to write scorecard `{}`: {e}", path.display()))
}

fn read_git_short_sha(repo_root: &Path) -> String {
    Command::new("git")
        .args(["rev-parse", "--short", "HEAD"])
        .current_dir(repo_root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

/// Pure-Rust RFC-3339 UTC formatting from Unix epoch seconds (Howard Hinnant's civil calendar).
pub fn format_unix_secs_rfc3339(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let hour = rem / 3_600;
    let min = (rem % 3_600) / 60;
    let sec = rem % 60;

    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };
    format!("{year:04}-{m:02}-{d:02}T{hour:02}:{min:02}:{sec:02}Z")
}

fn median_f64(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.total_cmp(b));
    let n = xs.len();
    if n == 0 {
        return 0.0;
    }
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        0.5 * (xs[n / 2 - 1] + xs[n / 2])
    }
}

fn round_f64(val: f64, decimals: u32) -> f64 {
    if !val.is_finite() {
        return val;
    }
    let scale = 10_f64.powi(decimals as i32);
    (val * scale).round() / scale
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_TOML: &str = r#"
[gate3_incremental_compiler]
incremental_check_latency_ms_max = 250
prototype_loc_scale = 100000
spurious_widget_reloads_max = 0

[gate3_systems_runtime]
runtime_vs_rust_ratio_max = 1.05
oneshot_handler_resume_ns_max = 15
grade0_binary_overhead_bytes_max = 0

[gate3_semantic_zoom]
zoom_compression_ratio_min = 10.0
explicit_liveness_badge_coverage_min = 1.00
require_wet_closure = true
forbid_ti_under_live_laundering = true
m3_channel_l0_to_l1_min_badge = "TS"
m3_channel_composite_badge = "LIVE"
"#;

    fn passing_measurements() -> Gate3Measurements {
        Gate3Measurements {
            frozen_specs_verified: 7,
            workspace_loc_measured: 100_735,
            incremental_check_latency_ms: 12.5,
            channel_edit_latency_ms: 4.1,
            comment_edit_latency_ms: 1.2,
            spurious_widget_reloads: 0,
            runtime_benchmark_name: "async_channel_l3".to_string(),
            runtime_qme_ms: 10.0,
            runtime_rust_ms: 10.0,
            runtime_vs_rust_ratio: 1.00,
            oneshot_handler_resume_ns: 3.2,
            grade0_binary_overhead_bytes: 0,
            grade0_sha256_equal: true,
            grade0_erased_stmts: 12,
            l0_loc: 382,
            l3_loc: 13,
            zoom_compression_ratio: 29.38,
            explicit_liveness_badge_coverage: 1.0,
            l0_to_l1_badge: LivenessBadge::Ts,
            composite_badge: LivenessBadge::Live,
            smt_discharged: 13,
            wet_closure_verified: true,
            ti_laundering_blocked: true,
        }
    }

    #[test]
    fn parse_gate3_config_reads_all_frozen_fields() {
        let cfg = parse_gate3_config_toml(SAMPLE_TOML).expect("valid gate3 config");
        assert_eq!(cfg.incremental_check_latency_ms_max, 250.0);
        assert_eq!(cfg.prototype_loc_scale, 100_000);
        assert_eq!(cfg.spurious_widget_reloads_max, 0);
        assert_eq!(cfg.runtime_vs_rust_ratio_max, 1.05);
        assert_eq!(cfg.oneshot_handler_resume_ns_max, 15.0);
        assert_eq!(cfg.grade0_binary_overhead_bytes_max, 0);
        assert_eq!(cfg.zoom_compression_ratio_min, 10.0);
        assert_eq!(cfg.explicit_liveness_badge_coverage_min, 1.0);
        assert!(cfg.require_wet_closure);
        assert!(cfg.forbid_ti_under_live_laundering);
        assert_eq!(cfg.m3_channel_l0_to_l1_min_badge, LivenessBadge::Ts);
        assert_eq!(cfg.m3_channel_composite_badge, LivenessBadge::Live);
    }

    #[test]
    fn parse_gate3_config_rejects_missing_or_invalid_fields() {
        assert!(parse_gate3_config_toml("[meta]\nstage = \"x\"").is_err());
        let bad_badge = SAMPLE_TOML.replace("\"LIVE\"", "\"BOGUS\"");
        assert!(parse_gate3_config_toml(&bad_badge).is_err());
        let bad_zero = SAMPLE_TOML.replace("incremental_check_latency_ms_max = 250", "incremental_check_latency_ms_max = 0");
        assert!(parse_gate3_config_toml(&bad_zero).is_err());
    }

    #[test]
    fn evaluate_gate3_thresholds_passes_clean_and_rejects_violations() {
        let cfg = parse_gate3_config_toml(SAMPLE_TOML).expect("valid config");
        let clean = passing_measurements();
        assert!(evaluate_gate3_thresholds(&cfg, &clean).is_empty());

        let mut bad = clean.clone();
        bad.incremental_check_latency_ms = 251.0;
        bad.spurious_widget_reloads = 1;
        bad.runtime_vs_rust_ratio = 1.09;
        bad.oneshot_handler_resume_ns = 18.0;
        bad.grade0_binary_overhead_bytes = 16;
        bad.zoom_compression_ratio = 8.5;
        bad.l0_to_l1_badge = LivenessBadge::Ti;
        bad.composite_badge = LivenessBadge::Ts;
        let fails = evaluate_gate3_thresholds(&cfg, &bad);
        assert_eq!(fails.len(), 8, "expected 8 threshold failures, got: {fails:?}");
    }

    #[test]
    fn format_unix_secs_rfc3339_matches_known_dates() {
        assert_eq!(format_unix_secs_rfc3339(0), "1970-01-01T00:00:00Z");
        assert_eq!(format_unix_secs_rfc3339(1_767_225_600), "2026-01-01T00:00:00Z");
        assert_eq!(format_unix_secs_rfc3339(1_798_576_533), "2026-12-29T20:35:33Z");
    }

    #[test]
    fn ti_under_live_adversarial_self_check_rejects_laundering() {
        assert!(verify_ti_under_live_is_rejected());
    }
}
