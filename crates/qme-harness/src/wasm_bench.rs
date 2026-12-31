//! Real `wasm32-unknown-unknown` Binary Size & Provable `0 B` Grade-0 Wasm Benchmark
//! (`qme-harness wasm-bench`).
//!
//! Targets `anomalyco/blood-benchmarks/benches/wasm` (6-workload single-module Wasm size
//! benchmark) using strictly real `rustc --target=wasm32-unknown-unknown` compilations
//! (`-C opt-level=z -C lto=fat -C panic=abort -C strip=symbols --edition=2024`) and real
//! deterministic `gzip -9 -n -c` compression — ZERO fabricated numbers and ZERO `unsafe`.
//!
//! Produces two real, fail-closed measurements:
//! 1. **Per-Workload & Combined 6-Workload `.wasm` Size (Core-QME vs. Idiomatic Safe Rust):**
//!    Compiles all 6 real `.qme` kernels (`sieve_of_eratosthenes.qme`, `fe25519_mul.qme`,
//!    `ntt_kyber.qme`, `aes256_consttime.qme`, `pdqsort_inplace_slices.qme`, and
//!    `clbg_fannkuch.qme`) individually AND linked together inside ONE single multi-workload
//!    `.wasm` module, comparing raw `.wasm` bytes, `gzip -9` bytes, and WebAssembly Code
//!    section (`id = 10`) bytes against equivalent hand-written `#![forbid(unsafe_code)]`
//!    Rust baselines compiled with identical flags.
//! 2. **Provable `0 B` Grade-0 Overhead in `.wasm`:**
//!    Compiles the complete, unmodified `examples/async_channel_l3.qme` (L0+L1+L2) and
//!    `examples/fe25519_mul.qme` to `.wasm` WITH `obs { #probe(...); }` vs. WITH `obs` stripped,
//!    asserting exact `0 B` raw `.wasm` diff, `0 B` gzip diff, `0 B` Wasm Code section diff, and
//!    byte-for-byte identical SHA-256 digests of both the emitted Rust source and final `.wasm`
//!    binaries.

#![forbid(unsafe_code)]

use qme_core::codegen_rust::{
    IntWidth, RustCodegenOptions, emit_rust_binary_source, emit_rust_from_source,
    emit_rust_no_std_from_source, emit_wasm_no_std_crate,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

const WASM_RUSTC_FLAGS: &[&str] = &[
    "--target=wasm32-unknown-unknown",
    "--crate-type=bin",
    "-C",
    "opt-level=z",
    "-C",
    "lto=fat",
    "-C",
    "panic=abort",
    "-C",
    "strip=symbols",
    "--edition=2024",
];

const WASM_NO_STD_RUSTC_FLAGS: &[&str] = &[
    "--target=wasm32-unknown-unknown",
    "--crate-type=cdylib",
    "-C",
    "opt-level=z",
    "-C",
    "lto=fat",
    "-C",
    "panic=abort",
    "-C",
    "strip=symbols",
    "--edition=2024",
];

static WASM_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Detected availability of `rustc`, `wasm32-unknown-unknown`, and `gzip`.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WasmToolchainStatus {
    pub rustc_version: String,
    pub wasm32_unknown_unknown_installed: bool,
    pub gzip_available: bool,
    pub detail: String,
}

/// Measured size and cryptographic fingerprint of a single compiled `.wasm` binary.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct WasmArtifactSize {
    pub raw_bytes: u64,
    pub gzip_bytes: u64,
    pub code_section_bytes: u64,
    pub sha256_hex: String,
}

/// Paired `.wasm` size comparison between Core-QME codegen and hand-written safe Rust.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WasmWorkloadComparison {
    pub name: String,
    pub qme_file: String,
    pub int_width: String,
    pub qme: WasmArtifactSize,
    pub rust_baseline: WasmArtifactSize,
    pub raw_ratio: f64,
    pub gzip_ratio: f64,
    pub code_ratio: f64,
}

/// Paired `.wasm` size comparison for optional `#![no_std]` Core-QME codegen against both
/// default `std` Rust and equivalent `#![no_std]` Rust (sharing the same allocator shim).
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct NoStdWasmComparison {
    pub name: String,
    pub qme_no_std: WasmArtifactSize,
    pub rust_no_std: WasmArtifactSize,
    pub rust_std_raw_bytes: u64,
    pub rust_std_gzip_bytes: u64,
    /// `qme_no_std.gzip_bytes / rust_std_gzip_bytes` (< 1.0 means smaller than default Rust `std`).
    pub gzip_ratio_vs_rust_std: f64,
    /// `rust_std_gzip_bytes / qme_no_std.gzip_bytes` (> 1.0 means `N×` smaller than default Rust `std`).
    pub gzip_smaller_vs_rust_std: f64,
    /// `qme_no_std.gzip_bytes / rust_no_std.gzip_bytes` (apples-to-apples `#![no_std]` parity).
    pub gzip_ratio_vs_rust_no_std: f64,
}

/// Provable `0 B` Grade-0 erasure verification on a real `.wasm` binary.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Grade0WasmVerification {
    pub workload: String,
    pub qme_file: String,
    pub erased_obs_stmts: usize,
    pub with_obs: WasmArtifactSize,
    pub without_obs: WasmArtifactSize,
    pub raw_diff_bytes: u64,
    pub gzip_diff_bytes: u64,
    pub code_diff_bytes: u64,
    pub rust_sha256_identical: bool,
    pub wasm_sha256_identical: bool,
}

/// Complete structured report emitted by `qme-harness wasm-bench`.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct WasmBenchReport {
    pub toolchain: WasmToolchainStatus,
    pub rustc_flags: String,
    pub empty_wasm_baseline: WasmArtifactSize,
    pub workloads: Vec<WasmWorkloadComparison>,
    pub combined_6_workloads: WasmWorkloadComparison,
    pub grade0_verifications: Vec<Grade0WasmVerification>,
    pub no_std_empty_wasm_baseline: WasmArtifactSize,
    pub no_std_workloads: Vec<NoStdWasmComparison>,
    pub no_std_combined_6_workloads: NoStdWasmComparison,
    pub no_std_grade0_fe25519: Grade0WasmVerification,
    pub all_passed: bool,
    pub failures: Vec<String>,
    pub elapsed_secs: f64,
}

/// CLI options for `qme-harness wasm-bench`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WasmBenchOptions {
    pub json_only: bool,
}

/// Checks whether `rustc`, the `wasm32-unknown-unknown` target, and `gzip` are available.
pub fn check_wasm32_toolchain() -> WasmToolchainStatus {
    let rustc_version = Command::new("rustc")
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|| "rustc unavailable".to_string());

    let (wasm_installed, target_detail) = match Command::new("rustup")
        .args(["target", "list", "--installed"])
        .output()
    {
        Ok(out) if out.status.success() => {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let installed = stdout
                .lines()
                .any(|line| line.trim() == "wasm32-unknown-unknown");
            let detail = if installed {
                "wasm32-unknown-unknown installed via rustup".to_string()
            } else {
                "wasm32-unknown-unknown not installed (run `rustup target add wasm32-unknown-unknown`)"
                    .to_string()
            };
            (installed, detail)
        }
        Ok(out) => (
            false,
            format!(
                "rustup target list failed: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            ),
        ),
        Err(err) => {
            // Fallback: inspect `rustc --print target-libdir --target wasm32-unknown-unknown`.
            let mut installed = false;
            if let Ok(out) = Command::new("rustc")
                .args([
                    "--print",
                    "target-libdir",
                    "--target",
                    "wasm32-unknown-unknown",
                ])
                .output()
                && out.status.success()
            {
                let libdir = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
                installed = libdir.is_dir()
                    && fs::read_dir(&libdir)
                        .ok()
                        .is_some_and(|mut it| it.next().is_some());
            }
            let detail = if installed {
                "wasm32-unknown-unknown sysroot detected via rustc".to_string()
            } else {
                format!("rustup unavailable ({err}) and wasm32-unknown-unknown sysroot not found")
            };
            (installed, detail)
        }
    };

    let gzip_available = Command::new("gzip")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());

    let detail = if wasm_installed && gzip_available {
        format!("{rustc_version}; {target_detail}; gzip available")
    } else if !wasm_installed {
        format!("{rustc_version}; {target_detail}")
    } else {
        format!("{rustc_version}; {target_detail}; gzip unavailable")
    };

    WasmToolchainStatus {
        rustc_version,
        wasm32_unknown_unknown_installed: wasm_installed,
        gzip_available,
        detail,
    }
}

/// Runs the full M4 Wasm benchmark CLI flow and returns process exit code (`0` pass, `1` fail).
pub fn run_wasm_bench_cli(repo_root: &Path, opts: &WasmBenchOptions) -> u8 {
    match run_wasm_bench(repo_root) {
        Ok(report) => {
            if opts.json_only {
                match serde_json::to_string_pretty(&report) {
                    Ok(j) => println!("{j}"),
                    Err(e) => {
                        eprintln!("qme-harness wasm-bench JSON serialization error: {e}");
                        return 1;
                    }
                }
            } else {
                print_wasm_bench_report(&report);
            }
            if report.all_passed { 0 } else { 1 }
        }
        Err(err) => {
            eprintln!("qme-harness wasm-bench FAILED: {err}");
            1
        }
    }
}

/// Executes all real `wasm32-unknown-unknown` binary size and `0 B` Grade-0 erasure checks.
pub fn run_wasm_bench(repo_root: &Path) -> Result<WasmBenchReport, String> {
    let total_start = Instant::now();
    let toolchain = check_wasm32_toolchain();
    if !toolchain.wasm32_unknown_unknown_installed {
        return Err(format!(
            "cannot run wasm-bench without `wasm32-unknown-unknown` target: {}",
            toolchain.detail
        ));
    }
    if !toolchain.gzip_available {
        return Err("cannot run wasm-bench without `gzip` CLI on PATH".to_string());
    }

    let tmp_dir = unique_temp_dir("wasm_bench")?;
    let result = run_wasm_bench_in_dir(repo_root, &toolchain, &tmp_dir, total_start);
    let _ = fs::remove_dir_all(&tmp_dir);
    result
}

/// Verifies exact native host execution parity between Core-QME emitted Rust and the
/// hand-written idiomatic safe Rust baselines across all 6 workloads in the combined module.
pub fn verify_six_workload_native_parity(repo_root: &Path) -> Result<String, String> {
    let tmp_dir = unique_temp_dir("wasm_parity")?;
    let res = verify_six_workload_native_parity_in_dir(repo_root, &tmp_dir);
    let _ = fs::remove_dir_all(&tmp_dir);
    res
}

fn verify_six_workload_native_parity_in_dir(
    repo_root: &Path,
    tmp_dir: &Path,
) -> Result<String, String> {
    let specs = six_workload_specs();
    let mut qme_mods = Vec::with_capacity(specs.len());
    let mut rust_mods = Vec::with_capacity(specs.len());

    for spec in &specs {
        let qme_src = fs::read_to_string(repo_root.join(spec.qme_rel_path))
            .map_err(|e| format!("failed to read `{}`: {e}", spec.qme_rel_path))?;
        let opts = RustCodegenOptions {
            int_width: spec.int_width,
            fold_comptime: true,
            emit_forbid_unsafe: true,
            overflow: qme_core::codegen_rust::OverflowMode::Trap,
            extern_linkage: Default::default(),
        };
        let emitted = emit_rust_from_source(&qme_src, &opts)
            .map_err(|e| format!("Core-QME codegen failed for `{}`: {e}", spec.qme_rel_path))?;
        qme_mods.push((spec.mod_name, emitted.rust_source));
        rust_mods.push((spec.mod_name, spec.rust_baseline.to_string()));
    }

    let combined_main = build_combined_driver_body(&specs, true);
    let qme_combined_rs = assemble_combined_crate(&qme_mods, &combined_main);
    let rust_combined_rs = assemble_combined_crate(&rust_mods, &combined_main);

    let qme_rs_path = tmp_dir.join("qme_combined_native.rs");
    let qme_bin_path = tmp_dir.join("qme_combined_native");
    let rust_rs_path = tmp_dir.join("rust_combined_native.rs");
    let rust_bin_path = tmp_dir.join("rust_combined_native");

    fs::write(&qme_rs_path, &qme_combined_rs)
        .map_err(|e| format!("write `{}`: {e}", qme_rs_path.display()))?;
    fs::write(&rust_rs_path, &rust_combined_rs)
        .map_err(|e| format!("write `{}`: {e}", rust_rs_path.display()))?;

    compile_native_o2(&qme_rs_path, &qme_bin_path)?;
    compile_native_o2(&rust_rs_path, &rust_bin_path)?;

    let qme_out = run_native_binary(&qme_bin_path)?;
    let rust_out = run_native_binary(&rust_bin_path)?;
    if qme_out != rust_out {
        return Err(format!(
            "native parity mismatch between Core-QME and Rust baseline combined 6-workload module:\n  QME : {qme_out}\n  Rust: {rust_out}"
        ));
    }
    Ok(qme_out)
}

fn run_wasm_bench_in_dir(
    repo_root: &Path,
    toolchain: &WasmToolchainStatus,
    tmp_dir: &Path,
    total_start: Instant,
) -> Result<WasmBenchReport, String> {
    let mut failures = Vec::new();

    // 0. Measure empty `fn main() {}` Wasm baseline (std/dlmalloc runtime floor).
    let empty_wasm_baseline = compile_wasm32_and_measure(
        tmp_dir,
        "empty_baseline",
        "#![forbid(unsafe_code)]\nfn main() {}\n",
    )?;

    // 1. Compile all 6 workloads individually AND combined into ONE multi-workload Wasm module.
    let specs = six_workload_specs();
    let mut workloads = Vec::with_capacity(specs.len());
    let mut qme_mods = Vec::with_capacity(specs.len());
    let mut rust_mods = Vec::with_capacity(specs.len());

    for spec in &specs {
        let qme_src = fs::read_to_string(repo_root.join(spec.qme_rel_path))
            .map_err(|e| format!("failed to read `{}`: {e}", spec.qme_rel_path))?;
        let opts = RustCodegenOptions {
            int_width: spec.int_width,
            fold_comptime: true,
            emit_forbid_unsafe: true,
            overflow: qme_core::codegen_rust::OverflowMode::Trap,
            extern_linkage: Default::default(),
        };
        let emitted = emit_rust_from_source(&qme_src, &opts)
            .map_err(|e| format!("Core-QME codegen failed for `{}`: {e}", spec.qme_rel_path))?;

        let single_main = build_single_driver_body(spec);
        let qme_single_rs =
            assemble_combined_crate(&[(spec.mod_name, emitted.rust_source.clone())], &single_main);
        let rust_single_rs = assemble_combined_crate(
            &[(spec.mod_name, spec.rust_baseline.to_string())],
            &single_main,
        );

        let qme_art =
            compile_wasm32_and_measure(tmp_dir, &format!("single_qme_{}", spec.name), &qme_single_rs)?;
        let rust_art = compile_wasm32_and_measure(
            tmp_dir,
            &format!("single_rust_{}", spec.name),
            &rust_single_rs,
        )?;

        if qme_art.code_section_bytes <= empty_wasm_baseline.code_section_bytes {
            failures.push(format!(
                "workload `{}` Wasm Code section ({} B) did not exceed empty baseline ({} B) — possible DCE",
                spec.name, qme_art.code_section_bytes, empty_wasm_baseline.code_section_bytes
            ));
        }

        workloads.push(make_comparison(
            spec.name,
            spec.qme_rel_path,
            int_width_label(spec.int_width),
            qme_art,
            rust_art,
        ));

        qme_mods.push((spec.mod_name, emitted.rust_source));
        rust_mods.push((spec.mod_name, spec.rust_baseline.to_string()));
    }

    // Combined 6-workload single `.wasm` module (mirroring `blood-benchmarks/benches/wasm`).
    let combined_main = build_combined_driver_body(&specs, false);
    let qme_combined_rs = assemble_combined_crate(&qme_mods, &combined_main);
    let rust_combined_rs = assemble_combined_crate(&rust_mods, &combined_main);

    let qme_combined_art =
        compile_wasm32_and_measure(tmp_dir, "combined_6_qme", &qme_combined_rs)?;
    let rust_combined_art =
        compile_wasm32_and_measure(tmp_dir, "combined_6_rust", &rust_combined_rs)?;

    if qme_combined_art.code_section_bytes <= empty_wasm_baseline.code_section_bytes {
        failures.push(format!(
            "combined 6-workload QME Wasm Code section ({} B) did not exceed empty baseline ({} B)",
            qme_combined_art.code_section_bytes, empty_wasm_baseline.code_section_bytes
        ));
    }

    let combined_6_workloads = make_comparison(
        "combined_6_workloads",
        "6-workload single module (sieve+fe25519+ntt+aes256+pdqsort+fannkuch)",
        "i64+i128",
        qme_combined_art,
        rust_combined_art,
    );

    // 2. Provable `0 B` Grade-0 Overhead in `.wasm`:
    //    (a) `examples/async_channel_l3.qme` (complete unmodified L0+L1+L2)
    //    (b) `examples/fe25519_mul.qme`
    let mut grade0_verifications = Vec::with_capacity(2);

    let channel_full = fs::read_to_string(repo_root.join("examples/async_channel_l3.qme"))
        .map_err(|e| format!("failed to read `examples/async_channel_l3.qme`: {e}"))?;
    let channel_main = r#"
// L0: ring buffer batch + demo
let demo = demo_async_channel_l3();
let (sent_sum, recv_sum, all_ok) = channel_l0_run_batch(
    std::hint::black_box(16_i64),
    std::hint::black_box(256_i64),
);
// L1: owned cooperative step (kept live past rustc -C lto=fat)
let (ch_l1, sr_l1) = channel_l1_owned_step(
    std::hint::black_box(channel_l0_new(std::hint::black_box(4_i64))),
    std::hint::black_box(42_i64),
);
// L2: colorless-async modal session (normal + abortive Cancel + LIFO defer, kept live past LTO)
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
__qme_extern_set_bool("channel_is_cancelled", true);
let mut c_abort = QmeDefaultHandler_Cancel::default();
let r_l2_abort = channel_l2_async_session(
    std::hint::black_box(10_i64),
    std::hint::black_box(20_i64),
    std::hint::black_box(channel_l0_new(4_i64)),
    std::hint::black_box(777_i64),
    &mut c_abort,
);
let mut acc: i64 = sent_sum ^ recv_sum ^ ch_l1.count;
if demo.0
    && demo.1
    && demo.2
    && all_ok
    && sr_l1 == SendResult::Ok
    && r_l2_norm == Ok(true)
    && r_l2_abort.is_err()
{
    acc ^= 1;
}
std::hint::black_box(acc);
"#;
    let g0_channel = verify_grade0_zero_byte_wasm(
        tmp_dir,
        "async_channel_l3 (full L0+L1+L2)",
        "examples/async_channel_l3.qme",
        &channel_full,
        channel_main,
        IntWidth::I64,
    )?;
    check_grade0_result(&g0_channel, &mut failures);
    grade0_verifications.push(g0_channel);

    let fe_src = fs::read_to_string(repo_root.join("examples/fe25519_mul.qme"))
        .map_err(|e| format!("failed to read `examples/fe25519_mul.qme`: {e}"))?;
    let fe_main = r#"
let (ok51, ok2625, ok42) = demo_multiarch_fe25519();
let r51 = std::hint::black_box(radix_x86_64_u64());
let a = std::hint::black_box(vec![9_i128, 1234567, 7654321, 99999, 42]);
let b = std::hint::black_box(vec![17_i128, 888888, 333333, 55555, 19]);
let prod = fe25519_reduce_canonical(&r51, fe25519_mul(&r51, &a, &b));
let mut acc: i128 = prod[0] ^ prod[4];
if ok51 && ok2625 && ok42 {
    acc ^= 1;
}
std::hint::black_box(acc);
"#;
    let g0_fe = verify_grade0_zero_byte_wasm(
        tmp_dir,
        "fe25519_mul",
        "examples/fe25519_mul.qme",
        &fe_src,
        fe_main,
        IntWidth::I128,
    )?;
    check_grade0_result(&g0_fe, &mut failures);
    grade0_verifications.push(g0_fe);

    // 3. Optional `#![no_std]` Wasm32 Profile (`--crate-type=cdylib` + isolated `__qme_runtime_tcb`
    //    allocator/panic shim; all user `.qme` modules strictly `#[forbid(unsafe_code)]`).
    //    Compared apples-to-apples against BOTH Rust `std` AND Rust `#![no_std]` compiled with the
    //    EXACT SAME `--crate-type=cdylib` flags and `extern "C"` entrypoints (zero `bin` vs `cdylib` skew).
    let no_std_empty_src = emit_wasm_no_std_crate(
        &[],
        "#[unsafe(no_mangle)]\npub extern \"C\" fn qme_noop() -> i64 { 0 }\n",
    );
    let no_std_empty_wasm_baseline = compile_wasm32_with_flags_and_measure(
        tmp_dir,
        "nostd_empty_baseline",
        &no_std_empty_src,
        WASM_NO_STD_RUSTC_FLAGS,
    )?;

    let mut no_std_workloads = Vec::with_capacity(specs.len());
    let mut no_std_qme_mods: Vec<(&str, String)> = Vec::with_capacity(specs.len());
    let mut no_std_rust_mods: Vec<(&str, String)> = Vec::with_capacity(specs.len());
    let mut std_cdylib_rust_mods: Vec<(&str, String)> = Vec::with_capacity(specs.len());

    for spec in &specs {
        let qme_src = fs::read_to_string(repo_root.join(spec.qme_rel_path))
            .map_err(|e| format!("failed to read `{}`: {e}", spec.qme_rel_path))?;
        let opts = RustCodegenOptions {
            int_width: spec.int_width,
            fold_comptime: true,
            emit_forbid_unsafe: true,
            overflow: qme_core::codegen_rust::OverflowMode::Trap,
            extern_linkage: Default::default(),
        };
        let emitted = emit_rust_no_std_from_source(&qme_src, &opts)
            .map_err(|e| format!("Core-QME no_std codegen failed for `{}`: {e}", spec.qme_rel_path))?;

        let rust_no_std_mod = format!("use alloc::{{vec, vec::Vec}};\n{}", spec.rust_baseline);
        let single_entry = build_single_no_std_cdylib_entry(spec);

        let qme_single_rs =
            emit_wasm_no_std_crate(&[(spec.mod_name, emitted.rust_source.as_str())], &single_entry);
        let rust_nostd_single_rs =
            emit_wasm_no_std_crate(&[(spec.mod_name, rust_no_std_mod.as_str())], &single_entry);
        let rust_std_cdylib_single_rs =
            assemble_std_cdylib_crate(&[(spec.mod_name, spec.rust_baseline)], &single_entry);

        let qme_art = compile_wasm32_with_flags_and_measure(
            tmp_dir,
            &format!("nostd_single_qme_{}", spec.name),
            &qme_single_rs,
            WASM_NO_STD_RUSTC_FLAGS,
        )?;
        let rust_nostd_art = compile_wasm32_with_flags_and_measure(
            tmp_dir,
            &format!("nostd_single_rust_{}", spec.name),
            &rust_nostd_single_rs,
            WASM_NO_STD_RUSTC_FLAGS,
        )?;
        let rust_std_cdylib_art = compile_wasm32_with_flags_and_measure(
            tmp_dir,
            &format!("std_cdylib_single_rust_{}", spec.name),
            &rust_std_cdylib_single_rs,
            WASM_NO_STD_RUSTC_FLAGS,
        )?;

        if qme_art.code_section_bytes <= no_std_empty_wasm_baseline.code_section_bytes {
            failures.push(format!(
                "no_std workload `{}` Wasm Code section ({} B) did not exceed no_std empty floor ({} B)",
                spec.name, qme_art.code_section_bytes, no_std_empty_wasm_baseline.code_section_bytes
            ));
        }

        no_std_workloads.push(make_no_std_comparison(
            spec.name,
            qme_art,
            rust_nostd_art,
            &rust_std_cdylib_art,
        ));
        no_std_qme_mods.push((spec.mod_name, emitted.rust_source));
        no_std_rust_mods.push((spec.mod_name, rust_no_std_mod));
        std_cdylib_rust_mods.push((spec.mod_name, spec.rust_baseline.to_string()));
    }

    let combined_no_std_entry = build_combined_no_std_cdylib_entry(&specs);
    let qme_mod_refs: Vec<(&str, &str)> = no_std_qme_mods
        .iter()
        .map(|(n, s)| (*n, s.as_str()))
        .collect();
    let rust_mod_refs: Vec<(&str, &str)> = no_std_rust_mods
        .iter()
        .map(|(n, s)| (*n, s.as_str()))
        .collect();
    let rust_std_mod_refs: Vec<(&str, &str)> = std_cdylib_rust_mods
        .iter()
        .map(|(n, s)| (*n, s.as_str()))
        .collect();
    let qme_combined_nostd_rs = emit_wasm_no_std_crate(&qme_mod_refs, &combined_no_std_entry);
    let rust_combined_nostd_rs = emit_wasm_no_std_crate(&rust_mod_refs, &combined_no_std_entry);
    let rust_combined_std_cdylib_rs =
        assemble_std_cdylib_crate(&rust_std_mod_refs, &combined_no_std_entry);

    let qme_combined_nostd_art = compile_wasm32_with_flags_and_measure(
        tmp_dir,
        "nostd_combined_6_qme",
        &qme_combined_nostd_rs,
        WASM_NO_STD_RUSTC_FLAGS,
    )?;
    let rust_combined_nostd_art = compile_wasm32_with_flags_and_measure(
        tmp_dir,
        "nostd_combined_6_rust",
        &rust_combined_nostd_rs,
        WASM_NO_STD_RUSTC_FLAGS,
    )?;
    let rust_combined_std_cdylib_art = compile_wasm32_with_flags_and_measure(
        tmp_dir,
        "std_cdylib_combined_6_rust",
        &rust_combined_std_cdylib_rs,
        WASM_NO_STD_RUSTC_FLAGS,
    )?;
    if qme_combined_nostd_art.code_section_bytes <= no_std_empty_wasm_baseline.code_section_bytes {
        failures.push(format!(
            "no_std combined 6-workload QME Wasm Code section ({} B) did not exceed no_std empty floor ({} B)",
            qme_combined_nostd_art.code_section_bytes, no_std_empty_wasm_baseline.code_section_bytes
        ));
    }
    let no_std_combined_6_workloads = make_no_std_comparison(
        "combined_6_workloads",
        qme_combined_nostd_art,
        rust_combined_nostd_art,
        &rust_combined_std_cdylib_art,
    );

    let fe_nostd_entry = r#"
#[unsafe(no_mangle)]
pub extern "C" fn run_fe25519_nostd() -> i64 {
    let (ok51, ok2625, ok42) = w_fe::demo_multiarch_fe25519();
    let r51 = core::hint::black_box(w_fe::radix_x86_64_u64());
    let a = core::hint::black_box(vec![9_i128, 1234567, 7654321, 99999, 42]);
    let b = core::hint::black_box(vec![17_i128, 888888, 333333, 55555, 19]);
    let prod = w_fe::fe25519_reduce_canonical(&r51, w_fe::fe25519_mul(&r51, &a, &b));
    let mut acc: i64 = (prod[0] ^ prod[4]) as i64;
    if ok51 && ok2625 && ok42 {
        acc ^= 1;
    }
    acc
}
"#;
    let no_std_grade0_fe25519 = verify_grade0_zero_byte_no_std_wasm(
        tmp_dir,
        "fe25519_mul (no_std)",
        "examples/fe25519_mul.qme",
        &fe_src,
        "w_fe",
        fe_nostd_entry,
        IntWidth::I128,
    )?;
    check_grade0_result(&no_std_grade0_fe25519, &mut failures);

    let all_passed = failures.is_empty();
    let elapsed_secs = round_f64(total_start.elapsed().as_secs_f64(), 3);

    Ok(WasmBenchReport {
        toolchain: toolchain.clone(),
        rustc_flags: WASM_RUSTC_FLAGS.join(" "),
        empty_wasm_baseline,
        workloads,
        combined_6_workloads,
        grade0_verifications,
        no_std_empty_wasm_baseline,
        no_std_workloads,
        no_std_combined_6_workloads,
        no_std_grade0_fe25519,
        all_passed,
        failures,
        elapsed_secs,
    })
}

fn check_grade0_result(v: &Grade0WasmVerification, failures: &mut Vec<String>) {
    if v.erased_obs_stmts == 0 {
        failures.push(format!(
            "Grade-0 check `{}` erased 0 obs statements (expected > 0)",
            v.workload
        ));
    }
    if !v.rust_sha256_identical {
        failures.push(format!(
            "Grade-0 check `{}` emitted different Rust SHA-256 with vs. without obs",
            v.workload
        ));
    }
    if v.raw_diff_bytes != 0 {
        failures.push(format!(
            "Grade-0 check `{}` raw .wasm diff = {} B (expected 0 B)",
            v.workload, v.raw_diff_bytes
        ));
    }
    if v.gzip_diff_bytes != 0 {
        failures.push(format!(
            "Grade-0 check `{}` gzip .wasm diff = {} B (expected 0 B)",
            v.workload, v.gzip_diff_bytes
        ));
    }
    if v.code_diff_bytes != 0 {
        failures.push(format!(
            "Grade-0 check `{}` Wasm Code section diff = {} B (expected 0 B)",
            v.workload, v.code_diff_bytes
        ));
    }
    if !v.wasm_sha256_identical {
        failures.push(format!(
            "Grade-0 check `{}` .wasm SHA-256 mismatch: with={} without={}",
            v.workload, v.with_obs.sha256_hex, v.without_obs.sha256_hex
        ));
    }
}

fn verify_grade0_zero_byte_wasm(
    tmp_dir: &Path,
    workload: &str,
    qme_file: &str,
    src_with_obs: &str,
    main_body: &str,
    int_width: IntWidth,
) -> Result<Grade0WasmVerification, String> {
    let has_code_obs = |s: &str| {
        s.lines()
            .map(str::trim_start)
            .any(|l| !l.starts_with("//") && l.contains("obs {"))
    };
    if !has_code_obs(src_with_obs) {
        return Err(format!(
            "expected at least one `obs {{ ... }}` block in `{qme_file}`"
        ));
    }
    let src_without_obs = strip_obs_lines(src_with_obs);
    if has_code_obs(&src_without_obs) {
        return Err(format!(
            "failed to strip all `obs {{ ... }}` statements from `{qme_file}`"
        ));
    }

    let opts = RustCodegenOptions {
        int_width,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted_with = emit_rust_binary_source(src_with_obs, main_body, &opts)
        .map_err(|e| format!("emit with obs `{qme_file}`: {e}"))?;
    let emitted_without = emit_rust_binary_source(&src_without_obs, main_body, &opts)
        .map_err(|e| format!("emit without obs `{qme_file}`: {e}"))?;

    let rust_sha256_identical = emitted_with.sha256_hex == emitted_without.sha256_hex
        && emitted_with.rust_source == emitted_without.rust_source;

    let slug = sanitize_tag(workload);
    let with_obs = compile_wasm32_and_measure(
        tmp_dir,
        &format!("g0_{slug}_with_obs"),
        &emitted_with.rust_source,
    )?;
    let without_obs = compile_wasm32_and_measure(
        tmp_dir,
        &format!("g0_{slug}_without_obs"),
        &emitted_without.rust_source,
    )?;

    let raw_diff_bytes = with_obs.raw_bytes.abs_diff(without_obs.raw_bytes);
    let gzip_diff_bytes = with_obs.gzip_bytes.abs_diff(without_obs.gzip_bytes);
    let code_diff_bytes = with_obs
        .code_section_bytes
        .abs_diff(without_obs.code_section_bytes);
    let wasm_sha256_identical = with_obs.sha256_hex == without_obs.sha256_hex;

    Ok(Grade0WasmVerification {
        workload: workload.to_string(),
        qme_file: qme_file.to_string(),
        erased_obs_stmts: emitted_with.erased_obs_stmts,
        with_obs,
        without_obs,
        raw_diff_bytes,
        gzip_diff_bytes,
        code_diff_bytes,
        rust_sha256_identical,
        wasm_sha256_identical,
    })
}

fn verify_grade0_zero_byte_no_std_wasm(
    tmp_dir: &Path,
    workload: &str,
    qme_file: &str,
    src_with_obs: &str,
    mod_name: &str,
    entry_body: &str,
    int_width: IntWidth,
) -> Result<Grade0WasmVerification, String> {
    let src_without_obs = strip_obs_lines(src_with_obs);
    let opts = RustCodegenOptions {
        int_width,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted_with = emit_rust_no_std_from_source(src_with_obs, &opts)
        .map_err(|e| format!("emit no_std with obs `{qme_file}`: {e}"))?;
    let emitted_without = emit_rust_no_std_from_source(&src_without_obs, &opts)
        .map_err(|e| format!("emit no_std without obs `{qme_file}`: {e}"))?;

    let rust_sha256_identical = emitted_with.sha256_hex == emitted_without.sha256_hex
        && emitted_with.rust_source == emitted_without.rust_source;

    let crate_with = emit_wasm_no_std_crate(&[(mod_name, emitted_with.rust_source.as_str())], entry_body);
    let crate_without =
        emit_wasm_no_std_crate(&[(mod_name, emitted_without.rust_source.as_str())], entry_body);

    let slug = sanitize_tag(workload);
    let with_obs = compile_wasm32_with_flags_and_measure(
        tmp_dir,
        &format!("g0_nostd_{slug}_with_obs"),
        &crate_with,
        WASM_NO_STD_RUSTC_FLAGS,
    )?;
    let without_obs = compile_wasm32_with_flags_and_measure(
        tmp_dir,
        &format!("g0_nostd_{slug}_without_obs"),
        &crate_without,
        WASM_NO_STD_RUSTC_FLAGS,
    )?;

    let raw_diff_bytes = with_obs.raw_bytes.abs_diff(without_obs.raw_bytes);
    let gzip_diff_bytes = with_obs.gzip_bytes.abs_diff(without_obs.gzip_bytes);
    let code_diff_bytes = with_obs
        .code_section_bytes
        .abs_diff(without_obs.code_section_bytes);
    let wasm_sha256_identical = with_obs.sha256_hex == without_obs.sha256_hex;

    Ok(Grade0WasmVerification {
        workload: workload.to_string(),
        qme_file: qme_file.to_string(),
        erased_obs_stmts: emitted_with.erased_obs_stmts,
        with_obs,
        without_obs,
        raw_diff_bytes,
        gzip_diff_bytes,
        code_diff_bytes,
        rust_sha256_identical,
        wasm_sha256_identical,
    })
}

/// Prints a concise, verbatim table report for `qme-harness wasm-bench`.
pub fn print_wasm_bench_report(report: &WasmBenchReport) {
    println!("==============================================================================================================");
    println!("  Core-QME M4 Real `wasm32-unknown-unknown` Binary Size & `0 B` Grade-0 Wasm Benchmark");
    println!("==============================================================================================================");
    println!("Toolchain         : {}", report.toolchain.detail);
    println!("rustc flags       : {}", report.rustc_flags);
    println!(
        "Empty Wasm floor  : raw={} B | gzip-9={} B | code_sec={} B (empty `fn main() {{}}`)",
        report.empty_wasm_baseline.raw_bytes,
        report.empty_wasm_baseline.gzip_bytes,
        report.empty_wasm_baseline.code_section_bytes
    );
    println!(
        "Empty no_std floor: raw={} B | gzip-9={} B | code_sec={} B (optional `#![no_std]` cdylib)",
        report.no_std_empty_wasm_baseline.raw_bytes,
        report.no_std_empty_wasm_baseline.gzip_bytes,
        report.no_std_empty_wasm_baseline.code_section_bytes
    );
    println!();
    println!("1. Core-QME (`std`) vs. Hand-Written Safe Rust (`std`) (`-C opt-level=z -C lto=fat -C panic=abort`)");
    println!(
        "{:<24} | {:>10} | {:>10} | {:>7} | {:>10} | {:>10} | {:>7} | {:>12}",
        "Workload",
        "QME raw B",
        "Rust raw B",
        "Raw x",
        "QME gz B",
        "Rust gz B",
        "Gz x",
        "Code B (Q/R)"
    );
    println!("{}", "-".repeat(110));
    for w in &report.workloads {
        println!(
            "{:<24} | {:>10} | {:>10} | {:>6.3}x | {:>10} | {:>10} | {:>6.3}x | {:>5}/{:<6}",
            w.name,
            w.qme.raw_bytes,
            w.rust_baseline.raw_bytes,
            w.raw_ratio,
            w.qme.gzip_bytes,
            w.rust_baseline.gzip_bytes,
            w.gzip_ratio,
            w.qme.code_section_bytes,
            w.rust_baseline.code_section_bytes
        );
    }
    println!("{}", "-".repeat(110));
    let c = &report.combined_6_workloads;
    println!(
        "{:<24} | {:>10} | {:>10} | {:>6.3}x | {:>10} | {:>10} | {:>6.3}x | {:>5}/{:<6}",
        c.name,
        c.qme.raw_bytes,
        c.rust_baseline.raw_bytes,
        c.raw_ratio,
        c.qme.gzip_bytes,
        c.rust_baseline.gzip_bytes,
        c.gzip_ratio,
        c.qme.code_section_bytes,
        c.rust_baseline.code_section_bytes
    );

    println!();
    println!("2. Optional `#![no_std]` Core-QME Wasm Profile vs. Default Rust `std` AND Rust `#![no_std]`");
    println!(
        "{:<24} | {:>10} | {:>9} | {:>9} | {:>9} | {:>10} | {:>11}",
        "Workload",
        "QME raw B",
        "QME gz B",
        "RustStdgz",
        "vsStd (x)",
        "RustNS gz",
        "vsNoStd (x)"
    );
    println!("{}", "-".repeat(110));
    for w in &report.no_std_workloads {
        println!(
            "{:<24} | {:>10} | {:>9} | {:>9} | {:>6.2}x sm | {:>9} | {:>10.3}x",
            w.name,
            w.qme_no_std.raw_bytes,
            w.qme_no_std.gzip_bytes,
            w.rust_std_gzip_bytes,
            w.gzip_smaller_vs_rust_std,
            w.rust_no_std.gzip_bytes,
            w.gzip_ratio_vs_rust_no_std
        );
    }
    println!("{}", "-".repeat(110));
    let nc = &report.no_std_combined_6_workloads;
    println!(
        "{:<24} | {:>10} | {:>9} | {:>9} | {:>6.2}x sm | {:>9} | {:>10.3}x",
        nc.name,
        nc.qme_no_std.raw_bytes,
        nc.qme_no_std.gzip_bytes,
        nc.rust_std_gzip_bytes,
        nc.gzip_smaller_vs_rust_std,
        nc.rust_no_std.gzip_bytes,
        nc.gzip_ratio_vs_rust_no_std
    );

    println!();
    println!("3. Provable `0 B` Grade-0 (`obs {{ #probe(...); }}`) Overhead in `.wasm` (`std` + `#![no_std]`)");
    println!(
        "{:<24} | {:>7} | {:>10} | {:>10} | {:>8} | {:>8} | {:>10} | {:>16}",
        "Workload",
        "Erased",
        "With obs B",
        "No obs B",
        "Raw diff",
        "Gz diff",
        "SHA256 eq",
        ".wasm SHA256[..16]"
    );
    println!("{}", "-".repeat(110));
    for g in report
        .grade0_verifications
        .iter()
        .chain(core::iter::once(&report.no_std_grade0_fe25519))
    {
        let short_sha: String = g.with_obs.sha256_hex.chars().take(16).collect();
        println!(
            "{:<24} | {:>7} | {:>10} | {:>10} | {:>6} B | {:>6} B | {:>10} | {:>16}",
            g.workload,
            g.erased_obs_stmts,
            g.with_obs.raw_bytes,
            g.without_obs.raw_bytes,
            g.raw_diff_bytes,
            g.gzip_diff_bytes,
            if g.wasm_sha256_identical && g.rust_sha256_identical {
                "IDENTICAL"
            } else {
                "MISMATCH"
            },
            short_sha
        );
    }

    println!("==============================================================================================================");
    if report.all_passed {
        println!(
            "WASM BENCH: PASS — std combined={} B gz ({:.3}x Rust) | no_std combined={} B raw / {} B gz ({:.2}x smaller than Rust std, {:.3}x Rust no_std) | Grade-0 diff=0 B ({:.2}s)",
            c.qme.gzip_bytes,
            c.gzip_ratio,
            nc.qme_no_std.raw_bytes,
            nc.qme_no_std.gzip_bytes,
            nc.gzip_smaller_vs_rust_std,
            nc.gzip_ratio_vs_rust_no_std,
            report.elapsed_secs
        );
    } else {
        eprintln!(
            "WASM BENCH: FAIL — {} violation(s):",
            report.failures.len()
        );
        for f in &report.failures {
            eprintln!("  - {f}");
        }
    }
    println!("==============================================================================================================");
}

// ============================================================================
// Compilation, Deterministic `.wasm` Measurement, & Pure-Rust Wasm Section Parser
// ============================================================================

fn unique_temp_dir(tag: &str) -> Result<PathBuf, String> {
    let seq = WASM_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("qme_m4_{tag}_{pid}_{seq}"));
    fs::create_dir_all(&dir)
        .map_err(|e| format!("failed to create temp dir `{}`: {e}", dir.display()))?;
    Ok(dir)
}

fn sanitize_tag(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn compile_wasm32_and_measure(
    parent_dir: &Path,
    case_tag: &str,
    rust_source: &str,
) -> Result<WasmArtifactSize, String> {
    compile_wasm32_with_flags_and_measure(parent_dir, case_tag, rust_source, WASM_RUSTC_FLAGS)
}

fn compile_wasm32_with_flags_and_measure(
    parent_dir: &Path,
    case_tag: &str,
    rust_source: &str,
    flags: &[&str],
) -> Result<WasmArtifactSize, String> {
    // Isolate each case in its own directory and pass the fixed relative filename `module.rs`
    // plus `--remap-path-prefix` so temp paths never perturb panic strings or `.wasm` hashes.
    let case_dir = parent_dir.join(case_tag);
    fs::create_dir_all(&case_dir)
        .map_err(|e| format!("failed to create case dir `{}`: {e}", case_dir.display()))?;
    let rs_path = case_dir.join("module.rs");
    let wasm_path = case_dir.join("module.wasm");
    fs::write(&rs_path, rust_source)
        .map_err(|e| format!("failed to write `{}`: {e}", rs_path.display()))?;

    let remap = format!("{}=/qme-wasm", case_dir.display());
    let out = Command::new("rustc")
        .current_dir(&case_dir)
        .args(flags)
        .arg("--remap-path-prefix")
        .arg(&remap)
        .args(["-o", "module.wasm", "module.rs"])
        .output()
        .map_err(|e| format!("failed to spawn `rustc` for wasm32 build `{case_tag}`: {e}"))?;

    if !out.status.success() {
        return Err(format!(
            "rustc wasm32 build failed for `{case_tag}`:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }

    let wasm_bytes = fs::read(&wasm_path)
        .map_err(|e| format!("failed to read `{}`: {e}", wasm_path.display()))?;
    let code_section_bytes = parse_wasm_code_section_bytes(&wasm_bytes)?;
    let gzip_bytes = measure_gzip9_bytes(&wasm_bytes)?;
    let sha256_hex = sha256_hex_bytes(&wasm_bytes);

    Ok(WasmArtifactSize {
        raw_bytes: wasm_bytes.len() as u64,
        gzip_bytes,
        code_section_bytes,
        sha256_hex,
    })
}

/// Validates the 8-byte WebAssembly binary magic/version header and extracts the exact
/// payload length in bytes of the Code section (`section_id == 10`).
pub fn parse_wasm_code_section_bytes(wasm_bytes: &[u8]) -> Result<u64, String> {
    if wasm_bytes.len() < 8 || &wasm_bytes[0..8] != b"\0asm\x01\x00\x00\x00" {
        return Err(format!(
            "invalid WebAssembly binary header (len={})",
            wasm_bytes.len()
        ));
    }
    let mut pos = 8usize;
    let mut code_bytes = 0u64;
    while pos < wasm_bytes.len() {
        let sec_id = wasm_bytes[pos];
        pos += 1;
        let (sec_len, consumed) = decode_leb128_u32(&wasm_bytes[pos..])?;
        pos += consumed;
        let sec_len_usize = sec_len as usize;
        if pos
            .checked_add(sec_len_usize)
            .is_none_or(|end| end > wasm_bytes.len())
        {
            return Err(format!(
                "truncated WebAssembly section id={sec_id} len={sec_len} at offset {pos}"
            ));
        }
        if sec_id == 10 {
            code_bytes += u64::from(sec_len);
        }
        pos += sec_len_usize;
    }
    Ok(code_bytes)
}

fn decode_leb128_u32(slice: &[u8]) -> Result<(u32, usize), String> {
    let mut result = 0u32;
    let mut shift = 0u32;
    for (idx, &byte) in slice.iter().enumerate().take(5) {
        result |= u32::from(byte & 0x7F) << shift;
        if byte & 0x80 == 0 {
            return Ok((result, idx + 1));
        }
        shift += 7;
    }
    Err("malformed LEB128 u32 in WebAssembly section header".to_string())
}

fn measure_gzip9_bytes(data: &[u8]) -> Result<u64, String> {
    let mut child = Command::new("gzip")
        .args(["-9", "-n", "-c"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn `gzip -9 -n -c`: {e}"))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(data)
            .map_err(|e| format!("failed to write to `gzip` stdin: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed to wait on `gzip`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`gzip -9 -n -c` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(out.stdout.len() as u64)
}

fn sha256_hex_bytes(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn compile_native_o2(rs_path: &Path, bin_path: &Path) -> Result<(), String> {
    let out = Command::new("rustc")
        .args(["-C", "opt-level=2", "--edition=2024", "-o"])
        .arg(bin_path)
        .arg(rs_path)
        .output()
        .map_err(|e| format!("failed to spawn native `rustc`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "native rustc parity build failed for `{}`:\nstdout:\n{}\nstderr:\n{}",
            rs_path.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

fn run_native_binary(bin_path: &Path) -> Result<String, String> {
    let out = Command::new(bin_path)
        .output()
        .map_err(|e| format!("failed to run `{}`: {e}", bin_path.display()))?;
    if !out.status.success() {
        return Err(format!(
            "native parity binary `{}` exited non-zero:\nstdout:\n{}\nstderr:\n{}",
            bin_path.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn strip_obs_lines(src: &str) -> String {
    src.lines()
        .filter(|line| !line.trim_start().starts_with("obs {"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n"
}

fn int_width_label(w: IntWidth) -> &'static str {
    match w {
        IntWidth::I64 => "i64",
        IntWidth::I128 => "i128",
    }
}

fn round_f64(val: f64, decimals: u32) -> f64 {
    let factor = 10_f64.powi(decimals as i32);
    (val * factor).round() / factor
}

fn make_comparison(
    name: &str,
    qme_file: &str,
    int_width: &str,
    qme: WasmArtifactSize,
    rust_baseline: WasmArtifactSize,
) -> WasmWorkloadComparison {
    let raw_ratio = round_f64(qme.raw_bytes as f64 / rust_baseline.raw_bytes.max(1) as f64, 4);
    let gzip_ratio = round_f64(
        qme.gzip_bytes as f64 / rust_baseline.gzip_bytes.max(1) as f64,
        4,
    );
    let code_ratio = round_f64(
        qme.code_section_bytes as f64 / rust_baseline.code_section_bytes.max(1) as f64,
        4,
    );
    WasmWorkloadComparison {
        name: name.to_string(),
        qme_file: qme_file.to_string(),
        int_width: int_width.to_string(),
        qme,
        rust_baseline,
        raw_ratio,
        gzip_ratio,
        code_ratio,
    }
}

fn make_no_std_comparison(
    name: &str,
    qme_no_std: WasmArtifactSize,
    rust_no_std: WasmArtifactSize,
    rust_std: &WasmArtifactSize,
) -> NoStdWasmComparison {
    let gzip_ratio_vs_rust_std = round_f64(
        qme_no_std.gzip_bytes as f64 / rust_std.gzip_bytes.max(1) as f64,
        4,
    );
    let gzip_smaller_vs_rust_std = round_f64(
        rust_std.gzip_bytes as f64 / qme_no_std.gzip_bytes.max(1) as f64,
        4,
    );
    let gzip_ratio_vs_rust_no_std = round_f64(
        qme_no_std.gzip_bytes as f64 / rust_no_std.gzip_bytes.max(1) as f64,
        4,
    );
    NoStdWasmComparison {
        name: name.to_string(),
        qme_no_std,
        rust_no_std,
        rust_std_raw_bytes: rust_std.raw_bytes,
        rust_std_gzip_bytes: rust_std.gzip_bytes,
        gzip_ratio_vs_rust_std,
        gzip_smaller_vs_rust_std,
        gzip_ratio_vs_rust_no_std,
    }
}

fn build_single_no_std_cdylib_entry(spec: &WasmWorkloadSpec) -> String {
    let body = spec
        .driver_snippet
        .replace("std::hint::black_box", "core::hint::black_box");
    format!(
        "#[unsafe(no_mangle)]\npub extern \"C\" fn run_bench() -> i64 {{\n    let mut digest: i64 = 0;\n{body}\n    digest\n}}\n"
    )
}

fn build_combined_no_std_cdylib_entry(specs: &[WasmWorkloadSpec]) -> String {
    let mut out = String::from(
        "#[unsafe(no_mangle)]\npub extern \"C\" fn run_all() -> i64 {\n    let mut digest: i64 = 0;\n",
    );
    for spec in specs {
        let body = spec
            .driver_snippet
            .replace("std::hint::black_box", "core::hint::black_box");
        out.push_str(&body);
        out.push('\n');
    }
    out.push_str("    digest\n}\n");
    out
}

fn assemble_std_cdylib_crate(modules: &[(&str, &str)], entry_body: &str) -> String {
    let mut out = String::with_capacity(32 * 1024);
    out.push_str("#![allow(dead_code, unused_variables, unused_parens, unused_mut, unreachable_code, clippy::all)]\n\n");
    for (mod_name, body) in modules {
        out.push_str("#[forbid(unsafe_code)]\n");
        let _ = writeln!(out, "pub mod {mod_name} {{");
        for line in body.lines() {
            let trimmed = line.trim();
            if trimmed == "#![forbid(unsafe_code)]" || trimmed.starts_with("#![allow(") {
                continue;
            }
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("}\n\n");
    }
    out.push_str(entry_body);
    if !entry_body.ends_with('\n') {
        out.push('\n');
    }
    out
}

// ============================================================================
// 6-Workload Multi-Module Specification & Faithful Hand-Written Safe Rust Baselines
// ============================================================================

struct WasmWorkloadSpec {
    name: &'static str,
    mod_name: &'static str,
    qme_rel_path: &'static str,
    int_width: IntWidth,
    driver_snippet: &'static str,
    rust_baseline: &'static str,
}

fn assemble_combined_crate(modules: &[(&str, String)], main_body: &str) -> String {
    let mut out = String::with_capacity(32 * 1024);
    out.push_str("#![forbid(unsafe_code)]\n");
    out.push_str("#![allow(dead_code, unused_variables, unused_parens, unused_mut, unreachable_code, clippy::all)]\n\n");
    for (mod_name, body) in modules {
        let _ = writeln!(out, "mod {mod_name} {{");
        for line in body.lines() {
            // Crate-level `#![forbid(unsafe_code)]` already applies to every inline module.
            let trimmed = line.trim();
            if trimmed == "#![forbid(unsafe_code)]" || trimmed.starts_with("#![allow(") {
                continue;
            }
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("}\n\n");
    }
    out.push_str("fn main() {\n");
    for line in main_body.lines() {
        if line.is_empty() {
            out.push('\n');
        } else {
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
    }
    out.push_str("}\n");
    out
}

fn build_single_driver_body(spec: &WasmWorkloadSpec) -> String {
    format!(
        "let mut digest: i64 = 0;\n{}\nstd::hint::black_box(digest);",
        spec.driver_snippet
    )
}

fn build_combined_driver_body(specs: &[WasmWorkloadSpec], print_for_parity: bool) -> String {
    let mut out = String::from("let mut digest: i64 = 0;\n");
    for spec in specs {
        out.push_str(spec.driver_snippet);
        out.push('\n');
    }
    if print_for_parity {
        out.push_str("println!(\"{digest}\");");
    } else {
        out.push_str("std::hint::black_box(digest);");
    }
    out
}

fn six_workload_specs() -> Vec<WasmWorkloadSpec> {
    vec![
        WasmWorkloadSpec {
            name: "sieve_of_eratosthenes",
            mod_name: "w_sieve",
            qme_rel_path: "examples/sieve_of_eratosthenes.qme",
            int_width: IntWidth::I64,
            driver_snippet: r#"{
    let n: i64 = std::hint::black_box(1024_i64);
    let flags = w_sieve::sieve_inplace(n);
    let mut count: i64 = 0;
    for i in 0..n {
        if flags[i as usize] {
            count += 1;
        }
    }
    digest = digest.wrapping_mul(31).wrapping_add(count);
}"#,
            rust_baseline: RUST_SIEVE_BASELINE,
        },
        WasmWorkloadSpec {
            name: "fe25519_mul",
            mod_name: "w_fe25519",
            qme_rel_path: "examples/fe25519_mul.qme",
            int_width: IntWidth::I128,
            driver_snippet: r#"{
    let r51 = std::hint::black_box(w_fe25519::radix_x86_64_u64());
    let mut nine = vec![0_i128; 5];
    nine[0] = std::hint::black_box(9_i128);
    let inv = w_fe25519::fe25519_inv(&r51, &nine);
    let prod = w_fe25519::fe25519_mul(&r51, &nine, &inv);
    let ok = w_fe25519::is_one(&r51, prod);
    let r10 = std::hint::black_box(w_fe25519::radix_avx2_wasm32());
    let mut a10 = vec![0_i128; 10];
    a10[0] = std::hint::black_box(9_i128);
    let sq10 = w_fe25519::fe25519_reduce_canonical(&r10, w_fe25519::fe25519_sq(&r10, &a10));
    let fold = (sq10[0] as i64) ^ (if ok { 1 } else { 0 });
    digest = digest.wrapping_mul(31).wrapping_add(fold);
}"#,
            rust_baseline: RUST_FE25519_BASELINE,
        },
        WasmWorkloadSpec {
            name: "ntt_kyber",
            mod_name: "w_ntt",
            qme_rel_path: "examples/ntt_kyber.qme",
            int_width: IntWidth::I64,
            driver_snippet: r#"{
    let q: i64 = std::hint::black_box(3329_i64);
    let psi: i64 = w_ntt::mod_pow(std::hint::black_box(17_i64), 16, q);
    let mut a = vec![0_i64; 8];
    let mut b = vec![0_i64; 8];
    for i in 0..8_i64 {
        a[i as usize] = (i * 317 + 19) % q;
        b[i as usize] = (i * 521 + 7) % q;
    }
    let a = std::hint::black_box(a);
    let b = std::hint::black_box(b);
    let c0 = w_ntt::poly_mul_ntt(&a, &b, q, psi, 3, std::hint::black_box(0));
    let c1 = w_ntt::poly_mul_ntt(&a, &b, q, psi, 3, std::hint::black_box(1));
    let c2 = w_ntt::poly_mul_ntt(&a, &b, q, psi, 3, std::hint::black_box(2));
    let mut fold: i64 = 0;
    for i in 0..8 {
        fold = fold.wrapping_mul(17).wrapping_add(c0[i] ^ c1[i] ^ c2[i]);
    }
    digest = digest.wrapping_mul(31).wrapping_add(fold);
}"#,
            rust_baseline: RUST_NTT_KYBER_BASELINE,
        },
        WasmWorkloadSpec {
            name: "aes256_consttime",
            mod_name: "w_aes256",
            qme_rel_path: "examples/aes256_consttime.qme",
            int_width: IntWidth::I64,
            driver_snippet: r#"{
    let mut key = vec![0_i64; 32];
    for i in 0..32_i64 {
        key[i as usize] = i;
    }
    let mut pt = vec![0_i64; 16];
    for i in 0..16_i64 {
        pt[i as usize] = i * 0x11;
    }
    let key = std::hint::black_box(key);
    let pt = std::hint::black_box(pt);
    let rk = w_aes256::aes256_expand_key(&key);
    let ct_spec = w_aes256::aes256_encrypt_block_spec(&rk, &pt);
    let ct_bs = w_aes256::aes256_encrypt_bitsliced_ct(&key, &pt, std::hint::black_box(1));
    let mut fold: i64 = 0;
    for i in 0..16 {
        fold = fold.wrapping_mul(257).wrapping_add(ct_spec[i] ^ (ct_bs[i] << 1));
    }
    digest = digest.wrapping_mul(31).wrapping_add(fold);
}"#,
            rust_baseline: RUST_AES256_BASELINE,
        },
        WasmWorkloadSpec {
            name: "pdqsort_inplace_slices",
            mod_name: "w_pdqsort",
            qme_rel_path: "examples/pdqsort_inplace_slices.qme",
            int_width: IntWidth::I64,
            driver_snippet: r#"{
    let n: i64 = std::hint::black_box(64_i64);
    let mut seed: u64 = std::hint::black_box(0x9E37_79B9_7F4A_7C15_u64);
    let mut arr = Vec::with_capacity(n as usize);
    for _ in 0..n {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        arr.push((seed as i64) >> 16);
    }
    let sorted = w_pdqsort::quicksort_range(arr, 0, n - 1);
    let ok = w_pdqsort::is_sorted_checked(&sorted);
    let fold = sorted[0] ^ sorted[(n / 2) as usize] ^ sorted[(n - 1) as usize] ^ (if ok { 1 } else { 0 });
    digest = digest.wrapping_mul(31).wrapping_add(fold);
}"#,
            rust_baseline: RUST_PDQSORT_BASELINE,
        },
        WasmWorkloadSpec {
            name: "clbg_fannkuch",
            mod_name: "w_fannkuch",
            qme_rel_path: "examples/clbg_fannkuch.qme",
            int_width: IntWidth::I64,
            driver_snippet: r#"{
    let (chk, max_flips) = w_fannkuch::fannkuch_redux(std::hint::black_box(7_i64));
    digest = digest.wrapping_mul(31).wrapping_add(chk ^ (max_flips << 8));
}"#,
            rust_baseline: RUST_FANNKUCH_BASELINE,
        },
    ]
}

const RUST_SIEVE_BASELINE: &str = r#"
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
        if flags[p as usize] {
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

const RUST_FE25519_BASELINE: &str = r#"
#[inline(always)]
fn carry_split(x: i128, w: i128) -> (i128, i128) {
    let wu = w as u32;
    let mask = (1_i128).wrapping_shl(wu).wrapping_sub(1_i128);
    (x & mask, x >> wu)
}

pub fn radix_x86_64_u64() -> Vec<i128> {
    vec![51_i128; 5]
}

pub fn radix_avx2_wasm32() -> Vec<i128> {
    let mut w = vec![25_i128; 10];
    for i in 0..5 {
        w[2 * i] = 26;
    }
    w
}

pub fn radix_offsets(radix: &[i128]) -> Vec<i128> {
    let k = radix.len();
    let mut offs = vec![0_i128; k];
    let mut acc = 0_i128;
    for i in 0..k {
        offs[i] = acc;
        acc += radix[i];
    }
    offs
}

pub fn pow2_factor(exp: i128) -> i128 {
    let mut v = 1_i128;
    for _ in 0..exp {
        v *= 2;
    }
    v
}

pub fn fe25519_carry_pass(radix: &[i128], mut h: Vec<i128>) -> Vec<i128> {
    let k = radix.len();
    for i in 0..k {
        let (lo, hi) = carry_split(h[i], radix[i]);
        h[i] = lo;
        if i + 1 < k {
            h[i + 1] += hi;
        } else {
            h[0] += hi * 19;
        }
    }
    let (lo0, hi0) = carry_split(h[0], radix[0]);
    h[0] = lo0;
    h[1] += hi0;
    h
}

pub fn fe25519_mul(radix: &[i128], a: &[i128], b: &[i128]) -> Vec<i128> {
    let k = radix.len();
    let offsets = radix_offsets(radix);
    let mut acc = vec![0_i128; k];
    for i in 0..k {
        for j in 0..k {
            let prod = a[i] * b[j];
            if i + j < k {
                let idx = i + j;
                let align = (offsets[i] + offsets[j]) - offsets[idx];
                let scale = pow2_factor(align);
                acc[idx] += prod * scale;
            } else {
                let idx = i + j - k;
                let align = (offsets[i] + offsets[j] - 255) - offsets[idx];
                let fold_scale = 19 * pow2_factor(align);
                acc[idx] += prod * fold_scale;
            }
        }
    }
    fe25519_carry_pass(radix, acc)
}

pub fn fe25519_sq(radix: &[i128], a: &[i128]) -> Vec<i128> {
    fe25519_mul(radix, a, a)
}

pub fn fe25519_reduce_canonical(radix: &[i128], raw: Vec<i128>) -> Vec<i128> {
    let k = radix.len();
    let mut h = fe25519_carry_pass(radix, raw);
    let mut q = 19_i128;
    for i in 0..k {
        let (_, hi) = carry_split(h[i] + q, radix[i]);
        q = hi;
    }
    let mut carry = 19 * q;
    for i in 0..k {
        let (lo, hi) = carry_split(h[i] + carry, radix[i]);
        h[i] = lo;
        carry = hi;
    }
    h
}

pub fn fe25519_pow2k(radix: &[i128], mut r: Vec<i128>, steps: i128) -> Vec<i128> {
    for _ in 0..steps {
        r = fe25519_sq(radix, &r);
    }
    r
}

pub fn fe25519_inv(radix: &[i128], z: &[i128]) -> Vec<i128> {
    let z2 = fe25519_sq(radix, z);
    let z9 = fe25519_mul(radix, &fe25519_pow2k(radix, z2.clone(), 2), z);
    let z11 = fe25519_mul(radix, &z9, &z2);
    let z_5_0 = fe25519_mul(radix, &fe25519_sq(radix, &z11), &z9);
    let z_10_0 = fe25519_mul(radix, &fe25519_pow2k(radix, z_5_0.clone(), 5), &z_5_0);
    let z_20_0 = fe25519_mul(radix, &fe25519_pow2k(radix, z_10_0.clone(), 10), &z_10_0);
    let z_40_0 = fe25519_mul(radix, &fe25519_pow2k(radix, z_20_0.clone(), 20), &z_20_0);
    let z_50_0 = fe25519_mul(radix, &fe25519_pow2k(radix, z_40_0, 10), &z_10_0);
    let z_100_0 = fe25519_mul(radix, &fe25519_pow2k(radix, z_50_0.clone(), 50), &z_50_0);
    let z_200_0 = fe25519_mul(radix, &fe25519_pow2k(radix, z_100_0.clone(), 100), &z_100_0);
    let z_250_0 = fe25519_mul(radix, &fe25519_pow2k(radix, z_200_0, 50), &z_50_0);
    let z_255_21 = fe25519_mul(radix, &fe25519_pow2k(radix, z_250_0, 5), &z11);
    fe25519_reduce_canonical(radix, z_255_21)
}

pub fn is_one(radix: &[i128], raw: Vec<i128>) -> bool {
    let c = fe25519_reduce_canonical(radix, raw);
    c[0] == 1 && c[1..].iter().all(|&x| x == 0)
}
"#;

const RUST_NTT_KYBER_BASELINE: &str = r#"
#[inline(always)]
fn carry_split(x: i64, w: i64) -> (i64, i64) {
    let wu = w as u32;
    let mask = (1_i64).wrapping_shl(wu).wrapping_sub(1_i64);
    (x & mask, x >> wu)
}

pub fn mod_norm(x: i64, q: i64) -> i64 {
    let r = x % q;
    if r < 0 { r + q } else { r }
}

pub fn mod_pow(base: i64, exp: i64, q: i64) -> i64 {
    let mut result = 1_i64;
    let mut b = mod_norm(base, q);
    let mut e = exp;
    while e > 0 {
        if e % 2 == 1 {
            result = (result * b) % q;
        }
        b = (b * b) % q;
        e /= 2;
    }
    result
}

pub fn mod_inv_prime(a: i64, q: i64) -> i64 {
    mod_pow(a, q - 2, q)
}

pub fn barrett_mu(q: i64, k: i64) -> i64 {
    let mut p = 1_i64;
    for _ in 0..k {
        p *= 2;
    }
    p / q
}

pub fn montgomery_q_inv(q: i64, r: i64) -> i64 {
    let mut mod_r = 1_i64;
    for _ in 0..r {
        mod_r *= 2;
    }
    let mut inv = 1_i64;
    for _ in 0..6 {
        inv = (inv * (2 - q * inv)) % mod_r;
        if inv < 0 {
            inv += mod_r;
        }
    }
    (mod_r - inv) % mod_r
}

pub fn montgomery_r2(q: i64, r: i64) -> i64 {
    let mut two_r = 1_i64;
    for _ in 0..r {
        two_r = (two_r * 2) % q;
    }
    (two_r * two_r) % q
}

pub fn reduce_barrett(x: i64, q: i64, k: i64, mu: i64) -> i64 {
    let (_, hi) = carry_split(x * mu, k);
    let mut r = x - hi * q;
    if r >= q {
        r -= q;
    }
    if r >= q {
        r -= q;
    }
    r
}

pub fn reduce_montgomery(t: i64, q: i64, r: i64, q_inv: i64) -> i64 {
    let (low_t, _) = carry_split(t, r);
    let (m, _) = carry_split(low_t * q_inv, r);
    let (_, mut u) = carry_split(t + m * q, r);
    if u >= q {
        u -= q;
    }
    u
}

pub fn mod_mul_poly(
    a: i64,
    b: i64,
    q: i64,
    red_mode: i64,
    k_or_r: i64,
    aux: i64,
    r2_mod_q: i64,
) -> i64 {
    let prod = a * b;
    if red_mode == 0 {
        return mod_norm(prod, q);
    }
    if red_mode == 1 {
        return reduce_barrett(prod, q, k_or_r, aux);
    }
    let mont_ab = reduce_montgomery(prod, q, k_or_r, aux);
    reduce_montgomery(mont_ab * r2_mod_q, q, k_or_r, aux)
}

pub fn bit_reverse(x: i64, log_n: i64) -> i64 {
    let mut v = x;
    let mut rev = 0_i64;
    for _ in 0..log_n {
        rev = rev * 2 + (v % 2);
        v /= 2;
    }
    rev
}

pub fn ntt_forward(
    input: &[i64],
    q: i64,
    psi: i64,
    log_n: i64,
    red_mode: i64,
    k_or_r: i64,
    aux: i64,
    r2_mod_q: i64,
) -> Vec<i64> {
    let n = input.len() as i64;
    let mut a = vec![0_i64; n as usize];
    let mut psi_pow = 1_i64;
    for i in 0..n {
        let br = bit_reverse(i, log_n);
        let twisted = mod_mul_poly(
            mod_norm(input[i as usize], q),
            psi_pow,
            q,
            red_mode,
            k_or_r,
            aux,
            r2_mod_q,
        );
        a[br as usize] = twisted;
        psi_pow = mod_mul_poly(psi_pow, psi, q, red_mode, k_or_r, aux, r2_mod_q);
    }

    let root_w = mod_mul_poly(psi, psi, q, red_mode, k_or_r, aux, r2_mod_q);
    let mut len = 2_i64;
    while len <= n {
        let half = len / 2;
        let wlen = mod_pow(root_w, n / len, q);
        let mut start = 0_i64;
        while start < n {
            let mut w = 1_i64;
            for j in 0..half {
                let u = a[(start + j) as usize];
                let v = mod_mul_poly(
                    a[(start + j + half) as usize],
                    w,
                    q,
                    red_mode,
                    k_or_r,
                    aux,
                    r2_mod_q,
                );
                let mut s = u + v;
                if s >= q {
                    s -= q;
                }
                let mut d = u - v;
                if d < 0 {
                    d += q;
                }
                a[(start + j) as usize] = s;
                a[(start + j + half) as usize] = d;
                w = mod_mul_poly(w, wlen, q, red_mode, k_or_r, aux, r2_mod_q);
            }
            start += len;
        }
        len *= 2;
    }
    a
}

pub fn ntt_inverse(
    spec_in: &[i64],
    q: i64,
    psi: i64,
    log_n: i64,
    red_mode: i64,
    k_or_r: i64,
    aux: i64,
    r2_mod_q: i64,
) -> Vec<i64> {
    let n = spec_in.len() as i64;
    let mut a = vec![0_i64; n as usize];
    for i in 0..n {
        let br = bit_reverse(i, log_n);
        a[br as usize] = mod_norm(spec_in[i as usize], q);
    }

    let psi_inv = mod_inv_prime(psi, q);
    let omega_inv = mod_mul_poly(psi_inv, psi_inv, q, red_mode, k_or_r, aux, r2_mod_q);
    let mut len = 2_i64;
    while len <= n {
        let half = len / 2;
        let wlen = mod_pow(omega_inv, n / len, q);
        let mut start = 0_i64;
        while start < n {
            let mut w = 1_i64;
            for j in 0..half {
                let u = a[(start + j) as usize];
                let v = mod_mul_poly(
                    a[(start + j + half) as usize],
                    w,
                    q,
                    red_mode,
                    k_or_r,
                    aux,
                    r2_mod_q,
                );
                let mut s = u + v;
                if s >= q {
                    s -= q;
                }
                let mut d = u - v;
                if d < 0 {
                    d += q;
                }
                a[(start + j) as usize] = s;
                a[(start + j + half) as usize] = d;
                w = mod_mul_poly(w, wlen, q, red_mode, k_or_r, aux, r2_mod_q);
            }
            start += len;
        }
        len *= 2;
    }

    let n_inv = mod_inv_prime(n, q);
    let mut psi_inv_pow = 1_i64;
    for i in 0..n {
        let scaled = mod_mul_poly(a[i as usize], n_inv, q, red_mode, k_or_r, aux, r2_mod_q);
        let untwisted = mod_mul_poly(scaled, psi_inv_pow, q, red_mode, k_or_r, aux, r2_mod_q);
        a[i as usize] = untwisted;
        psi_inv_pow = mod_mul_poly(psi_inv_pow, psi_inv, q, red_mode, k_or_r, aux, r2_mod_q);
    }
    a
}

pub fn poly_mul_ntt(
    a: &[i64],
    b: &[i64],
    q: i64,
    psi: i64,
    log_n: i64,
    red_mode: i64,
) -> Vec<i64> {
    let n = a.len();
    let (k_or_r, aux, r2_mod_q) = if red_mode == 2 {
        (16, montgomery_q_inv(q, 16), montgomery_r2(q, 16))
    } else {
        (28, barrett_mu(q, 28), 0)
    };
    let fa = ntt_forward(a, q, psi, log_n, red_mode, k_or_r, aux, r2_mod_q);
    let fb = ntt_forward(b, q, psi, log_n, red_mode, k_or_r, aux, r2_mod_q);
    let mut fc = vec![0_i64; n];
    for i in 0..n {
        fc[i] = mod_mul_poly(fa[i], fb[i], q, red_mode, k_or_r, aux, r2_mod_q);
    }
    ntt_inverse(&fc, q, psi, log_n, red_mode, k_or_r, aux, r2_mod_q)
}
"#;

const RUST_AES256_BASELINE: &str = r#"
pub fn gf256_mul_ct(a: i64, b: i64) -> i64 {
    let mut p = 0_i64;
    let mut aa = a & 0xFF;
    let mut bb = b & 0xFF;
    for _ in 0..8 {
        let lsb_mask = -(bb & 1);
        p ^= aa & lsb_mask;
        let hi_mask = -((aa >> 7) & 1);
        aa = ((aa << 1) & 0xFF) ^ (0x1B & hi_mask);
        bb >>= 1;
    }
    p & 0xFF
}

pub fn gf256_inv_ct(x: i64) -> i64 {
    let x2 = gf256_mul_ct(x, x);
    let x3 = gf256_mul_ct(x2, x);
    let x6 = gf256_mul_ct(x3, x3);
    let x12 = gf256_mul_ct(x6, x6);
    let x15 = gf256_mul_ct(x12, x3);
    let x30 = gf256_mul_ct(x15, x15);
    let x60 = gf256_mul_ct(x30, x30);
    let x63 = gf256_mul_ct(x60, x3);
    let x126 = gf256_mul_ct(x63, x63);
    let x127 = gf256_mul_ct(x126, x);
    gf256_mul_ct(x127, x127)
}

pub fn rotl8(x: i64, n: i64) -> i64 {
    ((x << n) | (x >> (8 - n))) & 0xFF
}

pub fn sbox_algebraic_ct(x: i64) -> i64 {
    let s = gf256_inv_ct(x);
    (s ^ rotl8(s, 1) ^ rotl8(s, 2) ^ rotl8(s, 3) ^ rotl8(s, 4) ^ 0x63) & 0xFF
}

pub fn xtime_ct(x: i64) -> i64 {
    let hi_mask = -((x >> 7) & 1);
    ((x << 1) & 0xFF) ^ (0x1B & hi_mask)
}

pub fn aes256_expand_key(key: &[i64]) -> Vec<i64> {
    let mut rk = vec![0_i64; 240];
    for i in 0..32 {
        rk[i] = key[i] & 0xFF;
    }
    let mut rcon = 1_i64;
    let mut byte_idx = 32usize;
    let mut word_idx = 8usize;
    while word_idx < 60 {
        let mut t0 = rk[byte_idx - 4];
        let mut t1 = rk[byte_idx - 3];
        let mut t2 = rk[byte_idx - 2];
        let mut t3 = rk[byte_idx - 1];
        if word_idx % 8 == 0 {
            let tmp = t0;
            t0 = sbox_algebraic_ct(t1) ^ rcon;
            t1 = sbox_algebraic_ct(t2);
            t2 = sbox_algebraic_ct(t3);
            t3 = sbox_algebraic_ct(tmp);
            rcon = xtime_ct(rcon);
        } else if word_idx % 8 == 4 {
            t0 = sbox_algebraic_ct(t0);
            t1 = sbox_algebraic_ct(t1);
            t2 = sbox_algebraic_ct(t2);
            t3 = sbox_algebraic_ct(t3);
        }
        rk[byte_idx] = rk[byte_idx - 32] ^ t0;
        rk[byte_idx + 1] = rk[byte_idx - 31] ^ t1;
        rk[byte_idx + 2] = rk[byte_idx - 30] ^ t2;
        rk[byte_idx + 3] = rk[byte_idx - 29] ^ t3;
        byte_idx += 4;
        word_idx += 1;
    }
    rk
}

pub fn aes256_encrypt_block_spec(rk: &[i64], pt: &[i64]) -> Vec<i64> {
    let mut s = vec![0_i64; 16];
    for i in 0..16 {
        s[i] = (pt[i] ^ rk[i]) & 0xFF;
    }
    for round in 1..15 {
        for cell in &mut s {
            *cell = sbox_algebraic_ct(*cell);
        }
        let mut sh = vec![0_i64; 16];
        for col in 0..4 {
            sh[4 * col] = s[4 * col];
            sh[4 * col + 1] = s[4 * ((col + 1) % 4) + 1];
            sh[4 * col + 2] = s[4 * ((col + 2) % 4) + 2];
            sh[4 * col + 3] = s[4 * ((col + 3) % 4) + 3];
        }
        s = sh;
        if round < 14 {
            let mut mc = vec![0_i64; 16];
            for col in 0..4 {
                let a0 = s[4 * col];
                let a1 = s[4 * col + 1];
                let a2 = s[4 * col + 2];
                let a3 = s[4 * col + 3];
                let t = a0 ^ a1 ^ a2 ^ a3;
                mc[4 * col] = a0 ^ t ^ xtime_ct(a0 ^ a1);
                mc[4 * col + 1] = a1 ^ t ^ xtime_ct(a1 ^ a2);
                mc[4 * col + 2] = a2 ^ t ^ xtime_ct(a2 ^ a3);
                mc[4 * col + 3] = a3 ^ t ^ xtime_ct(a3 ^ a0);
            }
            s = mc;
        }
        let rk_off = round * 16;
        for i in 0..16 {
            s[i] = (s[i] ^ rk[rk_off + i]) & 0xFF;
        }
    }
    s
}

pub fn bitslice_pack(bytes: &[i64], blocks: i64) -> Vec<i64> {
    let mut planes = vec![0_i64; 8];
    let total_bytes = (16 * blocks) as usize;
    for (idx, &raw) in bytes.iter().take(total_bytes).enumerate() {
        let v = raw & 0xFF;
        for b in 0..8 {
            let bit = (v >> b) & 1;
            planes[b] |= bit << idx;
        }
    }
    planes
}

pub fn bitslice_unpack(planes: &[i64], blocks: i64) -> Vec<i64> {
    let total_bytes = (16 * blocks) as usize;
    let mut out = vec![0_i64; total_bytes];
    for (idx, slot) in out.iter_mut().enumerate() {
        let mut byte_v = 0_i64;
        for (b, &plane) in planes.iter().enumerate().take(8) {
            let bit = (plane >> idx) & 1;
            byte_v |= bit << b;
        }
        *slot = byte_v;
    }
    out
}

pub fn bitslice_broadcast_rk(rk: &[i64], round: i64, blocks: i64) -> Vec<i64> {
    let mut planes = vec![0_i64; 8];
    let off = (round * 16) as usize;
    for blk in 0..(blocks as usize) {
        let base = 16 * blk;
        for i in 0..16 {
            let v = rk[off + i] & 0xFF;
            let lane = base + i;
            for b in 0..8 {
                let bit = (v >> b) & 1;
                planes[b] |= bit << lane;
            }
        }
    }
    planes
}

pub fn gf256_sq_bs(a: &[i64]) -> Vec<i64> {
    vec![
        a[0] ^ a[4] ^ a[6],
        a[4] ^ a[6] ^ a[7],
        a[1] ^ a[5],
        a[4] ^ a[5] ^ a[6] ^ a[7],
        a[2] ^ a[4] ^ a[7],
        a[5] ^ a[6],
        a[3] ^ a[5],
        a[6] ^ a[7],
    ]
}

pub fn gf256_mul_bs(mut cur: Vec<i64>, b: &[i64]) -> Vec<i64> {
    let mut p = vec![0_i64; 8];
    for &bk in b.iter().take(8) {
        for bit in 0..8 {
            p[bit] ^= cur[bit] & bk;
        }
        let hi = cur[7];
        cur = vec![
            hi,
            cur[0] ^ hi,
            cur[1],
            cur[2] ^ hi,
            cur[3] ^ hi,
            cur[4],
            cur[5],
            cur[6],
        ];
    }
    p
}

pub fn sub_bytes_bs(a: &[i64], all_ones: i64) -> Vec<i64> {
    let x2 = gf256_sq_bs(a);
    let x3 = gf256_mul_bs(x2, a);
    let x6 = gf256_sq_bs(&x3);
    let x12 = gf256_sq_bs(&x6);
    let x15 = gf256_mul_bs(x12, &x3);
    let x30 = gf256_sq_bs(&x15);
    let x60 = gf256_sq_bs(&x30);
    let x63 = gf256_mul_bs(x60, &x3);
    let x126 = gf256_sq_bs(&x63);
    let x127 = gf256_mul_bs(x126, a);
    let s = gf256_sq_bs(&x127);
    vec![
        s[0] ^ s[7] ^ s[6] ^ s[5] ^ s[4] ^ all_ones,
        s[1] ^ s[0] ^ s[7] ^ s[6] ^ s[5] ^ all_ones,
        s[2] ^ s[1] ^ s[0] ^ s[7] ^ s[6],
        s[3] ^ s[2] ^ s[1] ^ s[0] ^ s[7],
        s[4] ^ s[3] ^ s[2] ^ s[1] ^ s[0],
        s[5] ^ s[4] ^ s[3] ^ s[2] ^ s[1] ^ all_ones,
        s[6] ^ s[5] ^ s[4] ^ s[3] ^ s[2] ^ all_ones,
        s[7] ^ s[6] ^ s[5] ^ s[4] ^ s[3],
    ]
}

pub fn repeat_mask16(mask16: i64, blocks: i64) -> i64 {
    let mut m = 0_i64;
    for blk in 0..blocks {
        m |= mask16 << (16 * blk);
    }
    m
}

pub fn shift_rows_plane(p: i64, blocks: i64) -> i64 {
    let r0 = p & repeat_mask16(0x1111, blocks);
    let r1 = ((p & repeat_mask16(0x2220, blocks)) >> 4) | ((p & repeat_mask16(0x0002, blocks)) << 12);
    let r2 = ((p & repeat_mask16(0x4400, blocks)) >> 8) | ((p & repeat_mask16(0x0044, blocks)) << 8);
    let r3 = ((p & repeat_mask16(0x8000, blocks)) >> 12) | ((p & repeat_mask16(0x0888, blocks)) << 4);
    r0 | r1 | r2 | r3
}

pub fn shift_rows_bs(planes: &[i64], blocks: i64) -> Vec<i64> {
    planes.iter().map(|&p| shift_rows_plane(p, blocks)).collect()
}

pub fn rot_col1_plane(p: i64, blocks: i64) -> i64 {
    ((p & repeat_mask16(0xEEEE, blocks)) >> 1) | ((p & repeat_mask16(0x1111, blocks)) << 3)
}

pub fn rot_col2_plane(p: i64, blocks: i64) -> i64 {
    ((p & repeat_mask16(0xCCCC, blocks)) >> 2) | ((p & repeat_mask16(0x3333, blocks)) << 2)
}

pub fn mix_columns_bs(s: &[i64], blocks: i64) -> Vec<i64> {
    let mut r1 = vec![0_i64; 8];
    let mut r2 = vec![0_i64; 8];
    let mut r3 = vec![0_i64; 8];
    let mut d = vec![0_i64; 8];
    for b in 0..8 {
        let p1 = rot_col1_plane(s[b], blocks);
        let p2 = rot_col2_plane(s[b], blocks);
        let p3 = rot_col1_plane(p2, blocks);
        r1[b] = p1;
        r2[b] = p2;
        r3[b] = p3;
        d[b] = s[b] ^ p1;
    }
    let hi = d[7];
    let xt = [hi, d[0] ^ hi, d[1], d[2] ^ hi, d[3] ^ hi, d[4], d[5], d[6]];
    (0..8).map(|b| r1[b] ^ r2[b] ^ r3[b] ^ xt[b]).collect()
}

pub fn xor_planes(a: &[i64], b: &[i64]) -> Vec<i64> {
    (0..8).map(|i| a[i] ^ b[i]).collect()
}

pub fn aes256_encrypt_bitsliced_ct(key: &[i64], pt: &[i64], blocks: i64) -> Vec<i64> {
    let rk = aes256_expand_key(key);
    let all_ones = (1_i64 << (16 * blocks)) - 1;
    let mut state = bitslice_pack(pt, blocks);
    state = xor_planes(&state, &bitslice_broadcast_rk(&rk, 0, blocks));
    for round in 1..15 {
        state = sub_bytes_bs(&state, all_ones);
        state = shift_rows_bs(&state, blocks);
        if round < 14 {
            state = mix_columns_bs(&state, blocks);
        }
        state = xor_planes(&state, &bitslice_broadcast_rk(&rk, round, blocks));
    }
    bitslice_unpack(&state, blocks)
}
"#;

const RUST_PDQSORT_BASELINE: &str = r#"
pub fn insertion_sort_range(mut a: Vec<i64>, lo: i64, hi: i64) -> Vec<i64> {
    let mut i = lo + 1;
    while i <= hi {
        let key = a[i as usize];
        let mut j = i - 1;
        while j >= lo && a[j as usize] > key {
            a[(j + 1) as usize] = a[j as usize];
            j -= 1;
        }
        a[(j + 1) as usize] = key;
        i += 1;
    }
    a
}

pub fn median3_value(arr: &[i64], lo: i64, mid: i64, hi: i64) -> i64 {
    let a = arr[lo as usize];
    let b = arr[mid as usize];
    let c = arr[hi as usize];
    if (a <= b && b <= c) || (c <= b && b <= a) {
        b
    } else if (b <= a && a <= c) || (c <= a && a <= b) {
        a
    } else {
        c
    }
}

pub fn hoare_partition(mut a: Vec<i64>, lo: i64, hi: i64) -> (i64, Vec<i64>) {
    let mid = lo + (hi - lo) / 2;
    let pivot = median3_value(&a, lo, mid, hi);
    let mut i = lo - 1;
    let mut j = hi + 1;
    loop {
        i += 1;
        while a[i as usize] < pivot {
            i += 1;
        }
        j -= 1;
        while a[j as usize] > pivot {
            j -= 1;
        }
        if i >= j {
            return (j, a);
        }
        a.swap(i as usize, j as usize);
    }
}

pub fn quicksort_range(arr: Vec<i64>, lo: i64, hi: i64) -> Vec<i64> {
    if lo >= hi {
        return arr;
    }
    if hi - lo <= 8 {
        return insertion_sort_range(arr, lo, hi);
    }
    let (p, mut a) = hoare_partition(arr, lo, hi);
    a = quicksort_range(a, lo, p);
    quicksort_range(a, p + 1, hi)
}

pub fn is_sorted_checked(arr: &[i64]) -> bool {
    arr.windows(2).all(|w| w[0] <= w[1])
}
"#;

const RUST_FANNKUCH_BASELINE: &str = r#"
pub fn fannkuch_redux(n: i64) -> (i64, i64) {
    let nu = n as usize;
    let mut perm = vec![0_i64; nu];
    let mut perm1: Vec<i64> = (0..n).collect();
    let mut count = vec![0_i64; nu];
    let mut max_flips = 0_i64;
    let mut checksum = 0_i64;
    let mut perm_count = 0_i64;
    let mut r = n;

    loop {
        while r != 1 {
            count[(r - 1) as usize] = r;
            r -= 1;
        }
        if perm1[0] != 0 {
            perm.copy_from_slice(&perm1);
            let mut flips = 0_i64;
            let mut k = perm[0];
            while k != 0 {
                let mut lo = 0_i64;
                let mut hi = k;
                while lo < hi {
                    perm.swap(lo as usize, hi as usize);
                    lo += 1;
                    hi -= 1;
                }
                flips += 1;
                k = perm[0];
            }
            if flips > max_flips {
                max_flips = flips;
            }
            if perm_count % 2 == 0 {
                checksum += flips;
            } else {
                checksum -= flips;
            }
        }
        perm_count += 1;
        loop {
            if r == n {
                return (checksum, max_flips);
            }
            let perm0 = perm1[0];
            let mut i = 0_i64;
            while i < r {
                perm1[i as usize] = perm1[(i + 1) as usize];
                i += 1;
            }
            perm1[r as usize] = perm0;
            count[r as usize] -= 1;
            if count[r as usize] > 0 {
                break;
            }
            r += 1;
        }
    }
}
"#;
