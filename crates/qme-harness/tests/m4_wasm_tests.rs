//! M4 Track 3 Integration Tests: Real `wasm32-unknown-unknown` Binary Size & `0 B` Grade-0 Wasm Verification.

#![forbid(unsafe_code)]

use qme_harness::wasm_bench::{
    WasmBenchReport, check_wasm32_toolchain, parse_wasm_code_section_bytes, print_wasm_bench_report,
    run_wasm_bench, verify_six_workload_native_parity,
};
use std::path::PathBuf;
use std::process::Command;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

#[test]
fn wasm_binary_section_parser_validates_header_and_extracts_code_section() {
    // Reject non-Wasm magic headers fail-closed.
    assert!(parse_wasm_code_section_bytes(b"not-wasm").is_err());
    assert!(parse_wasm_code_section_bytes(b"\0asm\x02\x00\x00\x00").is_err());

    // Minimal valid Wasm module with Type section (id=1, len=1) + Code section (id=10, len=4).
    let minimal_wasm: Vec<u8> = vec![
        0x00, 0x61, 0x73, 0x6D, // \0asm
        0x01, 0x00, 0x00, 0x00, // version 1
        0x01, 0x01, 0x00, // Type section (1 byte)
        0x0A, 0x04, 0x01, 0x02, 0x00, 0x0B, // Code section (4 bytes)
    ];
    assert_eq!(
        parse_wasm_code_section_bytes(&minimal_wasm).expect("valid minimal wasm"),
        4
    );

    // Reject truncated section payload fail-closed.
    let truncated_wasm: Vec<u8> = vec![
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00, 0x0A, 0x08, 0x01, 0x02,
    ];
    assert!(parse_wasm_code_section_bytes(&truncated_wasm).is_err());
}

#[test]
fn six_workload_combined_module_has_exact_native_parity_with_rust_baseline() {
    let digest = verify_six_workload_native_parity(&repo_root())
        .expect("Core-QME and hand-written Rust 6-workload module must match bit-for-bit");
    assert!(
        !digest.is_empty(),
        "expected non-empty deterministic parity digest"
    );
    println!("6-workload combined native parity digest (QME == Rust): {digest}");
}

#[test]
fn m4_real_wasm32_binary_size_and_zero_byte_grade0_verification() {
    let status = check_wasm32_toolchain();
    println!("Wasm toolchain check: {}", status.detail);
    if !status.wasm32_unknown_unknown_installed || !status.gzip_available {
        println!(
            "SKIP: wasm32-unknown-unknown or gzip unavailable in offline environment ({}); never fabricating Wasm sizes.",
            status.detail
        );
        return;
    }

    let report = run_wasm_bench(&repo_root()).expect("real wasm32 benchmark must succeed");
    print_wasm_bench_report(&report);

    assert!(
        report.all_passed,
        "wasm-bench reported failures: {:?}",
        report.failures
    );
    assert_eq!(report.workloads.len(), 6, "expected all 6 benchmark workloads");

    // 1. Every individual workload + combined 6-workload module must contain real compiled Wasm code
    //    strictly larger than the empty `fn main() {}` Wasm floor (no LLVM DCE!).
    for w in &report.workloads {
        assert!(
            w.qme.raw_bytes > 0 && w.qme.gzip_bytes > 0 && w.rust_baseline.raw_bytes > 0,
            "zero-byte wasm output for `{}`",
            w.name
        );
        assert!(
            w.qme.code_section_bytes > report.empty_wasm_baseline.code_section_bytes,
            "workload `{}` code section ({} B) did not exceed empty floor ({} B)",
            w.name,
            w.qme.code_section_bytes,
            report.empty_wasm_baseline.code_section_bytes
        );
        assert!(
            w.rust_baseline.code_section_bytes > report.empty_wasm_baseline.code_section_bytes,
            "rust baseline `{}` code section ({} B) did not exceed empty floor ({} B)",
            w.name,
            w.rust_baseline.code_section_bytes,
            report.empty_wasm_baseline.code_section_bytes
        );
        assert!(
            w.qme.gzip_bytes < w.qme.raw_bytes,
            "gzip -9 should compress raw .wasm for `{}`",
            w.name
        );
    }

    let c = &report.combined_6_workloads;
    assert!(
        c.qme.code_section_bytes > report.empty_wasm_baseline.code_section_bytes,
        "combined 6-workload QME code section must exceed empty floor"
    );
    assert!(
        c.qme.raw_bytes > report.empty_wasm_baseline.raw_bytes,
        "combined 6-workload QME raw .wasm must exceed empty floor"
    );

    // 2. Provable `0 B` Grade-0 Overhead in `.wasm` for BOTH `async_channel_l3` and `fe25519_mul`!
    assert_eq!(
        report.grade0_verifications.len(),
        2,
        "expected Grade-0 .wasm verification for async_channel_l3 and fe25519_mul"
    );
    for g in &report.grade0_verifications {
        assert!(
            g.erased_obs_stmts > 0,
            "`{}` must have >= 1 real erased obs statement",
            g.workload
        );
        assert!(
            g.rust_sha256_identical,
            "`{}` emitted Rust SHA-256 must match with vs. without obs",
            g.workload
        );
        assert_eq!(
            g.raw_diff_bytes, 0,
            "`{}` raw .wasm diff must be exactly 0 B",
            g.workload
        );
        assert_eq!(
            g.gzip_diff_bytes, 0,
            "`{}` gzip .wasm diff must be exactly 0 B",
            g.workload
        );
        assert_eq!(
            g.code_diff_bytes, 0,
            "`{}` Wasm Code section diff must be exactly 0 B",
            g.workload
        );
        assert!(
            g.wasm_sha256_identical,
            "`{}` .wasm binary SHA-256 must be byte-for-byte identical with vs. without obs",
            g.workload
        );
        assert_eq!(g.with_obs.sha256_hex, g.without_obs.sha256_hex);
    }
}

#[test]
fn qme_harness_cli_wasm_bench_json_roundtrips_cleanly() {
    let status = check_wasm32_toolchain();
    if !status.wasm32_unknown_unknown_installed || !status.gzip_available {
        return;
    }

    let bin = env!("CARGO_BIN_EXE_qme-harness");
    let out = Command::new(bin)
        .current_dir(repo_root())
        .args(["wasm-bench", "--json"])
        .output()
        .expect("spawn qme-harness wasm-bench --json");
    assert!(
        out.status.success(),
        "qme-harness wasm-bench --json failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let parsed: WasmBenchReport = serde_json::from_slice(&out.stdout)
        .expect("wasm-bench --json must emit valid WasmBenchReport JSON");
    assert!(parsed.all_passed);
    assert_eq!(parsed.workloads.len(), 6);
    assert_eq!(parsed.grade0_verifications.len(), 2);
    for g in &parsed.grade0_verifications {
        assert_eq!(g.raw_diff_bytes, 0);
        assert!(g.wasm_sha256_identical);
    }
}
