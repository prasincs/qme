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

    // 3. Optional `#![no_std]` Wasm32 profile checks:
    //    - Must be dramatically smaller than default Rust `std` (empty floor < 1 KB)
    //    - Combined 6-workload `#![no_std]` must beat Rust `std` by >= 1.5x gzip
    //    - Provable `0 B` Grade-0 erasure holds identically in `#![no_std]` `.wasm`
    assert!(
        report.no_std_empty_wasm_baseline.raw_bytes < 1024,
        "no_std empty Wasm floor should be < 1 KB (got {} B)",
        report.no_std_empty_wasm_baseline.raw_bytes
    );
    assert_eq!(report.no_std_workloads.len(), 6);
    for nw in &report.no_std_workloads {
        assert!(
            nw.qme_no_std.code_section_bytes > report.no_std_empty_wasm_baseline.code_section_bytes,
            "no_std workload `{}` code section did not exceed empty floor",
            nw.name
        );
        assert!(
            nw.qme_no_std.gzip_bytes < nw.rust_std_gzip_bytes,
            "no_std workload `{}` ({} B gz) should be smaller than default Rust std ({} B gz)",
            nw.name,
            nw.qme_no_std.gzip_bytes,
            nw.rust_std_gzip_bytes
        );
    }
    assert!(
        report.no_std_combined_6_workloads.gzip_smaller_vs_rust_std >= 1.5,
        "no_std combined 6-workload should be >= 1.5x smaller than Rust std (got {:.2}x)",
        report.no_std_combined_6_workloads.gzip_smaller_vs_rust_std
    );
    assert_eq!(report.no_std_grade0_fe25519.raw_diff_bytes, 0);
    assert_eq!(report.no_std_grade0_fe25519.gzip_diff_bytes, 0);
    assert!(report.no_std_grade0_fe25519.wasm_sha256_identical);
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
    assert_eq!(parsed.no_std_workloads.len(), 6);
    assert_eq!(parsed.grade0_verifications.len(), 2);
    assert_eq!(parsed.no_std_grade0_fe25519.raw_diff_bytes, 0);
    assert!(parsed.no_std_grade0_fe25519.wasm_sha256_identical);
    for g in &parsed.grade0_verifications {
        assert_eq!(g.raw_diff_bytes, 0);
        assert!(g.wasm_sha256_identical);
    }
}

#[test]
fn no_std_codegen_fails_closed_on_io_and_extern_fn_and_builds_wasm32_via_cli() {
    use qme_core::codegen_rust::{
        RustCodegenOptions, emit_rust_no_std_from_source, emit_wasm_no_std_crate,
    };

    let io_src = r#"
fn noisy() -> () ! IO {
    print_str("hello");
    return ();
}
"#;
    let err_io = emit_rust_no_std_from_source(io_src, &RustCodegenOptions::default())
        .expect_err("no_std must reject `! IO` print_str fail-closed");
    assert!(
        err_io.contains("requires `std`"),
        "expected std requirement error, got: {err_io}"
    );

    let ext_src = r#"
extern fn host_flag() -> Bool;
fn use_flag() -> Bool {
    return host_flag();
}
"#;
    let err_ext = emit_rust_no_std_from_source(ext_src, &RustCodegenOptions::default())
        .expect_err("no_std must reject `extern fn` fail-closed");
    assert!(
        err_ext.contains("std::thread_local!"),
        "expected extern fn thread_local error, got: {err_ext}"
    );

    // Pure f64 `sqrt_f64` workload (`clbg_nbody.qme`) must lower cleanly without `std`.
    let nbody_src = std::fs::read_to_string(repo_root().join("examples/clbg_nbody.qme"))
        .expect("read clbg_nbody.qme");
    let emitted_nbody = emit_rust_no_std_from_source(&nbody_src, &RustCodegenOptions::default())
        .expect("clbg_nbody.qme must lower cleanly in no_std mode");
    assert!(
        !emitted_nbody.rust_source.contains("std::"),
        "no_std emitted Rust must not reference `std::`"
    );
    let _crate_src = emit_wasm_no_std_crate(
        &[("w_nbody", emitted_nbody.rust_source.as_str())],
        "#[unsafe(no_mangle)]\npub extern \"C\" fn run() -> i64 { (w_nbody::nbody_energy(10) * 1e6) as i64 }\n",
    );

    let status = check_wasm32_toolchain();
    if !status.wasm32_unknown_unknown_installed {
        return;
    }

    // End-to-end `qme build --target wasm32 --no-std -o <out.wasm>` CLI test!
    let tmp_dir = std::env::temp_dir().join(format!(
        "qme_cli_nostd_wasm_test_{}",
        std::process::id()
    ));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let wasm_out = tmp_dir.join("sieve_nostd.wasm");
    let bin = env!("CARGO_BIN_EXE_qme");
    let out = Command::new(bin)
        .current_dir(repo_root())
        .args([
            "build",
            "examples/sieve_of_eratosthenes.qme",
            "--target",
            "wasm32",
            "--no-std",
            "-o",
        ])
        .arg(&wasm_out)
        .output()
        .expect("spawn qme build --target wasm32 --no-std");
    assert!(
        out.status.success(),
        "qme build --target wasm32 --no-std failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let bytes = std::fs::read(&wasm_out).expect("read compiled no_std wasm");
    let code_sec = parse_wasm_code_section_bytes(&bytes).expect("valid wasm binary");
    assert!(code_sec > 100, "expected real compiled sieve Wasm code");
    assert!(
        bytes.len() < 4096,
        "no_std sieve.wasm should be tiny (< 4 KB, got {} B)",
        bytes.len()
    );
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn no_std_sqrt_f64_matches_ieee754_exact_zero_ulp_including_subnormals() {
    use qme_core::codegen_rust::{RustCodegenOptions, emit_rust_no_std_from_source};

    let src = r#"
fn qme_sqrt(x: Float) -> Float {
    return sqrt_f64(x);
}
"#;
    let emitted = emit_rust_no_std_from_source(src, &RustCodegenOptions::default())
        .expect("emit no_std sqrt_f64 helper");

    let tmp_dir = std::env::temp_dir().join(format!(
        "qme_nostd_sqrt_ulp_test_{}",
        std::process::id()
    ));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let rs_path = tmp_dir.join("sqrt_ulp.rs");
    let bin_path = tmp_dir.join("sqrt_ulp_bin");

    let harness = format!(
        r#"#![allow(dead_code, unused_variables, unused_mut)]
extern crate alloc;
mod emitted {{
{}
}}
fn main() {{
    let cases: [f64; 17] = [
        0.0_f64,
        -0.0_f64,
        f64::from_bits(1),                     // smallest positive subnormal (~5e-324)
        f64::from_bits(2),
        f64::from_bits(0x0000_0000_0000_ffff),
        f64::from_bits(0x000f_ffff_ffff_ffff), // largest subnormal
        f64::MIN_POSITIVE,                     // smallest normal (2^-1022)
        1.0e-300,
        0.25,
        0.5,
        1.0,
        2.0,
        3.0,
        1_000_000.0,
        1.0e300,
        f64::MAX,
        f64::INFINITY,
    ];
    for x in cases {{
        let got = emitted::qme_sqrt(x);
        let exp = x.sqrt();
        assert_eq!(
            got.to_bits(),
            exp.to_bits(),
            "0-ULP mismatch for x={{x:e}} (bits=0x{{:016x}}): got=0x{{:016x}} vs exp=0x{{:016x}}",
            x.to_bits(),
            got.to_bits(),
            exp.to_bits()
        );
    }}
    assert!(emitted::qme_sqrt(-1.0).is_nan());
    assert!(emitted::qme_sqrt(f64::NEG_INFINITY).is_nan());
    assert!(emitted::qme_sqrt(f64::NAN).is_nan());
}}
"#,
        emitted.rust_source
    );
    std::fs::write(&rs_path, harness).expect("write sqrt_ulp.rs");

    let compile = Command::new("rustc")
        .args(["--edition=2021", "-C", "opt-level=2"])
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile sqrt_ulp.rs");
    assert!(
        compile.status.success(),
        "rustc failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path).output().expect("run sqrt_ulp_bin");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(
        run.status.success(),
        "0-ULP sqrt_f64 differential test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}


