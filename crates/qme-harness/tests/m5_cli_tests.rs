//! M5 CLI & Rust-Style Caret Source Diagnostics Integration Tests (`#![forbid(unsafe_code)]`).
//!
//! Verifies both the first-class `qme` binary (`qme check`, `qme run`, `qme build`,
//! `qme test`, `qme viz`) and `qme-harness` compatibility, including exact Rust-style
//! caret diagnostic formatting on passing and adversarial `.qme` programs.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn qme_bin() -> &'static str {
    env!("CARGO_BIN_EXE_qme")
}

fn qme_harness_bin() -> &'static str {
    env!("CARGO_BIN_EXE_qme-harness")
}

fn unique_tmp_path(label: &str, ext: &str) -> PathBuf {
    let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    std::env::temp_dir().join(format!("qme_m5_cli_{label}_{pid}_{seq}{ext}"))
}

#[test]
fn qme_and_qme_harness_help_and_version_work() {
    let qme_help = Command::new(qme_bin())
        .arg("--help")
        .output()
        .expect("run qme --help");
    assert!(qme_help.status.success());
    let stdout = String::from_utf8_lossy(&qme_help.stdout);
    assert!(stdout.contains("qme check "));
    assert!(stdout.contains("qme run "));
    assert!(stdout.contains("qme build "));
    assert!(stdout.contains("qme test "));
    assert!(stdout.contains("qme viz "));
    assert!(stdout.contains("qme lsp "));

    let harness_help = Command::new(qme_harness_bin())
        .arg("--help")
        .output()
        .expect("run qme-harness --help");
    assert!(harness_help.status.success());
    let h_stdout = String::from_utf8_lossy(&harness_help.stdout);
    assert!(h_stdout.contains("qme-harness compile "));
    assert!(h_stdout.contains("qme-harness gate1"));
    assert!(h_stdout.contains("qme-harness wasm-bench"));
}

#[test]
fn qme_check_passes_on_sieve_and_channel_with_summary() {
    let root = repo_root();

    let sieve = Command::new(qme_bin())
        .current_dir(&root)
        .args(["check", "examples/sieve_of_eratosthenes.qme"])
        .output()
        .expect("run qme check sieve");
    assert!(
        sieve.status.success(),
        "expected exit 0, stderr: {}",
        String::from_utf8_lossy(&sieve.stderr)
    );
    let out = String::from_utf8_lossy(&sieve.stdout);
    assert!(out.contains("[PASS] 0 diagnostics"), "stdout:\n{out}");
    assert!(out.contains("fn(s)"), "stdout:\n{out}");
    assert!(out.contains("SMT discharge(s)"), "stdout:\n{out}");
    assert!(out.contains("zoom badges:"), "stdout:\n{out}");

    let channel = Command::new(qme_bin())
        .current_dir(&root)
        .args(["check", "examples/async_channel_l3.qme"])
        .output()
        .expect("run qme check async_channel_l3");
    assert!(
        channel.status.success(),
        "expected exit 0, stderr: {}",
        String::from_utf8_lossy(&channel.stderr)
    );
    let ch_out = String::from_utf8_lossy(&channel.stdout);
    assert!(ch_out.contains("[PASS] 0 diagnostics"), "stdout:\n{ch_out}");
    assert!(ch_out.contains("TS"), "expected TS zoom badge:\n{ch_out}");
    assert!(ch_out.contains("LIVE"), "expected LIVE zoom badge:\n{ch_out}");
}

#[test]
fn qme_check_renders_rust_style_carets_on_adversarial_29_and_34() {
    let root = repo_root();

    let adv29 = Command::new(qme_bin())
        .current_dir(&root)
        .args(["check", "examples/adversarial/29_nat_negative_ex_falso.qme"])
        .output()
        .expect("run qme check adversarial 29");
    assert!(
        !adv29.status.success(),
        "expected non-zero exit for adversarial 29"
    );
    let err29 = String::from_utf8_lossy(&adv29.stderr);
    assert!(err29.contains("error[E-Type-Mismatch]:"), "stderr:\n{err29}");
    assert!(
        err29.contains("--> examples/adversarial/29_nat_negative_ex_falso.qme:"),
        "stderr:\n{err29}"
    );
    assert!(err29.contains(" | "), "stderr:\n{err29}");
    assert!(err29.contains('^'), "stderr:\n{err29}");
    assert!(err29.contains("= help:"), "stderr:\n{err29}");

    let adv34 = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "check",
            "examples/adversarial/34_handler_linear_capture_double_resume.qme",
        ])
        .output()
        .expect("run qme check adversarial 34");
    assert!(
        !adv34.status.success(),
        "expected non-zero exit for adversarial 34"
    );
    let err34 = String::from_utf8_lossy(&adv34.stderr);
    assert!(err34.contains("error[E-Mode-Capture]:"), "stderr:\n{err34}");
    assert!(err34.contains("error[E-CFL-Violation]:"), "stderr:\n{err34}");
    assert!(
        err34.contains("--> examples/adversarial/34_handler_linear_capture_double_resume.qme:"),
        "stderr:\n{err34}"
    );
    assert!(err34.contains(" | "), "stderr:\n{err34}");
    assert!(err34.contains('^'), "stderr:\n{err34}");
    assert!(err34.contains("= help:"), "stderr:\n{err34}");
}

#[test]
fn qme_check_renders_parse_error_with_carets() {
    let bad_path = unique_tmp_path("parse_err", ".qme");
    fs::write(&bad_path, "fn broken( -> Int {\n  return 1;\n}\n").expect("write temp .qme");

    let out = Command::new(qme_bin())
        .args(["check", bad_path.to_str().expect("utf8 path")])
        .output()
        .expect("run qme check on bad syntax");
    let _ = fs::remove_file(&bad_path);

    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("error[E-Parse]:"), "stderr:\n{stderr}");
    assert!(stderr.contains("--> "), "stderr:\n{stderr}");
    assert!(stderr.contains(" | "), "stderr:\n{stderr}");
    assert!(stderr.contains('^'), "stderr:\n{stderr}");
    assert!(stderr.contains("= help:"), "stderr:\n{stderr}");
}

#[test]
fn qme_run_eval_and_cranelift_and_error_carets() {
    let root = repo_root();

    let eval_out = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "run",
            "examples/sieve_of_eratosthenes.qme",
            "--backend",
            "eval",
            "--entry",
            "demo_sieve_20",
        ])
        .output()
        .expect("run qme run --backend eval");
    assert!(
        eval_out.status.success(),
        "eval failed: {}",
        String::from_utf8_lossy(&eval_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&eval_out.stdout).trim(), "8");

    let cl_out = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "run",
            "examples/sieve_of_eratosthenes.qme",
            "--backend",
            "cranelift",
            "--opt-level",
            "speed",
            "--entry",
            "demo_sieve_20",
        ])
        .output()
        .expect("run qme run --backend cranelift");
    assert!(
        cl_out.status.success(),
        "cranelift run failed: {}",
        String::from_utf8_lossy(&cl_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&cl_out.stdout).trim(), "8");

    let bad_run = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "run",
            "examples/adversarial/34_handler_linear_capture_double_resume.qme",
            "--backend",
            "eval",
        ])
        .output()
        .expect("run qme run on adversarial 34");
    assert!(!bad_run.status.success());
    let stderr = String::from_utf8_lossy(&bad_run.stderr);
    assert!(stderr.contains("error[E-Mode-Capture]:"), "stderr:\n{stderr}");
    assert!(stderr.contains("--> "), "stderr:\n{stderr}");
    assert!(stderr.contains('^'), "stderr:\n{stderr}");
}

#[test]
fn qme_build_cranelift_and_compile_error_carets() {
    let root = repo_root();
    let bin_out = unique_tmp_path("sieve_build", "");

    let build = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "build",
            "examples/sieve_of_eratosthenes.qme",
            "--backend",
            "cranelift",
            "--opt-level",
            "speed",
            "--entry",
            "demo_sieve_20",
            "-o",
            bin_out.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run qme build --backend cranelift");
    assert!(
        build.status.success(),
        "qme build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(bin_out.is_file(), "expected built binary at {}", bin_out.display());

    let exec = Command::new(&bin_out)
        .output()
        .expect("execute qme-built binary");
    let _ = fs::remove_file(&bin_out);
    assert!(exec.status.success());
    assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "8");

    // Verify qme-harness compile also emits Rust-style carets on error
    let compile_fail = Command::new(qme_harness_bin())
        .current_dir(&root)
        .args([
            "compile",
            "examples/adversarial/29_nat_negative_ex_falso.qme",
            "--backend",
            "rust",
        ])
        .output()
        .expect("run qme-harness compile on adversarial 29");
    assert!(!compile_fail.status.success());
    let stderr = String::from_utf8_lossy(&compile_fail.stderr);
    assert!(stderr.contains("error[E-Type-Mismatch]:"), "stderr:\n{stderr}");
    assert!(stderr.contains("--> "), "stderr:\n{stderr}");
    assert!(stderr.contains('^'), "stderr:\n{stderr}");
}

#[test]
fn qme_viz_renders_grade0_html_svg_snapshot() {
    let root = repo_root();
    let html_out = unique_tmp_path("channel_viz", ".html");

    let viz = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "viz",
            "examples/async_channel_l3.qme",
            "-o",
            html_out.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run qme viz");
    assert!(
        viz.status.success(),
        "qme viz failed: {}",
        String::from_utf8_lossy(&viz.stderr)
    );
    assert!(html_out.is_file(), "expected HTML file at {}", html_out.display());
    let html = fs::read_to_string(&html_out).expect("read viz html");
    let _ = fs::remove_file(&html_out);
    assert!(html.contains("<svg"), "expected embedded SVG in HTML snapshot");
    assert!(
        html.contains("Semantic Zoom") || html.contains("Mode Graph"),
        "expected Grade-0 visualization headings in HTML snapshot"
    );
}

#[test]
fn qme_test_alias_runs_full_examples_and_adversarial_suite() {
    let root = repo_root();

    let out = Command::new(qme_bin())
        .current_dir(&root)
        .arg("test")
        .output()
        .expect("run qme test");
    assert!(
        out.status.success(),
        "qme test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Suite Result:"), "stdout:\n{stdout}");
    assert!(stdout.contains("0 failed."), "stdout:\n{stdout}");
}

#[test]
fn qme_check_clamps_eof_parse_error_to_last_source_line() {
    let eof_path = unique_tmp_path("eof_parse_err", ".qme");
    fs::write(&eof_path, "fn unclosed() -> Int {\n  return 1;\n").expect("write temp .qme");

    let out = Command::new(qme_bin())
        .args(["check", eof_path.to_str().expect("utf8 path")])
        .output()
        .expect("run qme check on EOF parse error");
    let _ = fs::remove_file(&eof_path);

    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("error[E-Parse]:"), "stderr:\n{stderr}");
    assert!(stderr.contains("2 |   return 1;"), "stderr:\n{stderr}");
    assert!(stderr.contains("  |            ^"), "stderr:\n{stderr}");
    assert!(
        !stderr.contains("past end of file"),
        "expected EOF parse error to clamp to last source line:\n{stderr}"
    );
}

#[test]
fn qme_run_rust_backend_stdout_is_clean_without_compile_banners() {
    let root = repo_root();

    let out = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "run",
            "examples/sieve_of_eratosthenes.qme",
            "--backend",
            "rust",
            "--entry",
            "demo_sieve_20",
        ])
        .output()
        .expect("run qme run --backend rust");
    assert!(
        out.status.success(),
        "qme run --backend rust failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        stdout.trim(),
        "8",
        "expected clean program-only stdout without compile banners, got:\n{stdout}"
    );
    assert!(!stdout.contains("=== Core-QME Compile"), "stdout:\n{stdout}");
    assert!(!stdout.contains("[BIN]"), "stdout:\n{stdout}");
}

#[test]
fn qme_cli_accepts_flags_before_and_after_file_path() {
    let root = repo_root();

    // `qme run --backend cranelift ... <file>` (flags before file, matching quickstart docs)
    let run_out = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "run",
            "--backend",
            "cranelift",
            "--opt-level",
            "speed",
            "--entry",
            "demo_sieve_20",
            "examples/sieve_of_eratosthenes.qme",
        ])
        .output()
        .expect("run qme run with flags before file");
    assert!(
        run_out.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "8");

    // `qme check --zoom <file>`
    let check_out = Command::new(qme_bin())
        .current_dir(&root)
        .args(["check", "--zoom", "examples/sieve_of_eratosthenes.qme"])
        .output()
        .expect("run qme check with flag before file");
    assert!(
        check_out.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&check_out.stdout).contains("[PASS] 0 diagnostics"),
        "stdout:\n{}",
        String::from_utf8_lossy(&check_out.stdout)
    );

    // `qme build --backend cranelift -o <bin> <file>`
    let bin_out = unique_tmp_path("flags_before_build", "");
    let build_out = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "build",
            "--backend",
            "cranelift",
            "--entry",
            "demo_sieve_20",
            "-o",
            bin_out.to_str().expect("utf8 path"),
            "examples/sieve_of_eratosthenes.qme",
        ])
        .output()
        .expect("run qme build with flags before file");
    assert!(
        build_out.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    let exec = Command::new(&bin_out).output().expect("exec built binary");
    let _ = fs::remove_file(&bin_out);
    assert!(exec.status.success());
    assert_eq!(String::from_utf8_lossy(&exec.stdout).trim(), "8");

    // `qme viz -o <html_out> <file>`
    let html_out = unique_tmp_path("flags_before_viz", ".html");
    let viz_out = Command::new(qme_bin())
        .current_dir(&root)
        .args([
            "viz",
            "-o",
            html_out.to_str().expect("utf8 path"),
            "examples/async_channel_l3.qme",
        ])
        .output()
        .expect("run qme viz with flag before file");
    assert!(
        viz_out.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&viz_out.stderr)
    );
    assert!(html_out.is_file());
    let _ = fs::remove_file(&html_out);
}


// ============================================================================
// ADR-030 / ADR-031: safe-by-default CLI behaviour
// ============================================================================

fn write_tmp_qme(label: &str, src: &str) -> PathBuf {
    let path = unique_tmp_path(label, ".qme");
    std::fs::write(&path, src).expect("write tmp qme");
    path
}

fn qme(args: &[&str], file: &std::path::Path) -> std::process::Output {
    Command::new(qme_bin()).args(args).arg(file).output().expect("run qme")
}

/// `extern fn verify_signature(..) -> Bool` used to compile to a stub answering `true`.
#[test]
fn extern_fn_mocks_are_refused_unless_explicitly_requested() {
    let file = write_tmp_qme(
        "extern",
        "extern fn verify_signature(msg: Int, sig: Int) -> Bool;\nfn main() -> Int {\n  if verify_signature(1, 2) { 1 } else { 0 }\n}\n",
    );
    for args in [&["run", "--backend", "rust"][..], &["build", "--backend", "rust"][..]] {
        let out = qme(args, &file);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{args:?} must fail closed");
        assert!(stderr.contains("E-Extern-Unlinked") && stderr.contains("`verify_signature`"), "{stderr}");
        assert!(out.stdout.is_empty() || !String::from_utf8_lossy(&out.stdout).contains('1'));
    }
    let mocked = qme(&["run", "--backend", "rust", "--mock-externs"], &file);
    assert!(mocked.status.success(), "{}", String::from_utf8_lossy(&mocked.stderr));
    let _ = std::fs::remove_file(&file);
}

#[test]
fn overflow_traps_by_default_and_wrap_is_a_warned_opt_out() {
    let file = write_tmp_qme(
        "ovf",
        "fn bump(x: Int) -> Int {\n  let y: Int = x + 1;\n  proof { assert y > x; }\n  if y > x { 1 } else { 0 }\n}\nfn main() -> Int {\n  bump(9223372036854775807)\n}\n",
    );
    for backend in ["rust", "cranelift"] {
        let trap = qme(&["run", "--backend", backend], &file);
        let stderr = String::from_utf8_lossy(&trap.stderr);
        assert!(!trap.status.success(), "{backend}: overflow must abort");
        assert!(stderr.contains("integer overflow"), "{backend}: {stderr}");
    }
    let wrap = qme(&["run", "--backend", "rust", "--overflow", "wrap"], &file);
    assert!(String::from_utf8_lossy(&wrap.stderr).contains("NOT guaranteed"));
    let bad = qme(&["run", "--overflow", "saturate"], &file);
    assert!(!bad.status.success());
    let twice = qme(&["run", "--overflow", "wrap", "--overflow", "trap"], &file);
    assert!(!twice.status.success());
    assert!(String::from_utf8_lossy(&twice.stderr).contains("more than once"));
    // The flags belong to `run`/`build`/`compile` only; other subcommands reject them.
    for sub in ["check", "viz"] {
        let out = qme(&[sub, "--overflow", "wrap"], &file);
        assert!(!out.status.success(), "`{sub}` must not silently accept `--overflow`");
        let out = qme(&[sub, "--mock-externs"], &file);
        assert!(!out.status.success(), "`{sub}` must not silently accept `--mock-externs`");
    }
    let _ = std::fs::remove_file(&file);
}

#[test]
fn zoom_contracts_are_never_labelled_verified() {
    let file = repo_root().join("examples/adversarial/41_zoom_contract_is_not_a_refinement_proof.qme");
    let out = qme(&["check", "--zoom"], &file);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{stdout}");
    assert!(stdout.contains("[CONTRACT-CHECKED TS] Lie"), "{stdout}");
    assert!(stdout.contains("not machine-linked"), "{stdout}");
    assert!(!stdout.contains("VERIFIED"), "{stdout}");
}
