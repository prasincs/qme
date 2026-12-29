//! End-to-end integration tests for `qme-harness`
//! (`check-governance`, `demo`, `gate1`, `gate2`, and honest `gate3` preflight).

#![forbid(unsafe_code)]

use qme_harness::gate1::load_gate1_config;
use qme_harness::gate2::{load_axiom_whitelist, load_gate2_targets};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn harness_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_qme-harness"))
}

#[test]
fn check_governance_passes_all_8_checks_on_workspace() {
    let output = Command::new(harness_bin())
        .arg("check-governance")
        .current_dir(repo_root())
        .output()
        .expect("run check-governance");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "check-governance failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(stdout.contains("8/8 governance checks passed"));
    assert!(stdout.contains("Stage A frozen"));
    assert!(stdout.contains("SHA-256 digests verified"));
}

#[test]
fn demo_runs_end_to_end_and_generates_valid_html_snapshot() {
    let tmp_html = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("m0_integration_demo_{}.html", std::process::id()));
    let _ = fs::remove_file(&tmp_html);

    let output = Command::new(harness_bin())
        .arg("demo")
        .arg("--html")
        .arg(&tmp_html)
        .current_dir(repo_root())
        .output()
        .expect("run demo");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "qme-harness demo failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(stdout.contains("M0 Demo Complete"));
    assert!(tmp_html.is_file(), "expected HTML snapshot to be created");

    let html = fs::read_to_string(&tmp_html).expect("read generated html");
    assert!(html.starts_with("<!DOCTYPE html>"));
    assert!(html.contains("<svg "));
    assert!(html.contains("Verified Semantic Zoom Lattice"));
    let _ = fs::remove_file(&tmp_html);
}

#[test]
fn gate3_reports_honest_preflight_and_exits_2() {
    let output = Command::new(harness_bin())
        .arg("gate3")
        .current_dir(repo_root())
        .output()
        .expect("run gate3 preflight");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(
        output.status.code(),
        Some(2),
        "`gate3` must exit 2 until M3 so it never falsely reports PASS; stdout:\n{stdout}"
    );
    assert!(stdout.contains("STATUS: M0 PREFLIGHT ONLY"));
}

#[test]
fn gate1_and_gate2_load_frozen_policies_accurately() {
    let root = repo_root();

    let g1 = load_gate1_config(&root).expect("load gate1 config");
    assert_eq!(g1.budget_seconds, 60);
    assert_eq!(g1.wall_timeout_seconds, 90);
    assert_eq!(g1.max_counterexamples, 0);
    assert_eq!(g1.required_properties.len(), 7);

    let wl = load_axiom_whitelist(&root).expect("load axiom whitelist");
    assert_eq!(wl.lean_toolchain, "leanprover/lean4:v4.37.0");
    assert_eq!(
        wl.doppio_sha256,
        "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa"
    );
    assert_eq!(
        wl.allowed_axioms,
        vec![
            "propext".to_string(),
            "Quot.sound".to_string(),
            "Classical.choice".to_string()
        ]
    );

    let g2 = load_gate2_targets(&root).expect("load gate2 targets");
    assert_eq!(g2.max_sorry_count, 0);
    assert!(g2.reject_non_empty_leanexport_stderr);
    assert!(g2.require_comparator_match);
    assert!(g2.require_doppio_sha256_pin);
    assert!(g2.require_tracer_pid_zero);
}

#[test]
fn gate2_fails_closed_on_tampered_doppio_sha256() {
    let bogus_doppio = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("bogus_doppio_{}.bin", std::process::id()));
    fs::write(&bogus_doppio, b"not-the-real-doppio-binary").expect("write bogus doppio");

    let output = Command::new(harness_bin())
        .arg("gate2")
        .env("QME_DOPPIO_BIN", &bogus_doppio)
        .current_dir(repo_root())
        .output()
        .expect("run gate2 with tampered doppio");

    let _ = fs::remove_file(&bogus_doppio);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(1),
        "gate2 MUST fail closed (exit 1) when doppio SHA-256 does not match; stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("SHA-256 MISMATCH") && stderr.contains("GATE 2: FAIL"),
        "expected SHA-256 MISMATCH diagnostic; stderr:\n{stderr}"
    );
}

fn copy_file_into(src_root: &Path, dst_root: &Path, rel: &str) {
    let dst = dst_root.join(rel);
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent).expect("create parent dir");
    }
    fs::copy(src_root.join(rel), &dst).expect("copy frozen file");
}

#[test]
fn gate2_fails_closed_on_banned_lean_sorry_in_isolated_workspace() {
    let root = repo_root();
    let tmp_ws = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("qme_gate2_sorry_ws_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_ws);
    fs::create_dir_all(tmp_ws.join("proofs")).expect("create tmp proofs dir");

    // Anchor find_repo_root() to tmp_ws and copy untouched frozen Stage A files + manifest.
    fs::write(tmp_ws.join("Cargo.toml"), "[workspace]\n").expect("write anchor Cargo.toml");
    for rel in [
        "specs/SHA256SUMS",
        "specs/axiom_whitelist.toml",
        "specs/core_qme_calculus.md",
        "specs/semantic_zoom_contract.md",
        "specs/async_channel_l3.md",
        "benchmarks/frozen/benchmark_targets.toml",
        "benchmarks/frozen/challenge.ndjson",
        "benchmarks/frozen/metatheory_challenges.lean",
    ] {
        copy_file_into(&root, &tmp_ws, rel);
    }

    fs::write(
        tmp_ws.join("proofs/lean-toolchain"),
        "leanprover/lean4:v4.37.0\n",
    )
    .expect("write lean-toolchain");
    fs::write(
        tmp_ws.join("proofs/SorryTrap.lean"),
        "theorem fake : False := by\n  sorry\n",
    )
    .expect("write SorryTrap.lean");

    let output = Command::new(harness_bin())
        .arg("gate2")
        .current_dir(&tmp_ws)
        .output()
        .expect("run gate2 against sorry workspace");

    let _ = fs::remove_dir_all(&tmp_ws);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(1),
        "gate2 MUST fail closed (exit 1) when proofs/ contains sorry; stderr:\n{stderr}"
    );
    assert!(
        stderr.contains("banned Lean token") && stderr.contains("sorry"),
        "expected banned Lean token diagnostic for sorry; stderr:\n{stderr}"
    );
}

#[test]
fn gate1_runs_end_to_end_and_passes_with_zero_counterexamples() {
    let output = Command::new(harness_bin())
        .arg("gate1")
        .env("PROPTEST_CASES", "16")
        .current_dir(repo_root())
        .output()
        .expect("run gate1");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "qme-harness gate1 failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(stdout.contains("GATE 1: PASS"));
    assert!(stdout.contains("0 counterexamples"));
    assert!(stdout.contains("7/7 required properties covered"));
}

#[test]
fn gate2_runs_end_to_end_and_passes_on_workspace() {
    let output = Command::new(harness_bin())
        .arg("gate2")
        .current_dir(repo_root())
        .output()
        .expect("run gate2");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "qme-harness gate2 failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(stdout.contains("GATE 2: PASS"));
    assert!(stdout.contains("0 banned tokens"));
    assert!(stdout.contains("Axiom Closure Audit: PASS"));
    assert!(stdout.contains("35 axioms justified by the solution"));
    assert!(stdout.contains("matched frozen `benchmarks/frozen/challenge.ndjson`"));
}
