//! End-to-end integration tests for `qme-harness`
//! (`check-governance`, `demo`, `gate1`, `gate2`, and `gate3`).

#![forbid(unsafe_code)]

use qme_harness::gate1::load_gate1_config;
use qme_harness::gate2::{load_axiom_whitelist, load_gate2_targets};
use qme_harness::gate3::{GateMetrics, load_gate3_config, load_jsonl_receipts};
use qme_harness::governance::compute_file_sha256_hex;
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
fn gate3_runs_end_to_end_and_passes_all_frozen_thresholds() {
    let root = repo_root();
    let pid = std::process::id();
    let tmp_dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("qme_gate3_it_{pid}"));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let jsonl_path = tmp_dir.join("results.jsonl");
    let scorecard_path = tmp_dir.join("scorecard.md");

    // 1. Run real Gate 3 end-to-end on workspace with JSONL receipt + Markdown scorecard.
    let output = Command::new(harness_bin())
        .args(["gate3", "--label", "it-pass", "--record-jsonl"])
        .arg(&jsonl_path)
        .arg("--scorecard")
        .arg(&scorecard_path)
        .current_dir(&root)
        .output()
        .expect("run gate3");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "qme-harness gate3 failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(stdout.contains("GATE 3: PASS [KEEP]"), "stdout:\n{stdout}");
    assert!(stdout.contains("Frozen Integrity   : PASS (7/7"));

    // Verify valid JSONL receipt written cleanly.
    let rows: Vec<GateMetrics> = load_jsonl_receipts(&jsonl_path).expect("parse GateMetrics JSONL");
    assert_eq!(rows.len(), 1);
    let row = &rows[0];
    assert!(row.passed);
    assert_eq!(row.decision, "KEEP");
    assert_eq!(row.label, "it-pass");
    assert_eq!(row.frozen_specs_verified, 7);
    assert_eq!(row.spurious_widget_reloads, 0);
    assert!(row.incremental_check_latency_ms <= 250.0);
    assert!(row.runtime_vs_rust_ratio > 0.0 && row.runtime_vs_rust_ratio <= 1.05);
    assert!(row.oneshot_handler_resume_ns > 0.0 && row.oneshot_handler_resume_ns <= 15.0);
    assert_eq!(row.grade0_binary_overhead_bytes, 0);
    assert!(row.grade0_sha256_equal);
    assert!(row.zoom_compression_ratio >= 10.0);
    assert_eq!(row.explicit_liveness_badge_coverage, 1.0);
    assert_eq!(row.l0_to_l1_badge, "TS");
    assert_eq!(row.composite_badge, "LIVE");
    assert!(row.smt_discharged > 0);
    assert!(row.wet_closure_verified);
    assert!(row.ti_laundering_blocked);

    // Verify Markdown scorecard generated cleanly.
    let scorecard = fs::read_to_string(&scorecard_path).expect("read scorecard");
    assert!(scorecard.contains("# Core-QME Gate 3 Benchmark Scorecard"));
    assert!(scorecard.contains("`it-pass`"));
    assert!(scorecard.contains("**KEEP**"));

    // 2. Fail-closed test: tampered/impossible threshold in an isolated workspace MUST exit 1!
    let bad_ws = tmp_dir.join("impossible_threshold_ws");
    fs::create_dir_all(&bad_ws).expect("create bad_ws");
    fs::write(bad_ws.join("Cargo.toml"), "[workspace]\n").expect("write anchor Cargo.toml");
    for rel in [
        "specs/axiom_whitelist.toml",
        "specs/core_qme_calculus.md",
        "specs/semantic_zoom_contract.md",
        "specs/async_channel_l3.md",
        "benchmarks/frozen/challenge.ndjson",
        "benchmarks/frozen/metatheory_challenges.lean",
        "examples/async_channel_l3.qme",
        "examples/sieve_of_eratosthenes.qme",
        "examples/effect_handler_bench.qme",
    ] {
        copy_file_into(&root, &bad_ws, rel);
    }
    let orig_targets = fs::read_to_string(root.join("benchmarks/frozen/benchmark_targets.toml"))
        .expect("read benchmark_targets.toml");
    let impossible_targets = orig_targets.replace(
        "zoom_compression_ratio_min = 10.0",
        "zoom_compression_ratio_min = 9999.0",
    );
    let targets_dst = bad_ws.join("benchmarks/frozen/benchmark_targets.toml");
    fs::create_dir_all(targets_dst.parent().unwrap()).expect("create frozen dir");
    fs::write(&targets_dst, impossible_targets).expect("write impossible targets");

    // Recompute SHA256SUMS for the isolated workspace so Step 1 passes and Step 4 enforces the threshold.
    let mut manifest = String::new();
    for rel in [
        "specs/axiom_whitelist.toml",
        "specs/core_qme_calculus.md",
        "specs/semantic_zoom_contract.md",
        "specs/async_channel_l3.md",
        "benchmarks/frozen/benchmark_targets.toml",
        "benchmarks/frozen/challenge.ndjson",
        "benchmarks/frozen/metatheory_challenges.lean",
    ] {
        let hex = compute_file_sha256_hex(&bad_ws.join(rel)).expect("sha256");
        manifest.push_str(&format!("{hex}  {rel}\n"));
    }
    fs::write(bad_ws.join("specs/SHA256SUMS"), manifest).expect("write temp SHA256SUMS");

    let bad_out = Command::new(harness_bin())
        .arg("gate3")
        .current_dir(&bad_ws)
        .output()
        .expect("run gate3 with impossible threshold");
    let bad_stderr = String::from_utf8_lossy(&bad_out.stderr);
    assert_eq!(
        bad_out.status.code(),
        Some(1),
        "gate3 MUST fail closed (exit 1) when an impossible threshold is violated; stderr:\n{bad_stderr}"
    );
    assert!(
        bad_stderr.contains("GATE 3: FAIL") && bad_stderr.contains("zoom_compression_ratio"),
        "expected zoom_compression_ratio failure diagnostic; stderr:\n{bad_stderr}"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn gate1_gate2_and_gate3_load_frozen_policies_accurately() {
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

    let g3 = load_gate3_config(&root).expect("load gate3 config");
    assert_eq!(g3.incremental_check_latency_ms_max, 250.0);
    assert_eq!(g3.prototype_loc_scale, 100_000);
    assert_eq!(g3.spurious_widget_reloads_max, 0);
    assert_eq!(g3.runtime_vs_rust_ratio_max, 1.05);
    assert_eq!(g3.oneshot_handler_resume_ns_max, 15.0);
    assert_eq!(g3.grade0_binary_overhead_bytes_max, 0);
    assert_eq!(g3.zoom_compression_ratio_min, 10.0);
    assert_eq!(g3.explicit_liveness_badge_coverage_min, 1.0);
    assert!(g3.require_wet_closure);
    assert!(g3.forbid_ti_under_live_laundering);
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
