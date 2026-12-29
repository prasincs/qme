//! Gate 1 Pure-Rust Soundness Property Fuzzing Runner (`qme-harness gate1`).
//!
//! Reads `[gate1_fuzz]` from `benchmarks/frozen/benchmark_targets.toml`, executes:
//! 1. `cargo test -p qme-core --lib`
//! 2. `cargo test -p qme-core --test gate1_soundness_props`
//! 3. `.qme` examples & adversarial soundness suite (`examples/`)
//!
//! Enforces the configured wall-clock timeout, forwards all compiler/test/fuzzer
//! stdout and stderr verbatim, verifies zero counterexamples and coverage of all
//! required properties, and exits `0` ONLY when every check passes.

use crate::playground::run_suite;
use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};
use toml::Value as TomlValue;

/// Parsed `[gate1_fuzz]` policy from `benchmarks/frozen/benchmark_targets.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Gate1Config {
    pub budget_seconds: u64,
    pub wall_timeout_seconds: u64,
    pub max_counterexamples: u64,
    pub required_properties: Vec<String>,
}

/// Captured outcome of a subprocess executed under a strict wall-clock timeout.
#[derive(Debug, Clone)]
pub struct CommandOutcome {
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub stdout: String,
    pub stderr: String,
    pub elapsed: Duration,
}

impl CommandOutcome {
    pub fn succeeded(&self) -> bool {
        !self.timed_out && self.exit_code == Some(0)
    }
}

/// Summary parsed from `cargo test` stdout (`test result: ...`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CargoTestSummary {
    pub passed: u64,
    pub failed: u64,
    pub ignored: u64,
    pub passed_test_names: Vec<String>,
    pub failed_test_names: Vec<String>,
}

/// Loads and validates `[gate1_fuzz]` from `benchmarks/frozen/benchmark_targets.toml`.
pub fn load_gate1_config(repo_root: &Path) -> Result<Gate1Config, String> {
    let path = repo_root.join("benchmarks/frozen/benchmark_targets.toml");
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    parse_gate1_config_toml(&raw)
}

/// Parses `[gate1_fuzz]` TOML content (fail-closed on missing or invalid fields).
pub fn parse_gate1_config_toml(raw: &str) -> Result<Gate1Config, String> {
    let val: TomlValue = toml::from_str(raw)
        .map_err(|e| format!("invalid TOML in benchmark_targets.toml: {e}"))?;
    let table = val
        .get("gate1_fuzz")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| "benchmark_targets.toml missing `[gate1_fuzz]` table".to_string())?;

    let budget_seconds = table
        .get("budget_seconds")
        .and_then(TomlValue::as_integer)
        .and_then(|v| u64::try_from(v).ok())
        .filter(|&v| v > 0)
        .ok_or_else(|| "`[gate1_fuzz].budget_seconds` must be a positive integer".to_string())?;

    let wall_timeout_seconds = table
        .get("wall_timeout_seconds")
        .and_then(TomlValue::as_integer)
        .and_then(|v| u64::try_from(v).ok())
        .filter(|&v| v > 0)
        .ok_or_else(|| {
            "`[gate1_fuzz].wall_timeout_seconds` must be a positive integer".to_string()
        })?;

    let max_counterexamples = table
        .get("max_counterexamples")
        .and_then(TomlValue::as_integer)
        .and_then(|v| u64::try_from(v).ok())
        .ok_or_else(|| {
            "`[gate1_fuzz].max_counterexamples` must be a non-negative integer".to_string()
        })?;

    let required_properties: Vec<String> = table
        .get("required_properties")
        .and_then(TomlValue::as_array)
        .ok_or_else(|| "`[gate1_fuzz].required_properties` must be a string array".to_string())?
        .iter()
        .map(|item| {
            item.as_str()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(ToOwned::to_owned)
                .ok_or_else(|| {
                    "`[gate1_fuzz].required_properties` entries must be non-empty strings"
                        .to_string()
                })
        })
        .collect::<Result<Vec<_>, _>>()?;

    if required_properties.is_empty() {
        return Err("`[gate1_fuzz].required_properties` must not be empty".to_string());
    }

    Ok(Gate1Config {
        budget_seconds,
        wall_timeout_seconds,
        max_counterexamples,
        required_properties,
    })
}

/// Runs a subprocess under a strict wall-clock timeout while streaming stdout & stderr verbatim
/// and capturing both streams without pipe deadlocks.
pub fn run_command_with_timeout(
    cmd: &mut Command,
    timeout: Duration,
    forward_verbatim: bool,
) -> Result<CommandOutcome, String> {
    let start = Instant::now();
    let deadline = start + timeout;

    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to spawn subprocess: {e}"))?;

    let child_stdout = child
        .stdout
        .take()
        .ok_or_else(|| "failed to capture child stdout".to_string())?;
    let child_stderr = child
        .stderr
        .take()
        .ok_or_else(|| "failed to capture child stderr".to_string())?;

    let (tx_out, rx_out) = mpsc::channel();
    let (tx_err, rx_err) = mpsc::channel();

    let out_handle = thread::spawn(move || {
        let buf = drain_stream(child_stdout, StreamTarget::Stdout, forward_verbatim);
        let _ = tx_out.send(buf);
    });
    let err_handle = thread::spawn(move || {
        let buf = drain_stream(child_stderr, StreamTarget::Stderr, forward_verbatim);
        let _ = tx_err.send(buf);
    });

    let mut timed_out = false;
    let mut exit_code = None;

    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                exit_code = status.code();
                break;
            }
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    let _ = child.kill();
                    let _ = child.wait();
                    break;
                }
                thread::sleep(Duration::from_millis(25));
            }
            Err(err) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("error polling subprocess status: {err}"));
            }
        }
    }

    let (stdout_bytes, stderr_bytes) = if timed_out {
        let out = rx_out
            .recv_timeout(Duration::from_millis(500))
            .unwrap_or_default();
        let err = rx_err
            .recv_timeout(Duration::from_millis(500))
            .unwrap_or_default();
        (out, err)
    } else {
        let _ = out_handle.join();
        let _ = err_handle.join();
        let out = rx_out.recv().unwrap_or_default();
        let err = rx_err.recv().unwrap_or_default();
        (out, err)
    };

    Ok(CommandOutcome {
        exit_code,
        timed_out,
        stdout: String::from_utf8_lossy(&stdout_bytes).into_owned(),
        stderr: String::from_utf8_lossy(&stderr_bytes).into_owned(),
        elapsed: start.elapsed(),
    })
}

#[derive(Clone, Copy)]
enum StreamTarget {
    Stdout,
    Stderr,
}

fn drain_stream<R: Read>(mut reader: R, target: StreamTarget, forward_verbatim: bool) -> Vec<u8> {
    let mut collected = Vec::new();
    let mut chunk = [0u8; 4096];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                collected.extend_from_slice(&chunk[..n]);
                if forward_verbatim {
                    match target {
                        StreamTarget::Stdout => {
                            let mut out = io::stdout().lock();
                            let _ = out.write_all(&chunk[..n]);
                            let _ = out.flush();
                        }
                        StreamTarget::Stderr => {
                            let mut err = io::stderr().lock();
                            let _ = err.write_all(&chunk[..n]);
                            let _ = err.flush();
                        }
                    }
                }
            }
            Err(_) => break,
        }
    }
    collected
}

/// Parses `cargo test` stdout into passed/failed test names and aggregate counts.
pub fn parse_cargo_test_output(stdout: &str) -> CargoTestSummary {
    let mut summary = CargoTestSummary::default();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("test ") {
            if let Some(name) = rest.strip_suffix(" ... ok") {
                summary.passed_test_names.push(name.trim().to_string());
            } else if let Some(name) = rest.strip_suffix(" ... FAILED") {
                summary.failed_test_names.push(name.trim().to_string());
            }
        }
        if let Some(rest) = trimmed.strip_prefix("test result:") {
            // Format: `test result: ok. 12 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out`
            for part in rest.split(';') {
                let tokens: Vec<&str> = part.split_whitespace().collect();
                for window in tokens.windows(2) {
                    if let Ok(n) = window[0].parse::<u64>() {
                        match window[1] {
                            "passed" => summary.passed += n,
                            "failed" => summary.failed += n,
                            "ignored" => summary.ignored += n,
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    summary
}

/// Checks that every required property in `[gate1_fuzz].required_properties` is covered by at
/// least one executed passing test name in `gate1_soundness_props`.
pub fn check_required_property_coverage(
    required_properties: &[String],
    passed_test_names: &[String],
) -> Vec<String> {
    let normalized_tests: Vec<String> = passed_test_names
        .iter()
        .map(|t| t.to_ascii_lowercase())
        .collect();

    let mut missing = Vec::new();
    for prop in required_properties {
        let prop_lower = prop.to_ascii_lowercase();
        let covered = normalized_tests.iter().any(|test_name| {
            if test_name.contains(&prop_lower) {
                return true;
            }
            // Match key domain stems if test names use concise prefixes/variants.
            let stems: &[&str] = match prop_lower.as_str() {
                "progress" => &["progress"],
                "preservation" => &["preservation", "subject_reduction"],
                "qtt_zero_non_promotability" => {
                    &["qtt_zero", "zero_non_promot", "qtt_semiring", "non_promotab"]
                }
                "mode_integrity_unique_once_local" => {
                    &["mode_integrity", "unique_once_local", "mode_lattice", "closure_capture"]
                }
                "control_flow_linearity_multishot_abortive" => {
                    &["control_flow_linearity", "cfl_", "multishot", "abortive"]
                }
                "cbpv_fire_triangle_safety" => &["fire_triangle", "cbpv_fire"],
                "grade0_obs0_erasure_equivalence" => {
                    &["erasure_equivalence", "obs0_erasure", "grade0_obs0", "grade0_erasure"]
                }
                _ => &[],
            };
            stems.iter().any(|stem| test_name.contains(stem))
        });
        if !covered {
            missing.push(prop.clone());
        }
    }
    missing
}

fn remaining_budget(start: Instant, total_timeout: Duration) -> Result<Duration, String> {
    let elapsed = start.elapsed();
    if elapsed >= total_timeout {
        Err(format!(
            "Gate 1 wall-clock timeout ({}s) exceeded after {:.2}s",
            total_timeout.as_secs(),
            elapsed.as_secs_f64()
        ))
    } else {
        Ok(total_timeout - elapsed)
    }
}

/// Runs Gate 1 end-to-end and returns process exit code (`0` ONLY on full PASS with 0 counterexamples).
pub fn run_gate1(repo_root: &Path) -> u8 {
    match run_gate1_inner(repo_root) {
        Ok(()) => 0,
        Err(err) => {
            eprintln!("========================================================================");
            eprintln!("GATE 1: FAIL — {err}");
            eprintln!("========================================================================");
            1
        }
    }
}

fn run_gate1_inner(repo_root: &Path) -> Result<(), String> {
    let config = load_gate1_config(repo_root)?;
    let start = Instant::now();
    let total_timeout = Duration::from_secs(config.wall_timeout_seconds);

    println!("========================================================================");
    println!("  Core-QME Gate 1: Pure-Rust Soundness Property Fuzzing");
    println!("========================================================================");
    println!("Budget Target       : {}s", config.budget_seconds);
    println!("Wall-Clock Timeout  : {}s", config.wall_timeout_seconds);
    println!("Max Counterexamples : {}", config.max_counterexamples);
    println!(
        "Required Properties : {} ({})",
        config.required_properties.len(),
        config.required_properties.join(", ")
    );
    if let Ok(cases) = env::var("PROPTEST_CASES") {
        println!("PROPTEST_CASES      : {cases}");
    }
    if let Ok(seed) = env::var("BOLERO_RANDOM_SEED") {
        println!("BOLERO_RANDOM_SEED  : {seed}");
    }
    println!();

    let cargo_bin = env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());

    // Step 1: `cargo test -p qme-core --lib`
    println!("[Step 1/3] Running `cargo test -p qme-core --lib`...");
    let rem1 = remaining_budget(start, total_timeout)?;
    let mut cmd_lib = Command::new(&cargo_bin);
    cmd_lib
        .args(["test", "-p", "qme-core", "--lib"])
        .current_dir(repo_root);
    let lib_out = run_command_with_timeout(&mut cmd_lib, rem1, true)?;
    if lib_out.timed_out {
        return Err(format!(
            "`cargo test -p qme-core --lib` exceeded Gate 1 wall-clock timeout ({}s)",
            config.wall_timeout_seconds
        ));
    }
    let lib_summary = parse_cargo_test_output(&lib_out.stdout);
    if !lib_out.succeeded() || lib_summary.failed > 0 || lib_summary.passed == 0 {
        return Err(format!(
            "`cargo test -p qme-core --lib` failed (exit={:?}, passed={}, failed={})",
            lib_out.exit_code, lib_summary.passed, lib_summary.failed
        ));
    }
    println!(
        "[Step 1/3] PASS — {} unit test(s) passed, 0 failed ({:.2}s)",
        lib_summary.passed,
        lib_out.elapsed.as_secs_f64()
    );
    println!();

    // Step 2: `cargo test -p qme-core --test gate1_soundness_props`
    println!("[Step 2/3] Running `cargo test -p qme-core --test gate1_soundness_props`...");
    let rem2 = remaining_budget(start, total_timeout)?;
    let mut cmd_props = Command::new(&cargo_bin);
    cmd_props
        .args(["test", "-p", "qme-core", "--test", "gate1_soundness_props"])
        .current_dir(repo_root);
    let props_out = run_command_with_timeout(&mut cmd_props, rem2, true)?;
    if props_out.timed_out {
        return Err(format!(
            "`cargo test -p qme-core --test gate1_soundness_props` exceeded Gate 1 wall-clock timeout ({}s)",
            config.wall_timeout_seconds
        ));
    }
    let props_summary = parse_cargo_test_output(&props_out.stdout);
    let counterexamples = props_summary.failed;
    if !props_out.succeeded()
        || counterexamples > config.max_counterexamples
        || counterexamples > 0
        || props_summary.passed == 0
    {
        return Err(format!(
            "`gate1_soundness_props` failed (exit={:?}, passed={}, counterexamples/failed={}, failing_tests={:?})",
            props_out.exit_code,
            props_summary.passed,
            counterexamples,
            props_summary.failed_test_names
        ));
    }
    let missing_props =
        check_required_property_coverage(&config.required_properties, &props_summary.passed_test_names);
    if !missing_props.is_empty() {
        return Err(format!(
            "`gate1_soundness_props` missing coverage for required property/properties: {}",
            missing_props.join(", ")
        ));
    }
    println!(
        "[Step 2/3] PASS — {} property test(s) passed, 0 counterexamples, {}/{} required properties covered ({:.2}s)",
        props_summary.passed,
        config.required_properties.len(),
        config.required_properties.len(),
        props_out.elapsed.as_secs_f64()
    );
    println!();

    // Step 3: `.qme` examples & adversarial soundness suite
    println!("[Step 3/3] Running `.qme` examples & adversarial soundness suite...");
    let _rem3 = remaining_budget(start, total_timeout)?;
    let examples_dir = repo_root.join("examples");
    let suite_ok = run_suite(&examples_dir)?;
    let _ = remaining_budget(start, total_timeout)?;
    if !suite_ok {
        return Err("`.qme` examples & adversarial soundness suite reported failures".to_string());
    }
    println!("[Step 3/3] PASS — `.qme` adversarial soundness suite verified");
    println!();

    let total_elapsed = start.elapsed();
    println!("========================================================================");
    println!(
        "GATE 1: PASS — 0 counterexamples | {} unit + {} property tests + adversarial `.qme` suite ({:.2}s / {}s cap)",
        lib_summary.passed,
        props_summary.passed,
        total_elapsed.as_secs_f64(),
        config.wall_timeout_seconds
    );
    println!("========================================================================");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_gate1_config_reads_valid_toml() {
        let toml = r#"
[gate1_fuzz]
budget_seconds = 60
wall_timeout_seconds = 90
max_counterexamples = 0
required_properties = [
  "progress",
  "preservation",
  "qtt_zero_non_promotability",
]
"#;
        let cfg = parse_gate1_config_toml(toml).expect("valid config");
        assert_eq!(cfg.budget_seconds, 60);
        assert_eq!(cfg.wall_timeout_seconds, 90);
        assert_eq!(cfg.max_counterexamples, 0);
        assert_eq!(cfg.required_properties.len(), 3);
    }

    #[test]
    fn parse_gate1_config_rejects_missing_or_zero_timeout() {
        let bad = r#"
[gate1_fuzz]
budget_seconds = 60
wall_timeout_seconds = 0
max_counterexamples = 0
required_properties = ["progress"]
"#;
        assert!(parse_gate1_config_toml(bad).is_err());
        assert!(parse_gate1_config_toml("[meta]\nstage = \"x\"").is_err());
    }

    #[test]
    fn parse_cargo_test_output_extracts_passed_and_failed_counts() {
        let sample = "\
running 3 tests
test prop_progress_well_typed ... ok
test prop_preservation_steps ... FAILED
test prop_qtt_zero_non_promotability ... ok

test result: FAILED. 2 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.12s
";
        let summary = parse_cargo_test_output(sample);
        assert_eq!(summary.passed, 2);
        assert_eq!(summary.failed, 1);
        assert_eq!(
            summary.passed_test_names,
            vec![
                "prop_progress_well_typed".to_string(),
                "prop_qtt_zero_non_promotability".to_string()
            ]
        );
        assert_eq!(
            summary.failed_test_names,
            vec!["prop_preservation_steps".to_string()]
        );
    }

    #[test]
    fn required_property_coverage_detects_missing_and_present() {
        let req = vec![
            "progress".to_string(),
            "preservation".to_string(),
            "qtt_zero_non_promotability".to_string(),
            "cbpv_fire_triangle_safety".to_string(),
        ];
        let tests = vec![
            "prop_progress_closed_terms".to_string(),
            "prop_preservation_subject_reduction".to_string(),
            "prop_qtt_zero_non_promotability".to_string(),
        ];
        let missing = check_required_property_coverage(&req, &tests);
        assert_eq!(missing, vec!["cbpv_fire_triangle_safety".to_string()]);
    }

    #[test]
    fn command_timeout_kills_slow_process() {
        let mut cmd = Command::new("sleep");
        cmd.arg("5");
        let outcome =
            run_command_with_timeout(&mut cmd, Duration::from_millis(120), false).expect("spawn");
        assert!(outcome.timed_out);
        assert!(!outcome.succeeded());
    }
}
