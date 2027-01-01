//! Gate 2 Mechanized Lean 4 & Binary-Verified Doppio Runner (`qme-harness gate2`).
//!
//! Enforces the full Gate 2 verification pipeline and all 4 Doppio guardrails:
//! 1. Policy & frozen integrity: parses `specs/axiom_whitelist.toml` and
//!    `benchmarks/frozen/benchmark_targets.toml` `[gate2_metatheory]`, and verifies
//!    `specs/SHA256SUMS` SHA-256 integrity.
//! 2. Process integrity (Guardrail 4): verifies `/proc/self/status` `TracerPid: 0` on Linux.
//! 3. Static proof hygiene: verifies `proofs/lean-toolchain` matches `[lean].toolchain` and
//!    scans every `proofs/**/*.lean` (excluding `.lake/`) for banned Lean tokens.
//! 4. Lean build: runs `lake build` in `proofs/` with `~/.elan/bin` on `PATH`, forwarding
//!    stdout/stderr verbatim.
//! 5. Axiom closure audit: runs `lake env lean AxiomAudit.lean` in `proofs/`, forwarding
//!    stdout/stderr verbatim, and verifies every `#print axioms` result is strictly a subset
//!    of `{propext, Quot.sound, Classical.choice}`.
//! 6. Pinned `doppio` SHA-256 verification (Guardrail 4): locates `doppio` (honoring
//!    `QME_DOPPIO_BIN` or `$HOME/.cache/core-qme/bin/doppio`) and verifies pure-Rust SHA-256
//!    matches `specs/axiom_whitelist.toml` `[doppio].sha256`.
//! 7. Export, Comparator, Platform & Exit-Code Routing (Guardrails 1–3):
//!    - `lake env leanexport CoreQME`: rejects non-empty stderr or empty `.ndjson`.
//!    - Comparator: when `benchmarks/frozen/challenge.ndjson` exists, verifies it is pinned
//!      in `specs/SHA256SUMS` and runs `lake env con-ron --compare` (or `con-leche --compare`).
//!    - Platform routing: `doppio` on x86-64 Linux; `con-ron`/`con-leche` on non-x86-64 hosts.
//!    - Exit-code routing: `doppio` exit 0 = accept, exit 1 = hard reject, exit 2 = route to
//!      `con-ron`/`con-leche`, exit 3 = retry with `--work-gib` (4, 8) then route to
//!      `con-ron`/`con-leche`.
//!
//! NEVER fakes a PASS — exits non-zero if any required tool, proof build, axiom audit,
//! SHA-256 pin, or checker step fails.

use crate::gate1::{CommandOutcome, run_command_with_timeout};
use crate::governance::{compute_file_sha256_hex, verify_frozen_specs_sha256};
use crate::preflight::read_tracer_pid;
use std::collections::BTreeSet;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use toml::Value as TomlValue;

/// Per-subprocess generous timeout for Lean/Doppio steps (10 minutes).
const SUBPROCESS_TIMEOUT: Duration = Duration::from_secs(600);

/// Parsed policy from `specs/axiom_whitelist.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxiomWhitelistConfig {
    pub lean_toolchain: String,
    pub allowed_axioms: Vec<String>,
    pub doppio_commit: String,
    pub doppio_binary_path_in_repo: String,
    pub doppio_sha256: String,
    pub banned_lean_tokens: Vec<String>,
}

/// Parsed `[gate2_metatheory]` policy from `benchmarks/frozen/benchmark_targets.toml`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Gate2TargetsConfig {
    pub max_sorry_count: u64,
    pub reject_non_empty_leanexport_stderr: bool,
    pub require_comparator_match: bool,
    pub require_doppio_sha256_pin: bool,
    pub require_tracer_pid_zero: bool,
    pub allowed_axioms: Vec<String>,
}

/// Parsed `#print axioms` entry for a single Lean theorem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxiomAuditEntry {
    pub theorem: String,
    pub axioms: Vec<String>,
}

/// Guardrail 3 platform routing decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckerBackend {
    Doppio,
    ConRonOrConLeche,
}

/// Guardrail 2 `doppio` exit-code classification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DoppioExitAction {
    Accept,
    HardReject(String),
    FallbackToConRon(String),
    RetryWorkGibThenFallback(String),
}

/// Loads `specs/axiom_whitelist.toml`.
pub fn load_axiom_whitelist(repo_root: &Path) -> Result<AxiomWhitelistConfig, String> {
    let path = repo_root.join("specs/axiom_whitelist.toml");
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    parse_axiom_whitelist_toml(&raw)
}

/// Parses `specs/axiom_whitelist.toml` (fail-closed on missing or invalid fields).
pub fn parse_axiom_whitelist_toml(raw: &str) -> Result<AxiomWhitelistConfig, String> {
    let val: TomlValue = toml::from_str(raw)
        .map_err(|e| format!("invalid TOML in specs/axiom_whitelist.toml: {e}"))?;

    let lean = val
        .get("lean")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| "specs/axiom_whitelist.toml missing `[lean]` table".to_string())?;
    let lean_toolchain = lean
        .get("toolchain")
        .and_then(TomlValue::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| "specs/axiom_whitelist.toml missing `[lean].toolchain`".to_string())?
        .to_string();
    let allowed_axioms = parse_string_array(
        lean.get("allowed_axioms"),
        "specs/axiom_whitelist.toml `[lean].allowed_axioms`",
    )?;

    let doppio = val
        .get("doppio")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| "specs/axiom_whitelist.toml missing `[doppio]` table".to_string())?;
    let doppio_commit = doppio
        .get("commit")
        .and_then(TomlValue::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| "specs/axiom_whitelist.toml missing `[doppio].commit`".to_string())?
        .to_string();
    let doppio_binary_path_in_repo = doppio
        .get("binary_path_in_repo")
        .and_then(TomlValue::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            "specs/axiom_whitelist.toml missing `[doppio].binary_path_in_repo`".to_string()
        })?
        .to_string();
    let doppio_sha256 = doppio
        .get("sha256")
        .and_then(TomlValue::as_str)
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| s.len() == 64 && s.chars().all(|c| c.is_ascii_hexdigit()))
        .ok_or_else(|| {
            "specs/axiom_whitelist.toml `[doppio].sha256` must be a valid 64-hex SHA-256"
                .to_string()
        })?;

    let hooks = val
        .get("hooks")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| "specs/axiom_whitelist.toml missing `[hooks]` table".to_string())?;
    let banned_lean_tokens = parse_string_array(
        hooks.get("banned_lean_tokens"),
        "specs/axiom_whitelist.toml `[hooks].banned_lean_tokens`",
    )?;

    Ok(AxiomWhitelistConfig {
        lean_toolchain,
        allowed_axioms,
        doppio_commit,
        doppio_binary_path_in_repo,
        doppio_sha256,
        banned_lean_tokens,
    })
}

/// Loads `[gate2_metatheory]` from `benchmarks/frozen/benchmark_targets.toml`.
pub fn load_gate2_targets(repo_root: &Path) -> Result<Gate2TargetsConfig, String> {
    let path = repo_root.join("benchmarks/frozen/benchmark_targets.toml");
    let raw = fs::read_to_string(&path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    parse_gate2_targets_toml(&raw)
}

/// Parses `[gate2_metatheory]` TOML content (fail-closed on missing or invalid fields).
pub fn parse_gate2_targets_toml(raw: &str) -> Result<Gate2TargetsConfig, String> {
    let val: TomlValue = toml::from_str(raw)
        .map_err(|e| format!("invalid TOML in benchmark_targets.toml: {e}"))?;
    let table = val
        .get("gate2_metatheory")
        .and_then(TomlValue::as_table)
        .ok_or_else(|| "benchmark_targets.toml missing `[gate2_metatheory]` table".to_string())?;

    let max_sorry_count = table
        .get("max_sorry_count")
        .and_then(TomlValue::as_integer)
        .and_then(|v| u64::try_from(v).ok())
        .ok_or_else(|| {
            "`[gate2_metatheory].max_sorry_count` must be a non-negative integer".to_string()
        })?;

    let reject_non_empty_leanexport_stderr = table
        .get("reject_non_empty_leanexport_stderr")
        .and_then(TomlValue::as_bool)
        .ok_or_else(|| {
            "`[gate2_metatheory].reject_non_empty_leanexport_stderr` must be a boolean".to_string()
        })?;

    let require_comparator_match = table
        .get("require_comparator_match")
        .and_then(TomlValue::as_bool)
        .ok_or_else(|| {
            "`[gate2_metatheory].require_comparator_match` must be a boolean".to_string()
        })?;

    let require_doppio_sha256_pin = table
        .get("require_doppio_sha256_pin")
        .and_then(TomlValue::as_bool)
        .ok_or_else(|| {
            "`[gate2_metatheory].require_doppio_sha256_pin` must be a boolean".to_string()
        })?;

    let require_tracer_pid_zero = table
        .get("require_tracer_pid_zero")
        .and_then(TomlValue::as_bool)
        .ok_or_else(|| {
            "`[gate2_metatheory].require_tracer_pid_zero` must be a boolean".to_string()
        })?;

    let allowed_axioms = parse_string_array(
        table.get("allowed_axioms"),
        "benchmark_targets.toml `[gate2_metatheory].allowed_axioms`",
    )?;

    Ok(Gate2TargetsConfig {
        max_sorry_count,
        reject_non_empty_leanexport_stderr,
        require_comparator_match,
        require_doppio_sha256_pin,
        require_tracer_pid_zero,
        allowed_axioms,
    })
}

fn parse_string_array(val: Option<&TomlValue>, field_label: &str) -> Result<Vec<String>, String> {
    let arr = val
        .and_then(TomlValue::as_array)
        .ok_or_else(|| format!("{field_label} must be a non-empty string array"))?;
    let items: Vec<String> = arr
        .iter()
        .map(|item| {
            item.as_str()
                .filter(|s| !s.trim().is_empty())
                .map(ToOwned::to_owned)
                .ok_or_else(|| format!("{field_label} entries must be non-empty strings"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if items.is_empty() {
        return Err(format!("{field_label} must not be empty"));
    }
    Ok(items)
}

/// Guardrail 3: routes x86-64 Linux to `doppio` and non-x86-64 hosts to `con-ron`/`con-leche`.
pub fn select_checker_backend(os: &str, arch: &str) -> CheckerBackend {
    if os == "linux" && arch == "x86_64" {
        CheckerBackend::Doppio
    } else {
        CheckerBackend::ConRonOrConLeche
    }
}

/// Guardrail 2: classifies `doppio` process exit codes.
pub fn classify_doppio_exit(exit_code: Option<i32>) -> DoppioExitAction {
    match exit_code {
        Some(0) => DoppioExitAction::Accept,
        Some(1) => DoppioExitAction::HardReject(
            "doppio exit 1: hard proof rejection by independent kernel".to_string(),
        ),
        Some(2) => DoppioExitAction::FallbackToConRon(
            "doppio exit 2: proof declined (e.g., numeric name >= 10^19); routing to con-ron/con-leche fallback"
                .to_string(),
        ),
        Some(3) => DoppioExitAction::RetryWorkGibThenFallback(
            "doppio exit 3: table/memory bound exceeded; retrying with higher --work-gib or routing to con-ron/con-leche fallback"
                .to_string(),
        ),
        other => DoppioExitAction::HardReject(format!(
            "doppio exited unexpectedly with status {other:?}"
        )),
    }
}

/// Result of the `--work-gib` retry ladder that follows `doppio` exit `3`.
enum WorkGibRetryOutcome {
    /// A retry was accepted by `doppio`.
    Accepted,
    /// `doppio` declined or stayed out of bounds; use the `con-ron`/`con-leche` fallback.
    NeedsFallback,
}

/// Guardrail 2: retries `doppio` with a larger `--work-gib`. A hard reject or timeout is an error.
fn retry_doppio_with_work_gib(
    doppio_bin: &Path,
    ndjson_path: &Path,
) -> Result<WorkGibRetryOutcome, String> {
    for gib in [4u32, 8u32] {
        println!(
            "  -> Retrying `doppio {} --work-gib {gib}`...",
            ndjson_path.display()
        );
        let retry_out = invoke_doppio_once(doppio_bin, ndjson_path, Some(gib))?;
        if retry_out.timed_out {
            return Err(format!("`doppio --work-gib {gib}` timed out"));
        }
        match classify_doppio_exit(retry_out.exit_code) {
            DoppioExitAction::Accept => {
                println!(
                    "[Step 8/8] Export & Kernel    : PASS (`doppio --work-gib {gib}` accepted in {:.2}s)",
                    retry_out.elapsed.as_secs_f64()
                );
                return Ok(WorkGibRetryOutcome::Accepted);
            }
            DoppioExitAction::HardReject(r) => return Err(r),
            DoppioExitAction::FallbackToConRon(_) => {
                return Ok(WorkGibRetryOutcome::NeedsFallback);
            }
            DoppioExitAction::RetryWorkGibThenFallback(_) => {}
        }
    }
    Ok(WorkGibRetryOutcome::NeedsFallback)
}

/// Guardrail 1: validates `leanexport` subprocess exit code, stderr emptiness, and NDJSON output size.
pub fn validate_leanexport_output(
    exit_code: Option<i32>,
    stderr: &str,
    ndjson_stdout: &str,
    reject_non_empty_stderr: bool,
) -> Result<usize, String> {
    if exit_code != Some(0) {
        return Err(format!(
            "leanexport exited non-zero ({exit_code:?}); stderr:\n{stderr}"
        ));
    }
    if reject_non_empty_stderr && !stderr.is_empty() {
        return Err(format!(
            "Guardrail 1 REJECT: leanexport produced non-empty stderr:\n{stderr}"
        ));
    }
    let non_empty_lines = ndjson_stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .count();
    if ndjson_stdout.trim().is_empty() || non_empty_lines == 0 {
        return Err("Guardrail 1 REJECT: leanexport produced empty .ndjson output".to_string());
    }
    Ok(non_empty_lines)
}

/// Scans Lean 4 source content for banned tokens (`sorry`, `sorryAx`, `Admitted`, `admit`,
/// `assume`, `native_decide`, `Lean.ofReduceBool`/`ofReduceBool`, `Lean.trustCompiler`/
/// `trustCompiler`, `@[implemented_by ...]`, `@[extern ...]`, `unsafe`, and ANY standalone
/// `axiom` keyword), skipping `--` line comments, nested `/- ... -/` block comments,
/// character literals, and string literals (failing closed on unterminated strings).
///
/// Delegates to the single canonical implementation in `qme_hooks::scanner::scan_lean_content`.
pub fn scan_lean_source(content: &str) -> Vec<String> {
    qme_hooks::scanner::scan_lean_content(content)
}

/// Parses Lean `#print axioms` output and verifies every theorem's axioms are a subset of
/// `allowed_axioms` (and that at least one theorem was audited with zero Lean errors).
pub fn parse_and_verify_axiom_audit(
    stdout: &str,
    stderr: &str,
    allowed_axioms: &[String],
) -> Result<Vec<AxiomAuditEntry>, String> {
    if !stderr.trim().is_empty() {
        return Err(format!(
            "axiom audit emitted unexpected stderr output:\n{stderr}"
        ));
    }

    let allowed: BTreeSet<&str> = allowed_axioms.iter().map(String::as_str).collect();
    let mut entries = Vec::new();
    let mut errors = Vec::new();

    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.contains("error:") || trimmed.starts_with("error") {
            errors.push(format!("Lean error during axiom audit: {trimmed}"));
            continue;
        }
        if let Some((thm_part, rest)) = trimmed.split_once(" depends on axioms: ") {
            let theorem = thm_part.trim().trim_matches('\'').to_string();
            let list_inner = rest
                .trim()
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .ok_or_else(|| format!("malformed `#print axioms` list: `{trimmed}`"))?;
            let axioms: Vec<String> = list_inner
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(ToOwned::to_owned)
                .collect();
            for ax in &axioms {
                if !allowed.contains(ax.as_str()) {
                    errors.push(format!(
                        "theorem `{theorem}` depends on DISALLOWED axiom `{ax}` (allowed: {allowed_axioms:?})"
                    ));
                }
            }
            entries.push(AxiomAuditEntry { theorem, axioms });
        } else if let Some(thm_part) = trimmed.strip_suffix(" does not depend on any axioms") {
            let theorem = thm_part.trim().trim_matches('\'').to_string();
            entries.push(AxiomAuditEntry {
                theorem,
                axioms: Vec::new(),
            });
        }
    }

    if !errors.is_empty() {
        return Err(errors.join("; "));
    }
    if entries.is_empty() {
        return Err(
            "axiom audit produced 0 `#print axioms` verdicts (refusing vacuous pass)".to_string(),
        );
    }

    Ok(entries)
}

/// Constructs an augmented `PATH` prepending `$ELAN_HOME/bin`, `$HOME/.elan/bin`, and
/// `$HOME/.cache/core-qme/bin` ahead of the inherited `PATH`.
pub fn build_augmented_path() -> OsString {
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Ok(elan_home) = env::var("ELAN_HOME") {
        let p = PathBuf::from(elan_home).join("bin");
        if p.is_dir() {
            dirs.push(p);
        }
    }
    if let Ok(home) = env::var("HOME") {
        let home_path = PathBuf::from(home);
        for rel in [".elan/bin", ".cache/core-qme/bin"] {
            let p = home_path.join(rel);
            if p.is_dir() && !dirs.contains(&p) {
                dirs.push(p);
            }
        }
    }
    if let Some(existing) = env::var_os("PATH") {
        for p in env::split_paths(&existing) {
            if !dirs.contains(&p) {
                dirs.push(p);
            }
        }
    }
    env::join_paths(dirs).unwrap_or_else(|_| env::var_os("PATH").unwrap_or_default())
}

pub(crate) fn find_in_path(name: &str, path_env: &OsStr) -> Option<PathBuf> {
    for dir in env::split_paths(path_env) {
        let cand = dir.join(name);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Locates the pinned `doppio` binary (honoring explicit `QME_DOPPIO_BIN` first, then standard
/// cache/repo/`PATH` locations).
pub fn locate_doppio_binary(
    repo_root: &Path,
    whitelist: &AxiomWhitelistConfig,
    path_env: &OsStr,
) -> Result<PathBuf, String> {
    if let Ok(explicit) = env::var("QME_DOPPIO_BIN") {
        let p = PathBuf::from(explicit.trim());
        if p.is_file() {
            return Ok(p);
        }
        return Err(format!(
            "QME_DOPPIO_BIN is set to `{}` but no file exists there",
            p.display()
        ));
    }

    let mut candidates = Vec::new();
    if let Ok(home) = env::var("HOME") {
        let home_path = PathBuf::from(home);
        candidates.push(home_path.join(".cache/core-qme/bin/doppio"));
        candidates.push(home_path.join(".cache/core-qme/doppio"));
    }
    candidates.push(repo_root.join("target/tools/doppio"));
    candidates.push(repo_root.join(&whitelist.doppio_binary_path_in_repo));

    for cand in &candidates {
        if cand.is_file() {
            return Ok(cand.clone());
        }
    }
    if let Some(in_path) = find_in_path("doppio", path_env) {
        return Ok(in_path);
    }

    Err(format!(
        "pinned `doppio` binary not found (checked QME_DOPPIO_BIN, {}, and PATH)",
        candidates
            .iter()
            .map(|p| p.display().to_string())
            .collect::<Vec<_>>()
            .join(", ")
    ))
}

/// Verifies that the binary at `path` matches `expected_sha256` (case-insensitive 64-hex).
pub fn verify_binary_sha256(path: &Path, expected_sha256: &str) -> Result<String, String> {
    let actual = compute_file_sha256_hex(path)?;
    let expected = expected_sha256.trim().to_ascii_lowercase();
    if actual != expected {
        return Err(format!(
            "Guardrail 4 SHA-256 MISMATCH for `{}`: expected {expected}, got {actual}",
            path.display()
        ));
    }
    Ok(actual)
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error in `{}`: {e}", dir.display()))?;
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().and_then(|n| n.to_str()) == Some(".lake") {
                continue;
            }
            collect_lean_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            out.push(path);
        }
    }
    Ok(())
}

fn run_lake_fallback_checker(
    lake_bin: &Path,
    proofs_dir: &Path,
    path_env: &OsString,
    ndjson_path: &Path,
) -> Result<&'static str, String> {
    for tool in ["con-ron", "con-leche"] {
        println!("  -> Running fallback checker `lake env {tool} {}`...", ndjson_path.display());
        let mut cmd = Command::new(lake_bin);
        cmd.args(["env", tool])
            .arg(ndjson_path)
            .current_dir(proofs_dir)
            .env("PATH", path_env);
        let outcome = run_command_with_timeout(&mut cmd, SUBPROCESS_TIMEOUT, true)?;
        if outcome.timed_out {
            return Err(format!("`lake env {tool}` timed out"));
        }
        if outcome.succeeded() {
            return Ok(tool);
        }
        // If tool wasn't found in lake env, try next fallback; if it rejected the proof (exit 1), fail immediately!
        if outcome.exit_code == Some(1) {
            return Err(format!(
                "fallback checker `{tool}` REJECTED proof (exit 1)"
            ));
        }
        eprintln!(
            "  -> `{tool}` exited {:?}; checking next fallback if available...",
            outcome.exit_code
        );
    }
    Err("all fallback checkers (`con-ron`, `con-leche`) failed or were unavailable".to_string())
}

fn run_comparator_check(
    lake_bin: &Path,
    proofs_dir: &Path,
    path_env: &OsString,
    challenge_path: &Path,
    solution_path: &Path,
) -> Result<&'static str, String> {
    for tool in ["con-ron", "con-leche"] {
        println!(
            "  -> Running comparator `lake env {tool} --compare {} {}`...",
            challenge_path.display(),
            solution_path.display()
        );
        let mut cmd = Command::new(lake_bin);
        cmd.args(["env", tool, "--compare"])
            .arg(challenge_path)
            .arg(solution_path)
            .current_dir(proofs_dir)
            .env("PATH", path_env);
        let outcome = run_command_with_timeout(&mut cmd, SUBPROCESS_TIMEOUT, true)?;
        if outcome.timed_out {
            return Err(format!("comparator `lake env {tool} --compare` timed out"));
        }
        if outcome.succeeded() {
            if outcome.stdout.contains(", 0 axioms justified by the solution") {
                return Err(format!(
                    "Guardrail 1 REJECT: `{}` contains 0 challenge axioms — vacuous comparator check refused",
                    challenge_path.display()
                ));
            }
            return Ok(tool);
        }
        if outcome.exit_code == Some(1) {
            return Err(format!(
                "Guardrail 1 REJECT: comparator `{tool} --compare` rejected challenge/solution match (exit 1)"
            ));
        }
    }
    Err("comparator (`con-ron --compare` / `con-leche --compare`) failed or unavailable".to_string())
}

/// Converts a verified `lean4export 3.1.0` solution NDJSON into a frozen Stage B challenge NDJSON
/// by rewriting every matching target theorem declaration `{"thm": ...}` into a statement-only
/// `{"axiom": {"isUnsafe": false, "levelParams": ..., "name": ..., "type": ...}}` obligation.
///
/// Fails closed if any target theorem is missing from the solution NDJSON.
pub fn convert_solution_ndjson_to_challenge(
    solution_ndjson: &str,
    target_theorems: &[String],
) -> Result<String, String> {
    use serde_json::Value as JsonValue;
    use std::collections::BTreeMap;

    if target_theorems.is_empty() {
        return Err("target_theorems cannot be empty when exporting Stage B challenge".to_string());
    }
    let targets: BTreeSet<&str> = target_theorems.iter().map(String::as_str).collect();
    let mut names: BTreeMap<u64, String> = BTreeMap::new();
    names.insert(0, String::new());
    let mut converted: BTreeSet<String> = BTreeSet::new();
    let mut out = String::with_capacity(solution_ndjson.len());

    for (line_idx, raw_line) in solution_ndjson.lines().enumerate() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val: JsonValue = serde_json::from_str(trimmed).map_err(|e| {
            format!("invalid JSON on NDJSON line {}: {e}", line_idx + 1)
        })?;

        if let Some(id) = val.get("in").and_then(JsonValue::as_u64) {
            if let Some(str_obj) = val.get("str").and_then(JsonValue::as_object) {
                let pre = str_obj.get("pre").and_then(JsonValue::as_u64).unwrap_or(0);
                let part = str_obj
                    .get("str")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("");
                let full = match names.get(&pre).map(String::as_str) {
                    Some("") | None => part.to_string(),
                    Some(prefix) => format!("{prefix}.{part}"),
                };
                names.insert(id, full);
            } else if let Some(num_obj) = val.get("num").and_then(JsonValue::as_object) {
                let pre = num_obj.get("pre").and_then(JsonValue::as_u64).unwrap_or(0);
                let n = num_obj.get("i").and_then(JsonValue::as_u64).unwrap_or(0);
                let full = match names.get(&pre).map(String::as_str) {
                    Some("") | None => n.to_string(),
                    Some(prefix) => format!("{prefix}.{n}"),
                };
                names.insert(id, full);
            }
        }

        if let Some(thm) = val.get("thm").and_then(JsonValue::as_object)
            && let Some(name_id) = thm.get("name").and_then(JsonValue::as_u64)
            && let Some(full_name) = names.get(&name_id)
            && targets.contains(full_name.as_str())
        {
            let level_params = thm
                .get("levelParams")
                .cloned()
                .ok_or_else(|| format!("theorem `{full_name}` missing levelParams"))?;
            let ty = thm
                .get("type")
                .cloned()
                .ok_or_else(|| format!("theorem `{full_name}` missing type"))?;
            let ax = serde_json::json!({
                "axiom": {
                    "isUnsafe": false,
                    "levelParams": level_params,
                    "name": name_id,
                    "type": ty,
                }
            });
            out.push_str(&ax.to_string());
            out.push('\n');
            converted.insert(full_name.clone());
            continue;
        }

        out.push_str(trimmed);
        out.push('\n');
    }

    let missing: Vec<&str> = targets
        .iter()
        .copied()
        .filter(|t| !converted.contains(*t))
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "Stage B challenge export missing {} target theorem(s): {}",
            missing.len(),
            missing.join(", ")
        ));
    }

    Ok(out)
}

/// Runs `AxiomAudit.lean` + `leanexport` and writes a deterministic Stage B challenge NDJSON
/// to `out_path` with all audited headline theorems converted to statement-only `axiom` obligations.
pub fn export_stage_b_challenge(repo_root: &Path, out_path: &Path) -> Result<usize, String> {
    let whitelist = load_axiom_whitelist(repo_root)?;
    let path_env = build_augmented_path();
    let lake_bin = find_in_path("lake", &path_env)
        .ok_or_else(|| "Lean `lake` executable not found in `~/.elan/bin` or `PATH`".to_string())?;
    let proofs_dir = repo_root.join("proofs");

    let mut audit_cmd = Command::new(&lake_bin);
    audit_cmd
        .args(["env", "lean", "AxiomAudit.lean"])
        .current_dir(&proofs_dir)
        .env("PATH", &path_env);
    let audit_out = run_command_with_timeout(&mut audit_cmd, SUBPROCESS_TIMEOUT, false)?;
    if audit_out.timed_out || !audit_out.succeeded() {
        return Err("`lake env lean AxiomAudit.lean` failed".to_string());
    }
    let audited =
        parse_and_verify_axiom_audit(&audit_out.stdout, &audit_out.stderr, &whitelist.allowed_axioms)?;
    let targets: Vec<String> = audited.into_iter().map(|e| e.theorem).collect();

    let mut export_cmd = Command::new(&lake_bin);
    export_cmd
        .args(["env", "leanexport", "CoreQME", "--"])
        .args(&targets)
        .current_dir(&proofs_dir)
        .env("PATH", &path_env);
    let export_out = run_command_with_timeout(&mut export_cmd, SUBPROCESS_TIMEOUT, false)?;
    if export_out.timed_out {
        return Err("`lake env leanexport CoreQME` timed out".to_string());
    }
    let _ = validate_leanexport_output(
        export_out.exit_code,
        &export_out.stderr,
        &export_out.stdout,
        true,
    )?;

    let challenge = convert_solution_ndjson_to_challenge(&export_out.stdout, &targets)?;
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `{}`: {e}", parent.display()))?;
    }
    fs::write(out_path, challenge.as_bytes())
        .map_err(|e| format!("failed to write `{}`: {e}", out_path.display()))?;
    Ok(targets.len())
}

fn invoke_doppio_once(
    doppio_bin: &Path,
    ndjson_path: &Path,
    work_gib: Option<u32>,
) -> Result<CommandOutcome, String> {
    let mut cmd = Command::new(doppio_bin);
    cmd.arg(ndjson_path);
    if let Some(gib) = work_gib {
        cmd.args(["--work-gib", &gib.to_string()]);
    }
    run_command_with_timeout(&mut cmd, SUBPROCESS_TIMEOUT, true)
}

/// Runs Gate 2 end-to-end and returns process exit code (`0` ONLY on full verified PASS).
pub fn run_gate2(repo_root: &Path) -> u8 {
    match run_gate2_inner(repo_root) {
        Ok(()) => 0,
        Err(err) => {
            eprintln!("========================================================================");
            eprintln!("GATE 2: FAIL — {err}");
            eprintln!("========================================================================");
            1
        }
    }
}

fn run_gate2_inner(repo_root: &Path) -> Result<(), String> {
    println!("========================================================================");
    println!("  Core-QME Gate 2: Mechanized Lean 4 & Binary-Verified Doppio");
    println!("========================================================================");

    // Step 1: Load frozen policies & cross-check allowed axioms
    let whitelist = load_axiom_whitelist(repo_root)?;
    let targets = load_gate2_targets(repo_root)?;

    let wl_axioms: BTreeSet<&str> = whitelist.allowed_axioms.iter().map(String::as_str).collect();
    let tg_axioms: BTreeSet<&str> = targets.allowed_axioms.iter().map(String::as_str).collect();
    if wl_axioms != tg_axioms {
        return Err(format!(
            "allowed_axioms mismatch between specs/axiom_whitelist.toml ({:?}) and benchmark_targets.toml ({:?})",
            whitelist.allowed_axioms, targets.allowed_axioms
        ));
    }
    println!(
        "[Step 1/8] Policy Loaded      : Lean `{}` | allowed_axioms={:?} | max_sorry={}",
        whitelist.lean_toolchain, whitelist.allowed_axioms, targets.max_sorry_count
    );

    // Step 2: Verify frozen specs/SHA256SUMS integrity
    let verified_frozen_files = verify_frozen_specs_sha256(repo_root)?;
    println!(
        "[Step 2/8] Frozen Integrity   : PASS ({} file(s) verified against specs/SHA256SUMS)",
        verified_frozen_files.len()
    );

    // Step 3: Verify TracerPid == 0 on Linux (Guardrail 4)
    if targets.require_tracer_pid_zero && env::consts::OS == "linux" {
        match read_tracer_pid() {
            Some(0) => {
                println!(
                    "[Step 3/8] Process Isolation  : PASS (/proc/self/status TracerPid: 0)"
                );
            }
            Some(pid) => {
                return Err(format!(
                    "Guardrail 4 REJECT: /proc/self/status TracerPid is {pid} (must be 0; ptrace forbidden)"
                ));
            }
            None => {
                return Err(
                    "Guardrail 4 REJECT: unable to read TracerPid from /proc/self/status on Linux"
                        .to_string(),
                );
            }
        }
    } else {
        println!(
            "[Step 3/8] Process Isolation  : non-Linux host ({}/{}); TracerPid N/A",
            env::consts::OS,
            env::consts::ARCH
        );
    }

    // Step 4: Verify pinned `doppio` binary SHA-256 up-front on x86-64 Linux (Guardrail 4)
    let path_env = build_augmented_path();
    let backend = select_checker_backend(env::consts::OS, env::consts::ARCH);
    let pinned_doppio_bin = if backend == CheckerBackend::Doppio {
        let doppio_bin = locate_doppio_binary(repo_root, &whitelist, &path_env)?;
        if targets.require_doppio_sha256_pin {
            let verified_sha = verify_binary_sha256(&doppio_bin, &whitelist.doppio_sha256)?;
            println!(
                "[Step 4/8] Doppio SHA-256     : PASS (`{}` sha256={verified_sha})",
                doppio_bin.display()
            );
        } else {
            println!(
                "[Step 4/8] Doppio Binary      : located `{}`",
                doppio_bin.display()
            );
        }
        Some(doppio_bin)
    } else {
        println!(
            "[Step 4/8] Platform Routing   : non-x86-64 Linux host ({}/{}) -> will route to con-ron/con-leche",
            env::consts::OS,
            env::consts::ARCH
        );
        None
    };

    // Step 5: Verify proofs/ layout, lean-toolchain pin, and banned-token scan
    let proofs_dir = repo_root.join("proofs");
    if !proofs_dir.is_dir() {
        return Err(format!(
            "`proofs/` directory missing at `{}`",
            proofs_dir.display()
        ));
    }
    let toolchain_path = proofs_dir.join("lean-toolchain");
    let actual_toolchain = fs::read_to_string(&toolchain_path)
        .map_err(|e| format!("failed to read `{}`: {e}", toolchain_path.display()))?
        .trim()
        .to_string();
    if actual_toolchain != whitelist.lean_toolchain {
        return Err(format!(
            "proofs/lean-toolchain mismatch: expected `{}`, found `{actual_toolchain}`",
            whitelist.lean_toolchain
        ));
    }

    let mut lean_files = Vec::new();
    collect_lean_files(&proofs_dir, &mut lean_files)?;
    lean_files.sort();
    if lean_files.is_empty() {
        return Err("no `.lean` files found under `proofs/`".to_string());
    }

    let mut banned_hits = Vec::new();
    for file in &lean_files {
        let src = fs::read_to_string(file)
            .map_err(|e| format!("failed to read `{}`: {e}", file.display()))?;
        let rel = file.strip_prefix(repo_root).unwrap_or(file).display();
        for hit in scan_lean_source(&src) {
            banned_hits.push(format!("{rel}: {hit}"));
        }
    }
    if !banned_hits.is_empty() {
        return Err(format!(
            "banned Lean token(s) detected ({} violation(s)):\n  {}",
            banned_hits.len(),
            banned_hits.join("\n  ")
        ));
    }
    println!(
        "[Step 5/8] Banned Token Scan  : PASS ({} `.lean` file(s) scanned, 0 banned tokens, toolchain `{actual_toolchain}`)",
        lean_files.len()
    );

    // Step 6: Resolve Lean toolchain & run `lake build` inside `proofs/`
    let lake_bin = find_in_path("lake", &path_env).ok_or_else(|| {
        "Lean `lake` executable not found in `~/.elan/bin` or `PATH`".to_string()
    })?;
    println!(
        "[Step 6/8] Lake Build         : running `{} build` in `{}`...",
        lake_bin.display(),
        proofs_dir.display()
    );
    let mut build_cmd = Command::new(&lake_bin);
    build_cmd
        .arg("build")
        .current_dir(&proofs_dir)
        .env("PATH", &path_env);
    let build_out = run_command_with_timeout(&mut build_cmd, SUBPROCESS_TIMEOUT, true)?;
    if build_out.timed_out || !build_out.succeeded() {
        return Err(format!(
            "`lake build` failed in `proofs/` (timed_out={}, exit={:?})",
            build_out.timed_out, build_out.exit_code
        ));
    }
    println!(
        "[Step 6/8] Lake Build         : PASS ({:.2}s)",
        build_out.elapsed.as_secs_f64()
    );

    // Step 7: Run Axiom Audit (`lake env lean AxiomAudit.lean`)
    let audit_file = proofs_dir.join("AxiomAudit.lean");
    if !audit_file.is_file() {
        return Err(format!(
            "missing required axiom audit file `{}`",
            audit_file.display()
        ));
    }
    println!("[Step 7/8] Axiom Closure Audit: running `lake env lean AxiomAudit.lean`...");
    let mut audit_cmd = Command::new(&lake_bin);
    audit_cmd
        .args(["env", "lean", "AxiomAudit.lean"])
        .current_dir(&proofs_dir)
        .env("PATH", &path_env);
    let audit_out = run_command_with_timeout(&mut audit_cmd, SUBPROCESS_TIMEOUT, true)?;
    if audit_out.timed_out || !audit_out.succeeded() {
        return Err(format!(
            "`lake env lean AxiomAudit.lean` failed (timed_out={}, exit={:?})",
            audit_out.timed_out, audit_out.exit_code
        ));
    }
    let audited_entries =
        parse_and_verify_axiom_audit(&audit_out.stdout, &audit_out.stderr, &whitelist.allowed_axioms)?;
    println!(
        "[Step 7/8] Axiom Closure Audit: PASS ({} theorem(s) verified within {:?})",
        audited_entries.len(),
        whitelist.allowed_axioms
    );

    // Step 8: Export via `lake env leanexport CoreQME -- <audited theorems>` (Guardrail 1),
    // Stage B Comparator, & Independent Kernel Checking (Guardrails 2–3)
    let export_targets: Vec<&str> = audited_entries
        .iter()
        .map(|entry| entry.theorem.as_str())
        .collect();
    println!(
        "[Step 8/8] Export & Kernel    : running `lake env leanexport CoreQME -- <{} audited theorem(s)>`...",
        export_targets.len()
    );
    let mut export_cmd = Command::new(&lake_bin);
    export_cmd
        .args(["env", "leanexport", "CoreQME", "--"])
        .args(&export_targets)
        .current_dir(&proofs_dir)
        .env("PATH", &path_env);
    // Do not dump multi-MB NDJSON to terminal stdout; forward stderr explicitly if non-empty.
    let export_out = run_command_with_timeout(&mut export_cmd, SUBPROCESS_TIMEOUT, false)?;
    if !export_out.stderr.is_empty() {
        eprint!("{}", export_out.stderr);
    }
    if export_out.timed_out {
        return Err("`lake env leanexport CoreQME` timed out".to_string());
    }
    let ndjson_lines = validate_leanexport_output(
        export_out.exit_code,
        &export_out.stderr,
        &export_out.stdout,
        targets.reject_non_empty_leanexport_stderr,
    )?;

    let ndjson_path = proofs_dir.join(".lake/build/CoreQME.ndjson");
    if let Some(parent) = ndjson_path.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create `{}`: {e}", parent.display()))?;
    }
    fs::write(&ndjson_path, export_out.stdout.as_bytes())
        .map_err(|e| format!("failed to write `{}`: {e}", ndjson_path.display()))?;
    println!(
        "  -> Exported `{}` ({} bytes, {} NDJSON line(s), 0 bytes stderr)",
        ndjson_path.display(),
        export_out.stdout.len(),
        ndjson_lines
    );

    // Comparator check when Stage B `benchmarks/frozen/challenge.ndjson` exists
    let challenge_rel = "benchmarks/frozen/challenge.ndjson";
    let challenge_path = repo_root.join(challenge_rel);
    if challenge_path.is_file() {
        if targets.require_comparator_match && !verified_frozen_files.contains(challenge_rel) {
            return Err(format!(
                "Guardrail 1 REJECT: `{challenge_rel}` exists but is NOT pinned in `specs/SHA256SUMS`"
            ));
        }
        let cmp_tool =
            run_comparator_check(&lake_bin, &proofs_dir, &path_env, &challenge_path, &ndjson_path)?;
        println!(
            "  -> Comparator `{cmp_tool} --compare` matched frozen `{challenge_rel}`"
        );
    } else {
        println!(
            "  -> Comparator: Stage B `{challenge_rel}` not yet frozen (will enforce once frozen in specs/SHA256SUMS)"
        );
    }

    match backend {
        CheckerBackend::Doppio => {
            let doppio_bin = pinned_doppio_bin
                .as_ref()
                .ok_or_else(|| "internal error: missing pinned doppio binary".to_string())?;
            println!("  -> Running pinned `doppio {}`...", ndjson_path.display());
            let out = invoke_doppio_once(doppio_bin, &ndjson_path, None)?;
            if out.timed_out {
                return Err("`doppio` timed out".to_string());
            }
            match classify_doppio_exit(out.exit_code) {
                DoppioExitAction::Accept => {
                    println!(
                        "[Step 8/8] Export & Kernel    : PASS (`doppio` accepted in {:.2}s)",
                        out.elapsed.as_secs_f64()
                    );
                }
                DoppioExitAction::HardReject(reason) => {
                    return Err(reason);
                }
                DoppioExitAction::FallbackToConRon(reason) => {
                    println!("  -> {reason}");
                    let fb = run_lake_fallback_checker(
                        &lake_bin,
                        &proofs_dir,
                        &path_env,
                        &ndjson_path,
                    )?;
                    println!(
                        "[Step 8/8] Export & Kernel    : PASS (fallback `{fb}` accepted after doppio exit 2)"
                    );
                }
                DoppioExitAction::RetryWorkGibThenFallback(reason) => {
                    println!("  -> {reason}");
                    match retry_doppio_with_work_gib(doppio_bin, &ndjson_path)? {
                        WorkGibRetryOutcome::Accepted => {}
                        WorkGibRetryOutcome::NeedsFallback => {
                            let fb = run_lake_fallback_checker(
                                &lake_bin,
                                &proofs_dir,
                                &path_env,
                                &ndjson_path,
                            )?;
                            println!(
                                "[Step 8/8] Export & Kernel    : PASS (fallback `{fb}` accepted after doppio exit 3)"
                            );
                        }
                    }
                }
            }
        }
        CheckerBackend::ConRonOrConLeche => {
            let fb = run_lake_fallback_checker(&lake_bin, &proofs_dir, &path_env, &ndjson_path)?;
            println!(
                "[Step 8/8] Export & Kernel    : PASS (platform-routed `{fb}` accepted)"
            );
        }
    }

    println!("========================================================================");
    println!(
        "GATE 2: PASS — {} Lean file(s), {} audited theorem(s), 0 banned tokens, independent kernel verified",
        lean_files.len(),
        audited_entries.len()
    );
    println!("========================================================================");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_scanner_ignores_comments_and_strings_and_catches_all_banned_tokens() {
        let clean = r#"
-- sorry axiom unsafe native_decide
/- nested /- sorry -/ block comment with Admitted and @[extern "foo"] -/
def ch : Char := '"'
def msg : String := "sorry axiom native_decide @[implemented_by x]"
theorem ok : True := trivial
"#;
        assert!(scan_lean_source(clean).is_empty());

        for bad in [
            "theorem t : False := by sorry",
            "def x := sorryAx",
            "theorem t : False := by Admitted",
            "theorem t : False := by admit",
            "theorem t : False := by assume h",
            "theorem t : True := by native_decide",
            "def x := Lean.ofReduceBool",
            "def x := Lean.trustCompiler",
            "@[implemented_by foo] def bar := 1",
            "@[extern \"c_foo\"] opaque bar : Nat",
            "unsafe def bad : Nat := 0",
            "axiom evil : False",
            "def unterminated := \"oops",
        ] {
            let hits = scan_lean_source(bad);
            assert!(
                !hits.is_empty(),
                "expected banned token violation for `{bad}`, got none"
            );
        }
    }

    #[test]
    fn axiom_audit_parser_accepts_whitelisted_and_rejects_disallowed_or_empty() {
        let allowed = vec![
            "propext".to_string(),
            "Quot.sound".to_string(),
            "Classical.choice".to_string(),
        ];

        let good_stdout = "\
'CoreQME.qtt_zero_non_promotable' does not depend on any axioms
'CoreQME.preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
";
        let parsed =
            parse_and_verify_axiom_audit(good_stdout, "", &allowed).expect("clean audit");
        assert_eq!(parsed.len(), 2);
        assert!(parsed[0].axioms.is_empty());
        assert_eq!(parsed[1].axioms.len(), 3);

        let sorry_stdout = "'CoreQME.bad' depends on axioms: [propext, sorryAx]\n";
        assert!(parse_and_verify_axiom_audit(sorry_stdout, "", &allowed).is_err());

        let reduce_bool_stdout =
            "'CoreQME.bad' depends on axioms: [propext, Lean.ofReduceBool]\n";
        assert!(parse_and_verify_axiom_audit(reduce_bool_stdout, "", &allowed).is_err());

        let custom_stdout = "'CoreQME.bad' depends on axioms: [MyCustomAxiom]\n";
        assert!(parse_and_verify_axiom_audit(custom_stdout, "", &allowed).is_err());

        // Empty output is rejected (no vacuous pass)
        assert!(parse_and_verify_axiom_audit("", "", &allowed).is_err());
        // Non-empty stderr is rejected
        assert!(parse_and_verify_axiom_audit(good_stdout, "warning: oops", &allowed).is_err());
    }

    #[test]
    fn guardrail1_rejects_non_empty_leanexport_stderr_and_empty_ndjson() {
        assert!(validate_leanexport_output(Some(0), "", "{\"meta\":{}}\n", true).is_ok());
        assert!(validate_leanexport_output(Some(0), "warning: bad\n", "{\"meta\":{}}\n", true).is_err());
        assert!(validate_leanexport_output(Some(0), "", "   \n", true).is_err());
        assert!(validate_leanexport_output(Some(1), "", "{\"meta\":{}}\n", true).is_err());
    }

    #[test]
    fn guardrail2_classifies_doppio_exit_codes_correctly() {
        assert_eq!(classify_doppio_exit(Some(0)), DoppioExitAction::Accept);
        assert!(matches!(
            classify_doppio_exit(Some(1)),
            DoppioExitAction::HardReject(_)
        ));
        assert!(matches!(
            classify_doppio_exit(Some(2)),
            DoppioExitAction::FallbackToConRon(_)
        ));
        assert!(matches!(
            classify_doppio_exit(Some(3)),
            DoppioExitAction::RetryWorkGibThenFallback(_)
        ));
        assert!(matches!(
            classify_doppio_exit(None),
            DoppioExitAction::HardReject(_)
        ));
    }

    #[test]
    fn guardrail3_routes_platform_correctly() {
        assert_eq!(
            select_checker_backend("linux", "x86_64"),
            CheckerBackend::Doppio
        );
        assert_eq!(
            select_checker_backend("macos", "aarch64"),
            CheckerBackend::ConRonOrConLeche
        );
        assert_eq!(
            select_checker_backend("linux", "aarch64"),
            CheckerBackend::ConRonOrConLeche
        );
    }

    #[test]
    fn guardrail4_verifies_binary_sha256_mismatch_and_match() {
        let tmp = env::temp_dir().join(format!("qme_gate2_sha_test_{}.bin", std::process::id()));
        fs::write(&tmp, b"hello doppio").expect("write temp file");
        let actual = compute_file_sha256_hex(&tmp).expect("hash");
        assert!(verify_binary_sha256(&tmp, &actual).is_ok());
        assert!(
            verify_binary_sha256(
                &tmp,
                "0000000000000000000000000000000000000000000000000000000000000000"
            )
            .is_err()
        );
        let _ = fs::remove_file(&tmp);
    }
}
