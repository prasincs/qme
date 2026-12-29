//! Governance, Antigravity schema, ADR decision-log, and frozen `specs/` SHA-256 validator.

use serde_json::Value as JsonValue;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use toml::Value as TomlValue;

/// Outcome of a single governance check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GovernanceCheck {
    pub name: String,
    pub passed: bool,
    pub detail: String,
}

/// Aggregated governance validation report.
#[derive(Debug, Clone)]
pub struct GovernanceReport {
    pub checks: Vec<GovernanceCheck>,
}

impl GovernanceReport {
    pub fn all_passed(&self) -> bool {
        self.checks.iter().all(|c| c.passed)
    }

    pub fn print_summary(&self) {
        println!("=== Core-QME Governance & Spec Freeze Validation ===");
        for check in &self.checks {
            let status = if check.passed { "PASS" } else { "FAIL" };
            println!("[{status}] {}: {}", check.name, check.detail);
        }
        let passed = self.checks.iter().filter(|c| c.passed).count();
        println!(
            "Summary: {passed}/{} governance checks passed.",
            self.checks.len()
        );
    }
}

/// Runs all 8 governance checks against `repo_root`.
pub fn run_governance_checks(repo_root: &Path) -> GovernanceReport {
    let checks = vec![
        check_agents_md(repo_root),
        check_decisions_md(repo_root),
        check_rules_dir(repo_root),
        check_skills_dir(repo_root),
        check_agents_dir(repo_root),
        check_json_configs(repo_root),
        check_toml_configs(repo_root),
        check_specs_and_freeze_integrity(repo_root),
    ];
    GovernanceReport { checks }
}

fn check_agents_md(root: &Path) -> GovernanceCheck {
    let name = "AGENTS.md token budget & pointers".to_string();
    let path = root.join("AGENTS.md");
    let Ok(content) = fs::read_to_string(&path) else {
        return GovernanceCheck {
            name,
            passed: false,
            detail: "AGENTS.md missing or unreadable".to_string(),
        };
    };

    let bytes = content.len();
    let words = content.split_whitespace().count();
    let est_tokens = (words * 4 / 3).max(bytes / 4);

    let mut errors = Vec::new();
    if bytes >= 24_000 {
        errors.push(format!("byte size {bytes} >= 24,000 byte cap"));
    }
    if est_tokens >= 1_500 {
        errors.push(format!("estimated tokens {est_tokens} >= 1,500 cap"));
    }
    if content.contains("@[") {
        errors.push("contains forbidden `@[label](path)` inline splice".to_string());
    }
    if !content.contains("@docs/research_baseline.md") {
        errors.push("missing `@docs/research_baseline.md` pointer".to_string());
    }
    if !content.contains("@docs/decisions.md") {
        errors.push("missing `@docs/decisions.md` pointer".to_string());
    }

    if errors.is_empty() {
        GovernanceCheck {
            name,
            passed: true,
            detail: format!(
                "{bytes} bytes, {words} words (~{est_tokens} tokens < 1500), zero `@[` splices, references baseline + decisions log"
            ),
        }
    } else {
        GovernanceCheck {
            name,
            passed: false,
            detail: errors.join("; "),
        }
    }
}

fn check_decisions_md(root: &Path) -> GovernanceCheck {
    let name = "docs/decisions.md ADR completeness".to_string();
    let path = root.join("docs/decisions.md");
    let Ok(content) = fs::read_to_string(&path) else {
        return GovernanceCheck {
            name,
            passed: false,
            detail: "docs/decisions.md missing or unreadable".to_string(),
        };
    };

    let sections: Vec<&str> = content.split("\n## ADR-").collect();
    if sections.len() <= 1 {
        return GovernanceCheck {
            name,
            passed: false,
            detail: "no `## ADR-` entries found in docs/decisions.md".to_string(),
        };
    }

    let required_fields = [
        "Decision ID & Status",
        "Context & Tradeoff",
        "Assumptions / Backtrack Triggers",
        "Backtrack / Migration Path",
    ];
    let mut errors = Vec::new();
    let adr_count = sections.len() - 1;

    for section in sections.iter().skip(1) {
        let header = section.lines().next().unwrap_or("unknown").trim();
        for field in required_fields {
            if !section.contains(field) {
                errors.push(format!("ADR-{header} missing `{field}`"));
            }
        }
    }

    if errors.is_empty() {
        GovernanceCheck {
            name,
            passed: true,
            detail: format!("{adr_count} ADR entries verified with all 4 required fields"),
        }
    } else {
        GovernanceCheck {
            name,
            passed: false,
            detail: errors.join("; "),
        }
    }
}

fn check_rules_dir(root: &Path) -> GovernanceCheck {
    let name = ".agents/rules/*.md flat layout & snake_case triggers".to_string();
    let dir = root.join(".agents/rules");
    let Ok(entries) = fs::read_dir(&dir) else {
        return GovernanceCheck {
            name,
            passed: false,
            detail: ".agents/rules directory missing".to_string(),
        };
    };

    let valid_triggers = ["always_on", "glob", "model_decision", "manual"];
    let mut count = 0usize;
    let mut errors = Vec::new();

    for entry in entries.filter_map(Result::ok) {
        let path = entry.path();
        if path.is_dir() {
            errors.push(format!(
                "nested subdirectory `{}` forbidden in flat .agents/rules/",
                path.display()
            ));
            continue;
        }
        if path.extension().and_then(|e| e.to_str()) != Some("md") {
            continue;
        }
        count += 1;
        let fname = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("unknown");
        let Ok(content) = fs::read_to_string(&path) else {
            errors.push(format!("unreadable rule `{fname}`"));
            continue;
        };
        let Some(fm) = parse_yaml_frontmatter(&content) else {
            errors.push(format!("`{fname}` missing YAML frontmatter"));
            continue;
        };
        match fm.get("trigger").map(String::as_str) {
            Some(t) if valid_triggers.contains(&t) => {
                if t == "glob" && !fm.contains_key("globs") && !fm.contains_key("glob") {
                    errors.push(format!("`{fname}` uses `trigger: glob` without `globs:`"));
                }
                if t == "model_decision" && fm.get("description").is_none_or(|d| d.trim().is_empty())
                {
                    errors.push(format!(
                        "`{fname}` uses `trigger: model_decision` without `description:`"
                    ));
                }
            }
            Some(bad) => {
                errors.push(format!(
                    "`{fname}` has invalid trigger `{bad}` (expected snake_case: always_on|glob|model_decision|manual)"
                ));
            }
            None => {
                errors.push(format!("`{fname}` missing `trigger:` field"));
            }
        }
    }

    if count == 0 {
        errors.push("no rule markdown files found in .agents/rules/".to_string());
    }

    if errors.is_empty() {
        GovernanceCheck {
            name,
            passed: true,
            detail: format!("{count} flat 1-level rules validated with valid snake_case triggers"),
        }
    } else {
        GovernanceCheck {
            name,
            passed: false,
            detail: errors.join("; "),
        }
    }
}

fn check_skills_dir(root: &Path) -> GovernanceCheck {
    let name = ".agents/skills/*/SKILL.md Pure-Rust compliance".to_string();
    let expected = [
        "gate1-fuzz",
        "gate2-prove",
        "zoom-collapse",
        "viz-render",
        "bvr-bench",
    ];
    let mut errors = Vec::new();
    let mut checked = 0usize;

    for skill in expected {
        let path = root.join(".agents/skills").join(skill).join("SKILL.md");
        let Ok(content) = fs::read_to_string(&path) else {
            errors.push(format!("missing `.agents/skills/{skill}/SKILL.md`"));
            continue;
        };
        checked += 1;
        let Some(fm) = parse_yaml_frontmatter(&content) else {
            errors.push(format!("`{skill}/SKILL.md` missing YAML frontmatter"));
            continue;
        };
        if fm.get("name").map(String::as_str) != Some(skill) {
            errors.push(format!(
                "`{skill}/SKILL.md` frontmatter `name` ({:?}) does not match directory `{skill}`",
                fm.get("name")
            ));
        }
        if fm.get("description").is_none_or(|d| d.trim().is_empty()) {
            errors.push(format!("`{skill}/SKILL.md` missing `description`"));
        }

        // Verify zero Python/Node/bash script references (ignoring markdown ```bash fence tags)
        for (idx, line) in content.lines().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("```") {
                continue;
            }
            for forbidden in [".py", ".sh", "python ", "python3 ", "node ", "npm ", "npx "] {
                if trimmed.contains(forbidden) {
                    errors.push(format!(
                        "`{skill}/SKILL.md` line {} references forbidden script token `{forbidden}`",
                        idx + 1
                    ));
                }
            }
        }
    }

    if errors.is_empty() {
        GovernanceCheck {
            name,
            passed: true,
            detail: format!("{checked}/5 skills validated with matching frontmatter and zero Python/Node/bash scripts"),
        }
    } else {
        GovernanceCheck {
            name,
            passed: false,
            detail: errors.join("; "),
        }
    }
}

fn check_agents_dir(root: &Path) -> GovernanceCheck {
    let name = ".agents/agents/*/agent.md frontmatter".to_string();
    let expected = [
        "metatheory-prover",
        "fuzz-refuter",
        "spec-auditor",
        "compiler-opt",
        "viz-designer",
    ];
    let mut errors = Vec::new();
    let mut checked = 0usize;

    for agent in expected {
        let path = root.join(".agents/agents").join(agent).join("agent.md");
        let Ok(content) = fs::read_to_string(&path) else {
            errors.push(format!("missing `.agents/agents/{agent}/agent.md`"));
            continue;
        };
        checked += 1;
        let Some(fm) = parse_yaml_frontmatter(&content) else {
            errors.push(format!("`{agent}/agent.md` missing YAML frontmatter"));
            continue;
        };
        if fm.get("name").map(String::as_str) != Some(agent) {
            errors.push(format!(
                "`{agent}/agent.md` frontmatter `name` ({:?}) does not match `{agent}`",
                fm.get("name")
            ));
        }
        if fm.get("description").is_none_or(|d| d.trim().is_empty()) {
            errors.push(format!("`{agent}/agent.md` missing `description`"));
        }
    }

    if errors.is_empty() {
        GovernanceCheck {
            name,
            passed: true,
            detail: format!("{checked}/5 custom subagent definitions validated"),
        }
    } else {
        GovernanceCheck {
            name,
            passed: false,
            detail: errors.join("; "),
        }
    }
}

fn check_json_configs(root: &Path) -> GovernanceCheck {
    let name = ".agents/hooks.json & .agents/mcp_config.json schema".to_string();
    let mut errors = Vec::new();

    match fs::read_to_string(root.join(".agents/hooks.json")) {
        Ok(raw) => match serde_json::from_str::<JsonValue>(&raw) {
            Ok(val) => {
                let mut found_pre = false;
                let mut found_post = false;
                let mut found_stop = false;
                if let Some(obj) = val.as_object() {
                    for entry in obj.values() {
                        if entry.get("PreToolUse").is_some() {
                            found_pre = true;
                        }
                        if entry.get("PostToolUse").is_some() {
                            found_post = true;
                        }
                        if entry.get("Stop").is_some() {
                            found_stop = true;
                        }
                    }
                }
                if !(found_pre && found_post && found_stop) {
                    errors.push(format!(
                        ".agents/hooks.json missing event hook(s) (PreToolUse={found_pre}, PostToolUse={found_post}, Stop={found_stop})"
                    ));
                }
            }
            Err(e) => errors.push(format!(".agents/hooks.json invalid JSON: {e}")),
        },
        Err(e) => errors.push(format!(".agents/hooks.json unreadable: {e}")),
    }

    match fs::read_to_string(root.join(".agents/mcp_config.json")) {
        Ok(raw) => match serde_json::from_str::<JsonValue>(&raw) {
            Ok(val) => {
                if !val.get("mcpServers").is_some_and(JsonValue::is_object) {
                    errors.push(".agents/mcp_config.json missing `mcpServers` object".to_string());
                }
            }
            Err(e) => errors.push(format!(".agents/mcp_config.json invalid JSON: {e}")),
        },
        Err(e) => errors.push(format!(".agents/mcp_config.json unreadable: {e}")),
    }

    if errors.is_empty() {
        GovernanceCheck {
            name,
            passed: true,
            detail: "hooks.json (PreToolUse/PostToolUse/Stop) and mcp_config.json (mcpServers) parsed cleanly".to_string(),
        }
    } else {
        GovernanceCheck {
            name,
            passed: false,
            detail: errors.join("; "),
        }
    }
}

fn check_toml_configs(root: &Path) -> GovernanceCheck {
    let name = "specs/axiom_whitelist.toml & benchmark_targets.toml".to_string();
    let mut errors = Vec::new();

    match fs::read_to_string(root.join("specs/axiom_whitelist.toml")) {
        Ok(raw) => match toml::from_str::<TomlValue>(&raw) {
            Ok(val) => {
                let sha = val
                    .get("doppio")
                    .and_then(|d| d.get("sha256"))
                    .and_then(TomlValue::as_str)
                    .unwrap_or("");
                if sha.len() != 64 || !sha.chars().all(|c| c.is_ascii_hexdigit()) {
                    errors.push("specs/axiom_whitelist.toml `[doppio].sha256` is not a 64-hex SHA-256".to_string());
                }
                if val.get("lean").and_then(|l| l.get("allowed_axioms")).is_none() {
                    errors.push("specs/axiom_whitelist.toml missing `[lean].allowed_axioms`".to_string());
                }
                if val.get("hooks").and_then(|h| h.get("frozen_paths")).is_none() {
                    errors.push("specs/axiom_whitelist.toml missing `[hooks].frozen_paths`".to_string());
                }
            }
            Err(e) => errors.push(format!("specs/axiom_whitelist.toml invalid TOML: {e}")),
        },
        Err(e) => errors.push(format!("specs/axiom_whitelist.toml unreadable: {e}")),
    }

    match fs::read_to_string(root.join("benchmarks/frozen/benchmark_targets.toml")) {
        Ok(raw) => match toml::from_str::<TomlValue>(&raw) {
            Ok(val) => {
                for section in [
                    "meta",
                    "gate1_fuzz",
                    "gate2_metatheory",
                    "gate3_incremental_compiler",
                    "gate3_systems_runtime",
                    "gate3_semantic_zoom",
                ] {
                    if val.get(section).is_none() {
                        errors.push(format!(
                            "benchmark_targets.toml missing `[{section}]` table"
                        ));
                    }
                }
            }
            Err(e) => errors.push(format!("benchmark_targets.toml invalid TOML: {e}")),
        },
        Err(e) => errors.push(format!("benchmark_targets.toml unreadable: {e}")),
    }

    if errors.is_empty() {
        GovernanceCheck {
            name,
            passed: true,
            detail: "both TOML policy & benchmark target files parsed with pinned 64-hex Doppio SHA-256".to_string(),
        }
    } else {
        GovernanceCheck {
            name,
            passed: false,
            detail: errors.join("; "),
        }
    }
}

pub fn compute_file_sha256_hex(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    hasher.update(&bytes);
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{b:02x}");
    }
    Ok(hex)
}

const REQUIRED_STAGE_A_FILES: [&str; 5] = [
    "benchmarks/frozen/benchmark_targets.toml",
    "specs/async_channel_l3.md",
    "specs/axiom_whitelist.toml",
    "specs/core_qme_calculus.md",
    "specs/semantic_zoom_contract.md",
];

/// Strictly verifies that `specs/SHA256SUMS` exists, covers all 5 required Stage A frozen files,
/// and every listed file matches its pure-Rust SHA-256 digest. Returns the verified file list.
pub fn verify_frozen_specs_sha256(root: &Path) -> Result<BTreeSet<String>, String> {
    let mut errors = Vec::new();
    for rel in REQUIRED_STAGE_A_FILES {
        if !root.join(rel).is_file() {
            errors.push(format!("missing required spec/benchmark file `{rel}`"));
        }
    }

    let manifest_path = root.join("specs/SHA256SUMS");
    let manifest_raw = fs::read_to_string(&manifest_path).map_err(|e| {
        format!(
            "specs/SHA256SUMS missing or unreadable at `{}`: {e}",
            manifest_path.display()
        )
    })?;

    let mut seen_paths = BTreeSet::new();

    for (idx, line) in manifest_raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let Some((expected_hex, rel_raw)) = trimmed.split_once("  ") else {
            errors.push(format!(
                "specs/SHA256SUMS line {} malformed (expected `<64-hex>  <path>`)",
                idx + 1
            ));
            continue;
        };
        let expected_hex = expected_hex.trim().to_ascii_lowercase();
        let rel_path = rel_raw.trim();
        if expected_hex.len() != 64 || !expected_hex.chars().all(|c| c.is_ascii_hexdigit()) {
            errors.push(format!(
                "specs/SHA256SUMS line {} has invalid 64-hex digest for `{rel_path}`",
                idx + 1
            ));
            continue;
        }
        if !seen_paths.insert(rel_path.to_string()) {
            errors.push(format!(
                "specs/SHA256SUMS contains duplicate entry for `{rel_path}`"
            ));
            continue;
        }

        let target = root.join(rel_path);
        match compute_file_sha256_hex(&target) {
            Ok(actual_hex) if actual_hex == expected_hex => {}
            Ok(actual_hex) => {
                errors.push(format!(
                    "SHA-256 mismatch for frozen file `{rel_path}`: expected {expected_hex}, got {actual_hex}"
                ));
            }
            Err(err) => {
                errors.push(format!("frozen file `{rel_path}` verification failed: {err}"));
            }
        }
    }

    for req in REQUIRED_STAGE_A_FILES {
        if !seen_paths.contains(req) {
            errors.push(format!(
                "specs/SHA256SUMS missing required Stage A file `{req}`"
            ));
        }
    }

    if errors.is_empty() {
        Ok(seen_paths)
    } else {
        Err(errors.join("; "))
    }
}

fn check_specs_and_freeze_integrity(root: &Path) -> GovernanceCheck {
    let name = "Specs presence & Stage A freeze SHA-256 integrity".to_string();
    let manifest_path = root.join("specs/SHA256SUMS");
    if !manifest_path.exists() {
        let mut errors = Vec::new();
        for rel in REQUIRED_STAGE_A_FILES {
            if !root.join(rel).is_file() {
                errors.push(format!("missing required spec/benchmark file `{rel}`"));
            }
        }
        return if errors.is_empty() {
            GovernanceCheck {
                name,
                passed: true,
                detail: "all 5 Stage A spec/benchmark files present (unfrozen pre-freeze draft)"
                    .to_string(),
            }
        } else {
            GovernanceCheck {
                name,
                passed: false,
                detail: errors.join("; "),
            }
        };
    }

    match verify_frozen_specs_sha256(root) {
        Ok(seen_paths) => GovernanceCheck {
            name,
            passed: true,
            detail: format!(
                "Stage A frozen: {}/{} SHA-256 digests verified against specs/SHA256SUMS",
                seen_paths.len(),
                seen_paths.len()
            ),
        },
        Err(detail) => GovernanceCheck {
            name,
            passed: false,
            detail,
        },
    }
}

/// Minimal YAML frontmatter parser handling single-line scalars and folded/literal multiline blocks (`>-`, `>`, `|`, `|-`).
fn parse_yaml_frontmatter(content: &str) -> Option<BTreeMap<String, String>> {
    let mut lines = content.lines();
    if lines.next()?.trim() != "---" {
        return None;
    }

    let mut map = BTreeMap::new();
    let mut current_key: Option<String> = None;
    let mut current_multiline = false;
    let mut current_val = String::new();
    let mut closed = false;

    for line in lines {
        if line.trim() == "---" {
            closed = true;
            break;
        }
        if current_multiline && (line.starts_with(' ') || line.starts_with('\t') || line.trim().is_empty())
        {
            if !current_val.is_empty() {
                current_val.push(' ');
            }
            current_val.push_str(line.trim());
            continue;
        }
        if let Some(k) = current_key.take() {
            map.insert(k, current_val.trim().to_string());
            current_val.clear();
            current_multiline = false;
        }
        if let Some((raw_k, raw_v)) = line.split_once(':') {
            let key = raw_k.trim().to_string();
            let val = raw_v.trim();
            if matches!(val, ">-" | ">" | "|" | "|-") {
                current_key = Some(key);
                current_multiline = true;
                current_val.clear();
            } else {
                let unquoted = val.trim_matches('"').trim_matches('\'').to_string();
                map.insert(key, unquoted);
            }
        }
    }

    if let Some(k) = current_key.take() {
        map.insert(k, current_val.trim().to_string());
    }

    if closed { Some(map) } else { None }
}
