//! Compiled Fail-Closed Antigravity Lifecycle Hook Engine (`crates/qme-hooks`).
//!
//! Speaks strict camelCase protojson over stdin/stdout with guaranteed `exit 0` and
//! panic trapping (Antigravity Hooks Interface Contract, `ADR-006`).

#![forbid(unsafe_code)]

pub mod policy;
pub mod scanner;

use crate::policy::{HookPolicy, resolve_workspace_root};
use crate::scanner::{
    base_cwd_is_inside_workspace, check_shell_command, is_frozen_path, is_in_rust_tcb,
    is_protected_config_path, normalize_candidates_with_cwd, normalize_to_workspace_rel,
    scan_lean_content, scan_rust_content,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};

/// Strict camelCase JSON output for `PreToolUse` (no unknown keys!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PreToolUseOutput {
    pub decision: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

impl PreToolUseOutput {
    pub fn allow() -> Self {
        Self {
            decision: "allow".to_string(),
            reason: None,
        }
    }

    pub fn deny(reason: impl Into<String>) -> Self {
        Self {
            decision: "deny".to_string(),
            reason: Some(reason.into()),
        }
    }
}

/// Strict camelCase JSON output for `PostToolUse` (no unknown keys!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct PostToolUseOutput {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub overwrite_result: Option<String>,
}

impl PostToolUseOutput {
    pub fn ok() -> Self {
        Self {
            overwrite_result: None,
        }
    }

    pub fn overwrite(message: impl Into<String>) -> Self {
        Self {
            overwrite_result: Some(message.into()),
        }
    }
}

/// Strict camelCase JSON output for `Stop` (no unknown keys!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "camelCase")]
pub struct StopOutput {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub decision: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

impl StopOutput {
    pub fn allow_stop() -> Self {
        Self {
            decision: None,
            reason: None,
        }
    }

    pub fn continue_with(reason: impl Into<String>) -> Self {
        Self {
            decision: Some("continue".to_string()),
            reason: Some(reason.into()),
        }
    }
}

fn collect_all_path_candidates(
    raw_path: &str,
    base_cwd: &Path,
    workspace_root: &Path,
) -> Vec<String> {
    let mut all = normalize_candidates_with_cwd(raw_path, base_cwd, workspace_root);
    if base_cwd != workspace_root {
        for alt in normalize_candidates_with_cwd(raw_path, workspace_root, workspace_root) {
            if !all.contains(&alt) {
                all.push(alt);
            }
        }
    }
    all
}

/// Fail-closed check for whether a Rust target path resides strictly inside `rust_tcb_allowlist`
/// (both lexically AND after resolving symlinks).
fn is_target_strictly_in_rust_tcb(
    raw_path: &str,
    base_cwd: &Path,
    workspace_root: &Path,
    policy: &HookPolicy,
) -> bool {
    let cwd_cands = normalize_candidates_with_cwd(raw_path, base_cwd, workspace_root);
    let cwd_all_tcb = !cwd_cands.is_empty() && cwd_cands.iter().all(|p| is_in_rust_tcb(p, policy));
    if cwd_all_tcb {
        return true;
    }

    // If `raw_path` is workspace-relative while hook `cwd` is e.g. `.agents/` or a synthetic test dir,
    // allow ONLY when `base_cwd.join(raw_path)` does not resolve to an existing non-TCB file/parent
    // AND every workspace-root candidate (lexical + canonical) is strictly in `rust_tcb_allowlist`.
    if !Path::new(raw_path).is_absolute() && base_cwd != workspace_root {
        let cwd_joined = base_cwd.join(raw_path);
        let cwd_target_exists_inside_ws = base_cwd_is_inside_workspace(base_cwd, workspace_root)
            && (cwd_joined.exists() || cwd_joined.parent().is_some_and(Path::is_dir));
        if !cwd_target_exists_inside_ws {
            let ws_cands = normalize_candidates_with_cwd(raw_path, workspace_root, workspace_root);
            return !ws_cands.is_empty() && ws_cands.iter().all(|p| is_in_rust_tcb(p, policy));
        }
    }

    false
}

/// Evaluates `PreToolUse` stdin payload fail-closed.
pub fn handle_pre_tool_use(raw_stdin: &str) -> PreToolUseOutput {
    if raw_stdin.trim().is_empty() {
        return PreToolUseOutput::deny(
            "fail-closed: empty stdin payload received by qme-hooks pre-tool-use",
        );
    }

    let payload: Value = match serde_json::from_str(raw_stdin) {
        Ok(v) => v,
        Err(err) => {
            return PreToolUseOutput::deny(format!(
                "fail-closed: malformed JSON stdin in qme-hooks pre-tool-use: {err}"
            ));
        }
    };

    let Some(tool_call) = payload.get("toolCall").and_then(Value::as_object) else {
        return PreToolUseOutput::deny(
            "fail-closed: missing `toolCall` object in PreToolUse payload",
        );
    };

    let Some(tool_name) = tool_call.get("name").and_then(Value::as_str) else {
        return PreToolUseOutput::deny(
            "fail-closed: missing `toolCall.name` in PreToolUse payload",
        );
    };

    let Some(args) = tool_call.get("args").and_then(Value::as_object) else {
        return PreToolUseOutput::deny(
            "fail-closed: missing `toolCall.args` object in PreToolUse payload",
        );
    };

    let cwd = payload
        .get("cwd")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty());
    let arg_cwd = args
        .get("Cwd")
        .or_else(|| args.get("cwd"))
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty());
    let workspace_paths = extract_workspace_paths(&payload);
    let workspace_root = resolve_workspace_root(cwd.or(arg_cwd), &workspace_paths);
    let policy = HookPolicy::load_for_workspace(&workspace_root);
    let frozen_active = policy.is_frozen_enforced(&workspace_root);
    let allow_gov_edit = std::env::var("QME_ALLOW_GOVERNANCE_EDIT").ok().as_deref() == Some("1");

    // Shell command execution guard (`run_command`, `bash`, `shell`)
    if matches!(tool_name, "run_command" | "bash" | "shell") {
        let Some(cmd) = args
            .get("CommandLine")
            .or_else(|| args.get("command"))
            .or_else(|| args.get("cmd"))
            .and_then(Value::as_str)
        else {
            return PreToolUseOutput::deny(
                "fail-closed: missing shell command string (`CommandLine`/`command`) in run_command args",
            );
        };

        // Resolve effective shell working directory (`args.Cwd` -> payload `cwd` -> `workspace_root`)
        let payload_cwd_buf = cwd.map(PathBuf::from);
        let shell_cwd = if let Some(c) = arg_cwd {
            let p = Path::new(c);
            if p.is_absolute() {
                p.to_path_buf()
            } else {
                payload_cwd_buf
                    .as_deref()
                    .unwrap_or(workspace_root.as_path())
                    .join(p)
            }
        } else {
            payload_cwd_buf.unwrap_or_else(|| workspace_root.clone())
        };

        if let Some(reason) = check_shell_command(
            cmd,
            &shell_cwd,
            &workspace_root,
            &policy,
            frozen_active,
            allow_gov_edit,
        ) {
            return PreToolUseOutput::deny(format!("PreToolUse denied ({tool_name}): {reason}"));
        }
        if shell_cwd != workspace_root
            && let Some(reason) = check_shell_command(
                cmd,
                &workspace_root,
                &workspace_root,
                &policy,
                frozen_active,
                allow_gov_edit,
            )
        {
            return PreToolUseOutput::deny(format!("PreToolUse denied ({tool_name}): {reason}"));
        }

        return PreToolUseOutput::allow();
    }

    // File write/edit tools (active + legacy names)
    let raw_target_path = args
        .get("Path")
        .or_else(|| args.get("TargetFile"))
        .or_else(|| args.get("path"))
        .or_else(|| args.get("target_file"))
        .or_else(|| args.get("file_path"))
        .and_then(Value::as_str);

    let Some(raw_path) = raw_target_path else {
        return PreToolUseOutput::deny(format!(
            "fail-closed: tool `{tool_name}` missing target path (`Path`/`TargetFile`)"
        ));
    };

    let base_cwd = cwd
        .or(arg_cwd)
        .map_or_else(|| workspace_root.clone(), PathBuf::from);
    let all_candidates = collect_all_path_candidates(raw_path, &base_cwd, &workspace_root);
    let display_rel = all_candidates
        .first()
        .cloned()
        .unwrap_or_else(|| normalize_to_workspace_rel(raw_path, &workspace_root));

    // 1. Always protect `.agents/hooks.json` & `.agents/mcp_config.json` unless explicitly unlocked
    if !allow_gov_edit
        && let Some(hit) = all_candidates
            .iter()
            .find(|p| is_protected_config_path(p, &policy))
    {
        return PreToolUseOutput::deny(format!(
            "PreToolUse denied: `{hit}` is a protected governance config (set QME_ALLOW_GOVERNANCE_EDIT=1 only with explicit human approval)"
        ));
    }

    // 2. Deny edits to frozen paths (`specs/`, `benchmarks/frozen/`) once frozen or when QME_ENFORCE_FROZEN=1
    if frozen_active
        && let Some(hit) = all_candidates.iter().find(|p| is_frozen_path(p, &policy))
    {
        return PreToolUseOutput::deny(format!(
            "PreToolUse denied: `{hit}` is under a frozen specification/benchmark path (`{}` active)",
            policy.freeze_manifest
        ));
    }

    // 3. Scan all written/replaced content payloads for banned Lean/Rust tokens
    let payloads = extract_content_payloads(args);
    let is_lean = all_candidates.iter().any(|p| p.ends_with(".lean"));
    let is_rust = all_candidates.iter().any(|p| p.ends_with(".rs"));

    if is_lean {
        for content in &payloads {
            let hits = scan_lean_content(content);
            if !hits.is_empty() {
                return PreToolUseOutput::deny(format!(
                    "PreToolUse denied: banned Lean anti-cheat token(s) in `{display_rel}`: {}",
                    hits.join("; ")
                ));
            }
        }
    } else if is_rust && !is_target_strictly_in_rust_tcb(raw_path, &base_cwd, &workspace_root, &policy)
    {
        for content in &payloads {
            let hits = scan_rust_content(content);
            if !hits.is_empty() {
                return PreToolUseOutput::deny(format!(
                    "PreToolUse denied: forbidden Rust `unsafe` outside `{}` in `{display_rel}`: {}",
                    policy.rust_tcb_allowlist.join(", "),
                    hits.join("; ")
                ));
            }
        }
    }

    PreToolUseOutput::allow()
}

/// Evaluates `PostToolUse` stdin payload: validates touched JSON/TOML/Lean/Rust file on disk.
pub fn handle_post_tool_use(raw_stdin: &str) -> PostToolUseOutput {
    let Ok(payload) = serde_json::from_str::<Value>(raw_stdin) else {
        return PostToolUseOutput::ok();
    };
    let cwd = payload
        .get("cwd")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty());
    let workspace_paths = extract_workspace_paths(&payload);
    let workspace_root = resolve_workspace_root(cwd, &workspace_paths);
    let policy = HookPolicy::load_for_workspace(&workspace_root);

    let raw_target = payload
        .get("toolCall")
        .and_then(|tc| tc.get("args"))
        .and_then(Value::as_object)
        .and_then(|args| {
            args.get("Path")
                .or_else(|| args.get("TargetFile"))
                .or_else(|| args.get("path"))
                .or_else(|| args.get("target_file"))
                .or_else(|| args.get("file_path"))
                .and_then(Value::as_str)
        });

    let Some(raw_path) = raw_target else {
        return PostToolUseOutput::ok();
    };

    let base_cwd = cwd.map_or_else(|| workspace_root.clone(), PathBuf::from);
    let all_candidates = collect_all_path_candidates(raw_path, &base_cwd, &workspace_root);
    let rel_path = all_candidates
        .first()
        .cloned()
        .unwrap_or_else(|| normalize_to_workspace_rel(raw_path, &workspace_root));

    let disk_path = if Path::new(raw_path).is_absolute() {
        PathBuf::from(raw_path)
    } else if let Some(c) = cwd
        && Path::new(c).join(raw_path).is_file()
    {
        Path::new(c).join(raw_path)
    } else {
        workspace_root.join(&rel_path)
    };

    let Ok(content) = fs::read_to_string(&disk_path) else {
        return PostToolUseOutput::ok();
    };

    if all_candidates.iter().any(|p| p.ends_with(".json"))
        && let Err(err) = serde_json::from_str::<Value>(&content)
    {
        return PostToolUseOutput::overwrite(format!(
            "PostToolUse fast-check FAILED for `{rel_path}`: invalid JSON: {err}"
        ));
    }

    if all_candidates.iter().any(|p| p.ends_with(".toml"))
        && let Err(err) = toml::from_str::<toml::Value>(&content)
    {
        return PostToolUseOutput::overwrite(format!(
            "PostToolUse fast-check FAILED for `{rel_path}`: invalid TOML: {err}"
        ));
    }

    if all_candidates.iter().any(|p| p.ends_with(".lean")) {
        let hits = scan_lean_content(&content);
        if !hits.is_empty() {
            return PostToolUseOutput::overwrite(format!(
                "PostToolUse fast-check FAILED for `{rel_path}`: {}",
                hits.join("; ")
            ));
        }
    }

    if all_candidates.iter().any(|p| p.ends_with(".rs"))
        && !is_target_strictly_in_rust_tcb(raw_path, &base_cwd, &workspace_root, &policy)
    {
        let hits = scan_rust_content(&content);
        if !hits.is_empty() {
            return PostToolUseOutput::overwrite(format!(
                "PostToolUse fast-check FAILED for `{rel_path}`: {}",
                hits.join("; ")
            ));
        }
    }

    PostToolUseOutput::ok()
}

/// Evaluates `Stop` stdin payload: respects `terminationReason`, scans workspace for anti-cheat
/// violations, and caps continuation loops at `max_stop_continuations` (default 3).
pub fn handle_stop(raw_stdin: &str) -> StopOutput {
    let Ok(payload) = serde_json::from_str::<Value>(raw_stdin) else {
        return StopOutput::allow_stop();
    };

    if let Some(reason) = payload.get("terminationReason").and_then(Value::as_str)
        && matches!(
            reason,
            "USER_CANCELED"
                | "ERROR"
                | "MAX_INVOCATIONS"
                | "MAX_FORCED_INVOCATIONS"
                | "MAX_TOKEN_BUDGET_EXCEEDED"
        )
    {
        return StopOutput::allow_stop();
    }

    let cwd = payload.get("cwd").and_then(Value::as_str);
    let workspace_paths = extract_workspace_paths(&payload);
    let workspace_root = resolve_workspace_root(cwd, &workspace_paths);
    let policy = HookPolicy::load_for_workspace(&workspace_root);

    let violations = scan_workspace_for_violations(&workspace_root, &policy);

    let conv_id = payload
        .get("conversationId")
        .and_then(Value::as_str)
        .unwrap_or("default");
    let continuation_active = payload
        .get("continuationActive")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let execution_num = payload.get("executionNum").and_then(Value::as_u64);

    if violations.is_empty() {
        let _ = clear_stop_counter(conv_id);
        return StopOutput::allow_stop();
    }

    let max_cycles = policy.max_stop_continuations;
    let current_cycle = if let Some(exec_num) = execution_num {
        exec_num
    } else if continuation_active {
        read_stop_counter(conv_id)
    } else {
        0
    };

    if current_cycle >= max_cycles {
        let _ = clear_stop_counter(conv_id);
        return StopOutput::allow_stop();
    }

    if execution_num.is_none() {
        let _ = write_stop_counter(conv_id, current_cycle + 1);
    }

    StopOutput::continue_with(format!(
        "Stop gate blocked (continuation {}/{}): anti-cheat violation(s) detected:\n{}",
        current_cycle + 1,
        max_cycles,
        violations.join("\n")
    ))
}

fn scan_workspace_for_violations(workspace_root: &Path, policy: &HookPolicy) -> Vec<String> {
    let mut violations = Vec::new();
    let proofs_dir = workspace_root.join("proofs");
    if proofs_dir.is_dir() {
        collect_violations_recursive(&proofs_dir, workspace_root, policy, &mut violations);
    }
    let crates_dir = workspace_root.join("crates");
    if crates_dir.is_dir() {
        collect_violations_recursive(&crates_dir, workspace_root, policy, &mut violations);
    }
    violations
}

fn collect_violations_recursive(
    dir: &Path,
    workspace_root: &Path,
    policy: &HookPolicy,
    violations: &mut Vec<String>,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
    paths.sort();

    for path in paths {
        if path.is_dir() {
            if let Some(name) = path.file_name().and_then(|n| n.to_str())
                && matches!(name, "target" | ".git" | ".lake")
            {
                continue;
            }
            collect_violations_recursive(&path, workspace_root, policy, violations);
        } else if path.is_file() {
            let rel = normalize_to_workspace_rel(&path.to_string_lossy(), workspace_root);
            if rel.ends_with(".lean") {
                if let Ok(content) = fs::read_to_string(&path) {
                    for hit in scan_lean_content(&content) {
                        violations.push(format!("{rel}: {hit}"));
                    }
                }
            } else if rel.ends_with(".rs")
                && !is_in_rust_tcb(&rel, policy)
                && let Ok(content) = fs::read_to_string(&path)
            {
                for hit in scan_rust_content(&content) {
                    violations.push(format!("{rel}: {hit}"));
                }
            }
        }
    }
}

fn stop_counter_path(conv_id: &str) -> PathBuf {
    let base = std::env::var("QME_STOP_STATE_DIR")
        .map_or_else(|_| std::env::temp_dir(), PathBuf::from);
    let sanitized: String = conv_id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '_' })
        .take(64)
        .collect();
    base.join(format!("qme-hooks-stop-{sanitized}.count"))
}

fn read_stop_counter(conv_id: &str) -> u64 {
    let path = stop_counter_path(conv_id);
    fs::read_to_string(path)
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .unwrap_or(0)
}

fn write_stop_counter(conv_id: &str, count: u64) -> std::io::Result<()> {
    let path = stop_counter_path(conv_id);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, count.to_string())
}

fn clear_stop_counter(conv_id: &str) -> std::io::Result<()> {
    let path = stop_counter_path(conv_id);
    if path.exists() {
        fs::remove_file(path)?;
    }
    Ok(())
}

fn extract_workspace_paths(payload: &Value) -> Vec<String> {
    payload
        .get("workspacePaths")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(Value::as_str)
                .map(ToString::to_string)
                .collect()
        })
        .unwrap_or_default()
}

fn extract_content_payloads(args: &serde_json::Map<String, Value>) -> Vec<String> {
    const CONTENT_KEYS: &[&str] = &[
        "CodeContent",
        "ReplacementContent",
        "content",
        "new_str",
        "new_string",
        "NewString",
        "NewContent",
        "new_content",
    ];
    let mut payloads = Vec::new();
    for key in CONTENT_KEYS {
        if let Some(s) = args.get(*key).and_then(Value::as_str) {
            payloads.push(s.to_string());
        }
    }
    for array_key in ["ReplacementChunks", "edits"] {
        if let Some(chunks) = args.get(array_key).and_then(Value::as_array) {
            for chunk in chunks {
                for key in CONTENT_KEYS {
                    if let Some(s) = chunk.get(*key).and_then(Value::as_str) {
                        payloads.push(s.to_string());
                    }
                }
            }
        }
    }
    payloads
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pre_tool_use_fails_closed_on_empty_or_malformed_json() {
        let empty = handle_pre_tool_use("");
        assert_eq!(empty.decision, "deny");
        assert!(empty.reason.is_some());

        let bad = handle_pre_tool_use("{not valid json");
        assert_eq!(bad.decision, "deny");
        assert!(bad.reason.unwrap().contains("malformed JSON"));
    }

    #[test]
    fn pre_tool_use_blocks_lean_sorry_and_axiom_and_allows_clean_rust() {
        let lean_sorry = serde_json::json!({
            "cwd": "/tmp/nonexistent-ws",
            "toolCall": {
                "name": "write_file",
                "args": {
                    "Path": "proofs/Soundness.lean",
                    "content": "theorem bad : False := by\n  sorry"
                }
            }
        })
        .to_string();
        assert_eq!(handle_pre_tool_use(&lean_sorry).decision, "deny");

        let lean_axiom = serde_json::json!({
            "cwd": "/tmp/nonexistent-ws",
            "toolCall": {
                "name": "write_to_file",
                "args": {
                    "TargetFile": "proofs/Bad.lean",
                    "CodeContent": "axiom fake : False"
                }
            }
        })
        .to_string();
        assert_eq!(handle_pre_tool_use(&lean_axiom).decision, "deny");

        let clean_rs = serde_json::json!({
            "cwd": "/tmp/nonexistent-ws",
            "toolCall": {
                "name": "write_file",
                "args": {
                    "Path": "crates/qme-core/src/example.rs",
                    "CodeContent": "pub fn add(a: u32, b: u32) -> u32 { a + b }"
                }
            }
        })
        .to_string();
        assert_eq!(handle_pre_tool_use(&clean_rs).decision, "allow");
    }

    #[test]
    fn pre_tool_use_protects_hooks_config_and_rust_unsafe() {
        let hooks_edit = serde_json::json!({
            "cwd": "/tmp/nonexistent-ws",
            "toolCall": {
                "name": "edit_file",
                "args": {
                    "Path": ".agents/hooks.json",
                    "ReplacementContent": "{}"
                }
            }
        })
        .to_string();
        assert_eq!(handle_pre_tool_use(&hooks_edit).decision, "deny");

        let rust_unsafe = serde_json::json!({
            "cwd": "/tmp/nonexistent-ws",
            "toolCall": {
                "name": "replace_file_content",
                "args": {
                    "TargetFile": "crates/qme-core/src/qtt.rs",
                    "ReplacementContent": "pub fn hack() { unsafe { std::hint::unreachable_unchecked() } }"
                }
            }
        })
        .to_string();
        assert_eq!(handle_pre_tool_use(&rust_unsafe).decision, "deny");

        // Inside rust_tcb_allowlist is permitted by policy
        let rust_tcb = serde_json::json!({
            "cwd": "/tmp/nonexistent-ws",
            "toolCall": {
                "name": "write_file",
                "args": {
                    "Path": "crates/qme-core/src/runtime_tcb/reuse.rs",
                    "CodeContent": "// SAFETY: proved\npub unsafe fn reuse() {}"
                }
            }
        })
        .to_string();
        assert_eq!(handle_pre_tool_use(&rust_tcb).decision, "allow");
    }
}
