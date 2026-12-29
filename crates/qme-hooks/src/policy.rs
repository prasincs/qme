//! Policy loading for `qme-hooks` from `specs/axiom_whitelist.toml` with fail-closed defaults.

use serde::Deserialize;
use std::fs;
use std::path::{Path, PathBuf};

/// Parsed `[hooks]` policy matching `PROJECT.md` Interface Contract #1.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HookPolicy {
    pub frozen_paths: Vec<String>,
    pub protected_config_paths: Vec<String>,
    pub freeze_manifest: String,
    pub max_stop_continuations: u64,
    pub banned_lean_tokens: Vec<String>,
    pub banned_rust_tokens: Vec<String>,
    pub rust_tcb_allowlist: Vec<String>,
}

impl Default for HookPolicy {
    /// Strict conservative fallback defaults used whenever `specs/axiom_whitelist.toml`
    /// is missing or unreadable (never fails open).
    fn default() -> Self {
        Self {
            frozen_paths: vec!["specs/".to_string(), "benchmarks/frozen/".to_string()],
            protected_config_paths: vec![
                ".agents/hooks.json".to_string(),
                ".agents/mcp_config.json".to_string(),
            ],
            freeze_manifest: "specs/SHA256SUMS".to_string(),
            max_stop_continuations: 3,
            banned_lean_tokens: vec![
                "sorry".to_string(),
                "sorryAx".to_string(),
                "Admitted".to_string(),
                "admit".to_string(),
                "assume".to_string(),
                "axiom ".to_string(),
                "native_decide".to_string(),
                "Lean.ofReduceBool".to_string(),
                "Lean.trustCompiler".to_string(),
                "@[implemented_by".to_string(),
                "@[extern".to_string(),
                "unsafe ".to_string(),
            ],
            banned_rust_tokens: vec!["unsafe ".to_string()],
            rust_tcb_allowlist: vec!["crates/qme-core/src/runtime_tcb/".to_string()],
        }
    }
}

#[derive(Debug, Deserialize)]
struct WhitelistFile {
    hooks: Option<HooksSection>,
}

#[derive(Debug, Deserialize)]
struct HooksSection {
    frozen_paths: Option<Vec<String>>,
    protected_config_paths: Option<Vec<String>>,
    freeze_manifest: Option<String>,
    max_stop_continuations: Option<u64>,
    banned_lean_tokens: Option<Vec<String>>,
    banned_rust_tokens: Option<Vec<String>>,
    rust_tcb_allowlist: Option<Vec<String>>,
}

impl HookPolicy {
    /// Resolves workspace root starting from `hint_cwd` (walking up until `specs/axiom_whitelist.toml`
    /// or `Cargo.toml` is found) and loads policy with strict fail-closed fallbacks.
    pub fn load_for_workspace(workspace_root: &Path) -> Self {
        let mut policy = Self::default();
        let path = workspace_root.join("specs/axiom_whitelist.toml");
        let Ok(raw) = fs::read_to_string(&path) else {
            return policy;
        };
        let Ok(parsed) = toml::from_str::<WhitelistFile>(&raw) else {
            return policy;
        };
        let Some(hooks) = parsed.hooks else {
            return policy;
        };

        if let Some(v) = hooks.frozen_paths
            && !v.is_empty()
        {
            policy.frozen_paths = v;
        }
        if let Some(v) = hooks.protected_config_paths
            && !v.is_empty()
        {
            policy.protected_config_paths = v;
        }
        if let Some(v) = hooks.freeze_manifest
            && !v.trim().is_empty()
        {
            policy.freeze_manifest = v;
        }
        if let Some(v) = hooks.max_stop_continuations
            && v > 0
        {
            policy.max_stop_continuations = v;
        }
        if let Some(v) = hooks.banned_lean_tokens
            && !v.is_empty()
        {
            policy.banned_lean_tokens = v;
        }
        if let Some(v) = hooks.banned_rust_tokens
            && !v.is_empty()
        {
            policy.banned_rust_tokens = v;
        }
        if let Some(v) = hooks.rust_tcb_allowlist {
            policy.rust_tcb_allowlist = v;
        }
        policy
    }

    /// Returns `true` iff frozen spec enforcement is active (`specs/SHA256SUMS` exists
    /// in `workspace_root` OR `QME_ENFORCE_FROZEN=1` is set).
    pub fn is_frozen_enforced(&self, workspace_root: &Path) -> bool {
        if std::env::var("QME_ENFORCE_FROZEN").ok().as_deref() == Some("1") {
            return true;
        }
        workspace_root.join(&self.freeze_manifest).exists()
    }
}

fn is_workspace_root_dir(dir: &Path) -> bool {
    dir.join("specs/axiom_whitelist.toml").is_file()
        || dir.join("specs/SHA256SUMS").is_file()
        || dir.join(".agents/hooks.json").is_file()
        || dir.join("proofs").is_dir()
        || dir.join("crates").is_dir()
        || dir.join("specs").is_dir()
        || dir.join("benchmarks/frozen").is_dir()
}

/// Resolves the Core-QME workspace root from stdin `cwd`, `workspacePaths`, or process CWD.
///
/// Note: Antigravity runs `.agents/hooks.json` commands with CWD = `.agents/`, so a trailing
/// `.agents` directory resolves to its parent. Self-contained workspaces (and subdirectories
/// like `specs/`, `.agents/`, `crates/qme-core/`, or `benchmarks/frozen/`) walk upward to the
/// enclosing workspace root before falling back to the hook process's own working directory.
pub fn resolve_workspace_root(cwd: Option<&str>, workspace_paths: &[String]) -> PathBuf {
    let mut candidates: Vec<PathBuf> = Vec::new();
    for ws in workspace_paths {
        if !ws.trim().is_empty() {
            candidates.push(PathBuf::from(ws));
        }
    }
    if let Some(c) = cwd
        && !c.trim().is_empty()
    {
        candidates.push(PathBuf::from(c));
    }
    if let Ok(cur) = std::env::current_dir() {
        candidates.push(cur);
    }

    // Walk upward from each candidate in priority order so subdirectory `cwd` values
    // (e.g. `<ws>/specs` or `<ws>/.agents`) resolve to `<ws>` rather than process CWD.
    for start in &candidates {
        let initial = if start.file_name().and_then(|n| n.to_str()) == Some(".agents") {
            start.parent().unwrap_or(start.as_path())
        } else {
            start.as_path()
        };
        let mut cursor = Some(initial);
        while let Some(dir) = cursor {
            if is_workspace_root_dir(dir) {
                return dir.to_path_buf();
            }
            cursor = dir.parent();
        }
    }

    if let Some(first) = candidates.into_iter().next() {
        if first.file_name().and_then(|n| n.to_str()) == Some(".agents")
            && let Some(parent) = first.parent()
        {
            return parent.to_path_buf();
        }
        return first;
    }

    PathBuf::from(".")
}
