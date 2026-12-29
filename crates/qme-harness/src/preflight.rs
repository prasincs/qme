//! Honest M0 preflight & host/toolchain readiness diagnostics for `gate1`, `gate2`, and `gate3`.
//!
//! Never fakes M1/M3 pass verdicts: always prints `STATUS: M0 PREFLIGHT ONLY` and returns
//! exit code `2` until full gates activate in M1/M3.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use toml::Value as TomlValue;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GateKind {
    Gate1,
    Gate2,
    Gate3,
}

impl GateKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Gate1 => "Gate 1 (Pure-Rust Soundness Fuzzing — bolero + proptest)",
            Self::Gate2 => "Gate 2 (Lean 4 / leanexport / doppio + comparator)",
            Self::Gate3 => "Gate 3 (Systems Runtime, Incremental Latency & Semantic Zoom Benchmarks)",
        }
    }

    pub fn activates_in(self) -> &'static str {
        match self {
            Self::Gate1 | Self::Gate2 => "M1",
            Self::Gate3 => "M3",
        }
    }
}

/// Runs transparent M0 preflight diagnostics and returns the non-zero exit code (`2`)
/// so pre-M1/M3 preflight invocations can NEVER be mistaken for a passing gate verdict.
pub fn run_gate_preflight(repo_root: &Path, gate: GateKind) -> u8 {
    println!("=== Core-QME {} ===", gate.label());
    println!(
        "STATUS: M0 PREFLIGHT ONLY (full gate activates in {}; refusing to emit false PASS)",
        gate.activates_in()
    );
    println!("Host OS/Arch : {}/{}", env::consts::OS, env::consts::ARCH);

    // TracerPid check (Linux /proc/self/status; gracefully handles absent Yama sysctl)
    match read_tracer_pid() {
        Some(0) => println!("TracerPid    : 0 (clean — Doppio process-isolation check OK)"),
        Some(pid) => println!("TracerPid    : {pid} (WARNING: tracer attached — Doppio forbids ptrace)"),
        None => println!("TracerPid    : unavailable on non-Linux host"),
    }

    let yama_present = Path::new("/proc/sys/kernel/yama/ptrace_scope").exists();
    println!(
        "Yama ptrace  : {}",
        if yama_present {
            "present"
        } else {
            "absent (non-blocking when TracerPid == 0 per ADR-004)"
        }
    );

    // Read specs/axiom_whitelist.toml
    let whitelist_path = repo_root.join("specs/axiom_whitelist.toml");
    match fs::read_to_string(&whitelist_path).and_then(|s| {
        toml::from_str::<TomlValue>(&s)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
    }) {
        Ok(val) => {
            let toolchain = val
                .get("lean")
                .and_then(|l| l.get("toolchain"))
                .and_then(TomlValue::as_str)
                .unwrap_or("<missing>");
            let doppio_sha = val
                .get("doppio")
                .and_then(|d| d.get("sha256"))
                .and_then(TomlValue::as_str)
                .unwrap_or("<missing>");
            println!("Pinned Lean  : {toolchain}");
            println!("Pinned Doppio: sha256={doppio_sha}");
        }
        Err(err) => {
            println!("Whitelist    : ERROR reading specs/axiom_whitelist.toml: {err}");
        }
    }

    let frozen_manifest = repo_root.join("specs/SHA256SUMS");
    println!(
        "Freeze State : {}",
        if frozen_manifest.exists() {
            "FROZEN (specs/SHA256SUMS present)"
        } else {
            "UNFROZEN M0 DRAFT (specs/SHA256SUMS absent — awaiting human review & /grill-me)"
        }
    );

    println!("Toolchain Availability Probe:");
    for tool in [
        "rustc",
        "cargo",
        "cargo-bolero",
        "elan",
        "lean",
        "lake",
        "slean",
        "doppio",
        "con-ron",
        "con-leche",
    ] {
        let loc = find_tool(tool);
        match loc {
            Some(p) => println!("  - {tool:<14}: PRESENT ({})", p.display()),
            None => println!("  - {tool:<14}: NOT INSTALLED (staged for M1)"),
        }
    }

    println!(
        "Exit Code    : 2 (M0 preflight diagnostic only; full {} activates in {})",
        gate.label(),
        gate.activates_in()
    );
    2
}

/// Parses `TracerPid:` from `/proc/self/status` on Linux.
pub fn read_tracer_pid() -> Option<u32> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("TracerPid:") {
            return rest.trim().parse::<u32>().ok();
        }
    }
    None
}

fn find_tool(name: &str) -> Option<PathBuf> {
    if name == "doppio" {
        if let Ok(explicit) = env::var("QME_DOPPIO_BIN") {
            let p = PathBuf::from(explicit.trim());
            if p.is_file() {
                return Some(p);
            }
        }
        if let Ok(home) = env::var("HOME") {
            for rel in [".cache/core-qme/bin/doppio", ".cache/core-qme/doppio"] {
                let cached = PathBuf::from(&home).join(rel);
                if cached.is_file() {
                    return Some(cached);
                }
            }
        }
    }
    let path_env = crate::gate2::build_augmented_path();
    crate::gate2::find_in_path(name, &path_env)
}
