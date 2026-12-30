//! First-class `qme` CLI binary for Core-QME (`#![forbid(unsafe_code)]`).
//!
//! Thin entrypoint delegating cleanly to the shared `qme-harness` CLI implementation
//! so both `qme` and `qme-harness` binaries expose identical Core-QME capabilities
//! with crisp `qme` UX (`qme check`, `qme run`, `qme build`, `qme test`, `qme viz`).

#![forbid(unsafe_code)]

#[path = "../main.rs"]
mod cli;

fn main() -> std::process::ExitCode {
    cli::run_cli("qme")
}
