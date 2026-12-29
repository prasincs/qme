//! CLI entrypoint for `qme-harness`.
//!
//! Subcommands:
//! - `check <file.qme> [--erase] [--eval] [--zoom] [--viz-html <out.html>]`
//! - `compile <file.qme> [--emit-rust <out.rs>] [--out <bin>] [--int-width i64|i128] [--entry <fn_name>]`
//! - `repl`
//! - `suite [<dir>]`
//! - `demo [--html <path>]`
//! - `check-governance`
//! - `gate1` (M1 Pure-Rust soundness property fuzzing runner)
//! - `gate2` (M1 Lean 4 + leanexport + binary-verified doppio runner)
//! - `gate3 [--record-jsonl <path>] [--label <name>] [--decision KEEP|DISCARD] [--scorecard <path>]`
//!   (M3 real fail-closed systems, incremental compiler, & Semantic Zoom benchmark runner)
//! - `wasm-bench [--json]` (M4 real `wasm32-unknown-unknown` binary size & `0 B` Grade-0 Wasm runner)

#![forbid(unsafe_code)]

use qme_core::codegen_rust::IntWidth;
use qme_harness::acp::{run_acp_stdio_bridge, run_acp_subprocess_probe};
use qme_harness::demo::run_demo;
use qme_harness::gate1::run_gate1;
use qme_harness::gate2::run_gate2;
use qme_harness::gate3::{Gate3Options, run_gate3};
use qme_harness::governance::run_governance_checks;
use qme_harness::mcp::run_mcp_stdio_server;
use qme_harness::playground::{
    CheckOptions, CompileOptions, run_check_file, run_compile_file, run_repl, run_suite,
};
use qme_harness::wasm_bench::{WasmBenchOptions, run_wasm_bench_cli};
use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

fn find_repo_root() -> PathBuf {
    let cur = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut cursor = Some(cur.as_path());
    while let Some(dir) = cursor {
        if dir.join("Cargo.toml").is_file() && dir.join("specs/axiom_whitelist.toml").is_file() {
            return dir.to_path_buf();
        }
        cursor = dir.parent();
    }
    cur
}

fn print_help() {
    println!("Core-QME Pure-Rust Three-Gate Harness & `.qme` Playground CLI");
    println!("Usage:");
    println!("  qme-harness check <file.qme> [--erase] [--eval] [--zoom] [--viz-html <out.html>]");
    println!("                                      Parse & statically check a `.qme` file");
    println!("  qme-harness compile <file.qme> [--emit-rust <out.rs>] [--out <bin>] [--int-width i64|i128] [--entry <fn_name>]");
    println!("                                      Emit Grade-0-erased Rust and/or compile native `-O3` binary");
    println!("  qme-harness repl                    Start interactive `.qme` playground REPL");
    println!("  qme-harness suite [<dir>]           Run `.qme` examples & adversarial soundness suite");
    println!("  qme-harness demo [--html <path>]    Run live qme-hooks + Core-QME demos & emit HTML/SVG snapshot");
    println!("  qme-harness check-governance        Validate rules, skills, agents, hooks, MCP, ADRs, & frozen specs/");
    println!("  qme-harness mcp | mcp-serve         Start Pure-Rust rmcp stdio MCP server (5 Core-QME tools)");
    println!("  qme-harness acp-bridge [--client <cmd> [args...] [--prompt <text>]]");
    println!("                                      Start standalone ACP JSON-RPC 2.0 stdio bridge or probe an ACP agent");
    println!("  qme-harness gate1                   Run Gate 1 Pure-Rust soundness property fuzzing & adversarial suite");
    println!("  qme-harness gate2                   Run Gate 2 Lean 4 build, axiom audit, leanexport, & pinned doppio");
    println!("  qme-harness gate3 [--record-jsonl <path>] [--label <name>] [--decision KEEP|DISCARD] [--scorecard <path>]");
    println!("                                      Run Gate 3 systems, incremental-latency, & Semantic Zoom benchmarks");
    println!("  qme-harness wasm-bench [--json]     Run M4 real `wasm32-unknown-unknown` binary size & `0 B` Grade-0 Wasm bench");
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_help();
        return ExitCode::SUCCESS;
    }

    let repo_root = find_repo_root();

    match args[0].as_str() {
        "check" => {
            let Some(file_arg) = args.get(1) else {
                eprintln!("qme-harness error: `check` requires a `.qme` file path");
                return ExitCode::FAILURE;
            };
            let file_path = PathBuf::from(file_arg);
            let mut opts = CheckOptions::default();
            let mut i = 2usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--erase" => {
                        opts.show_erase = true;
                        i += 1;
                    }
                    "--eval" => {
                        opts.run_eval = true;
                        i += 1;
                    }
                    "--zoom" => {
                        opts.show_zoom = true;
                        i += 1;
                    }
                    "--viz-html" => {
                        let Some(out) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--viz-html` requires an output path");
                            return ExitCode::FAILURE;
                        };
                        opts.viz_html = Some(PathBuf::from(out));
                        i += 2;
                    }
                    other => {
                        eprintln!("qme-harness error: unknown flag `{other}` for `check`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            match run_check_file(&file_path, &opts) {
                Ok(true) => ExitCode::SUCCESS,
                Ok(false) => ExitCode::FAILURE,
                Err(err) => {
                    eprintln!("qme-harness check error: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "compile" => {
            let Some(file_arg) = args.get(1) else {
                eprintln!("qme-harness error: `compile` requires a `.qme` file path");
                return ExitCode::FAILURE;
            };
            let file_path = PathBuf::from(file_arg);
            let mut opts = CompileOptions::default();
            let mut i = 2usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--emit-rust" => {
                        let Some(out) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--emit-rust` requires an output `.rs` path");
                            return ExitCode::FAILURE;
                        };
                        opts.emit_rust = Some(PathBuf::from(out));
                        i += 2;
                    }
                    "--out" => {
                        let Some(out) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--out` requires an output binary path");
                            return ExitCode::FAILURE;
                        };
                        opts.out_bin = Some(PathBuf::from(out));
                        i += 2;
                    }
                    "--int-width" => {
                        let Some(width) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--int-width` requires `i64` or `i128`");
                            return ExitCode::FAILURE;
                        };
                        opts.int_width = match width.as_str() {
                            "i64" => IntWidth::I64,
                            "i128" => IntWidth::I128,
                            other => {
                                eprintln!(
                                    "qme-harness error: unsupported `--int-width` value `{other}` (expected `i64` or `i128`)"
                                );
                                return ExitCode::FAILURE;
                            }
                        };
                        i += 2;
                    }
                    "--entry" => {
                        let Some(fn_name) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--entry` requires a function name");
                            return ExitCode::FAILURE;
                        };
                        opts.entry = Some(fn_name.clone());
                        i += 2;
                    }
                    other => {
                        eprintln!("qme-harness error: unknown flag `{other}` for `compile`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            match run_compile_file(&file_path, &opts) {
                Ok(true) => ExitCode::SUCCESS,
                Ok(false) => ExitCode::FAILURE,
                Err(err) => {
                    eprintln!("qme-harness compile error: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "repl" => match run_repl() {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("qme-harness repl error: {err}");
                ExitCode::FAILURE
            }
        },
        "suite" => {
            let dir = args
                .get(1)
                .map_or_else(|| repo_root.join("examples"), PathBuf::from);
            match run_suite(&dir) {
                Ok(true) => ExitCode::SUCCESS,
                Ok(false) => ExitCode::FAILURE,
                Err(err) => {
                    eprintln!("qme-harness suite error: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "check-governance" => {
            let report = run_governance_checks(&repo_root);
            report.print_summary();
            if report.all_passed() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        "demo" => {
            let mut html_path = repo_root.join("target/m0_demo.html");
            let mut i = 1usize;
            while i < args.len() {
                if args[i] == "--html" {
                    if let Some(p) = args.get(i + 1) {
                        html_path = PathBuf::from(p);
                        i += 2;
                        continue;
                    }
                    eprintln!("qme-harness error: `--html` requires a file path argument");
                    return ExitCode::FAILURE;
                }
                eprintln!("qme-harness error: unknown argument `{}` for `demo`", args[i]);
                return ExitCode::FAILURE;
            }
            match run_demo(&repo_root, &html_path) {
                Ok(()) => ExitCode::SUCCESS,
                Err(err) => {
                    eprintln!("qme-harness demo FAILED: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "mcp" | "mcp-serve" => match run_mcp_stdio_server(repo_root) {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("qme-harness mcp-serve FAILED: {err}");
                ExitCode::FAILURE
            }
        },
        "acp-bridge" => {
            if args.len() == 1 {
                match run_acp_stdio_bridge(repo_root) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(err) => {
                        eprintln!("qme-harness acp-bridge FAILED: {err}");
                        ExitCode::FAILURE
                    }
                }
            } else if args.get(1).map(String::as_str) == Some("--client") {
                let Some(program) = args.get(2) else {
                    eprintln!("qme-harness error: `acp-bridge --client` requires a program name (e.g. `agy`)");
                    return ExitCode::FAILURE;
                };
                let mut client_args = Vec::new();
                let mut prompt_text = None;
                let mut i = 3usize;
                while i < args.len() {
                    if args[i] == "--prompt" {
                        let Some(text) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--prompt` requires text");
                            return ExitCode::FAILURE;
                        };
                        prompt_text = Some(text.as_str());
                        i += 2;
                    } else {
                        client_args.push(args[i].clone());
                        i += 1;
                    }
                }
                match run_acp_subprocess_probe(program, &client_args, &repo_root, prompt_text) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(err) => {
                        eprintln!("qme-harness acp-bridge --client FAILED: {err}");
                        ExitCode::FAILURE
                    }
                }
            } else {
                eprintln!("qme-harness error: unknown arguments `{:?}` for `acp-bridge`", &args[1..]);
                ExitCode::FAILURE
            }
        }
        "gate1" => ExitCode::from(run_gate1(&repo_root)),
        "gate2" => ExitCode::from(run_gate2(&repo_root)),
        "gate3" => {
            let mut opts = Gate3Options::default();
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--record-jsonl" => {
                        let Some(path) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--record-jsonl` requires a file path");
                            return ExitCode::FAILURE;
                        };
                        opts.record_jsonl = Some(PathBuf::from(path));
                        i += 2;
                    }
                    "--label" => {
                        let Some(label) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--label` requires a run label");
                            return ExitCode::FAILURE;
                        };
                        opts.label = Some(label.clone());
                        i += 2;
                    }
                    "--decision" => {
                        let Some(dec) = args.get(i + 1) else {
                            eprintln!(
                                "qme-harness error: `--decision` requires `KEEP` or `DISCARD`"
                            );
                            return ExitCode::FAILURE;
                        };
                        if dec != "KEEP" && dec != "DISCARD" {
                            eprintln!(
                                "qme-harness error: unsupported `--decision` value `{dec}` (expected `KEEP` or `DISCARD`)"
                            );
                            return ExitCode::FAILURE;
                        }
                        opts.decision = Some(dec.clone());
                        i += 2;
                    }
                    "--scorecard" => {
                        let Some(path) = args.get(i + 1) else {
                            eprintln!("qme-harness error: `--scorecard` requires a file path");
                            return ExitCode::FAILURE;
                        };
                        opts.scorecard = Some(PathBuf::from(path));
                        i += 2;
                    }
                    other => {
                        eprintln!("qme-harness error: unknown flag `{other}` for `gate3`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            ExitCode::from(run_gate3(&repo_root, &opts))
        }
        "export-challenge" => {
            let out_path = args
                .get(1)
                .map_or_else(|| repo_root.join("benchmarks/frozen/challenge.ndjson"), PathBuf::from);
            match qme_harness::gate2::export_stage_b_challenge(&repo_root, &out_path) {
                Ok(count) => {
                    println!(
                        "Exported Stage B challenge NDJSON ({count} theorem obligations) to {}",
                        out_path.display()
                    );
                    ExitCode::SUCCESS
                }
                Err(err) => {
                    eprintln!("qme-harness export-challenge FAILED: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "wasm-bench" => {
            let mut opts = WasmBenchOptions::default();
            for arg in &args[1..] {
                match arg.as_str() {
                    "--json" => opts.json_only = true,
                    other => {
                        eprintln!("qme-harness error: unknown flag `{other}` for `wasm-bench`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            ExitCode::from(run_wasm_bench_cli(&repo_root, &opts))
        }
        other => {
            eprintln!("qme-harness error: unknown subcommand `{other}`");
            print_help();
            ExitCode::FAILURE
        }
    }
}
