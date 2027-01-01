//! Shared CLI implementation for both `qme` and `qme-harness` binaries (`#![forbid(unsafe_code)]`).
//!
//! Primary `qme` workflow subcommands:
//! - `check <file.qme> [--erase] [--eval] [--zoom] [--viz-html <out.html>]`
//! - `run <file.qme> [--backend eval|cranelift|rust] [--opt-level none|speed|speed_and_size] [--entry <fn>] [--int-width i64|i128]`
//! - `build <file.qme> [--backend cranelift|rust] [--opt-level none|speed|speed_and_size] [--entry <fn>] [-o|--out <bin>] [--emit-rust <out.rs>] [--emit-obj <out.o>] [--int-width i64|i128]`
//! - `test [<dir>]`
//! - `viz <file.qme> [-o|--out <out.html>]`
//! - `repl`
//!
//! Full `qme-harness` verification & tooling subcommands (preserved 100%):
//! - `compile` (alias for `build`), `suite` (alias for `test`), `demo`, `check-governance`,
//!   `mcp` | `mcp-serve`, `acp-bridge`, `gate1`, `gate2`, `gate3`, `export-challenge`, `wasm-bench`.

#![forbid(unsafe_code)]

use qme_core::codegen_rust::{
    IntWidth, OverflowMode, RustCodegenOptions, emit_rust_binary_source, emit_rust_from_source,
};
use qme_core::lang::{
    CheckReport, Item, Program, TypeKind, build_fn_tables, check_program, check_source,
    eval_zero_arg_in_program, fold_comptime_program, parse_program, pretty_print_fn,
};
use qme_harness::acp::{run_acp_stdio_bridge, run_acp_subprocess_probe};
use qme_harness::codegen_cranelift::{
    CraneliftOptions, compile_and_run_cranelift_with_opts, compile_to_native_binary,
    compile_to_object, select_entry_fn, validate_opt_level,
};
use qme_harness::demo::run_demo;
use qme_harness::diagnostics::{render_diagnostics, render_parse_error};
use qme_harness::gate1::run_gate1;
use qme_harness::gate2::run_gate2;
use qme_harness::gate3::{Gate3Options, run_gate3};
use qme_harness::governance::run_governance_checks;
use qme_harness::lsp::run_stdio_lsp;
use qme_harness::mcp::run_mcp_stdio_server;
use qme_harness::playground::{
    CheckOptions, CompileOptions, run_compile_file, run_repl, run_suite,
};
use qme_harness::wasm_bench::{WasmBenchOptions, run_wasm_bench_cli};
use qme_viz::render_qme_report_html;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicU64, Ordering};

static RUN_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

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

fn print_help(bin_name: &str) {
    if bin_name == "qme" {
        println!("Core-QME Systems Language CLI (`qme` {})", env!("CARGO_PKG_VERSION"));
    } else {
        println!(
            "Core-QME Pure-Rust Three-Gate Harness & `.qme` CLI (`{bin_name}` {})",
            env!("CARGO_PKG_VERSION")
        );
    }
    println!("Usage:");
    println!("  {bin_name} check <file.qme> [--erase] [--eval] [--zoom] [--viz-html <out.html>]");
    println!("                                      Parse & type/mode/QTT/SMT check with caret diagnostics");
    println!("  {bin_name} run <file.qme> [--backend eval|cranelift|rust] [--opt-level none|speed|speed_and_size] [--entry <fn>] [--int-width i64|i128] [--overflow trap|wrap] [--mock-externs]");
    println!("                                      Compile or evaluate and execute a `.qme` entrypoint");
    println!("  {bin_name} build <file.qme> [--backend cranelift|rust] [--target native|wasm32] [--no-std] [--export <fn,fn,...>] [--opt-level none|speed|speed_and_size] [--entry <fn>] [-o|--out <bin>] [--emit-rust <out.rs>] [--emit-obj <out.o>] [--int-width i64|i128] [--overflow trap|wrap] [--mock-externs]");
    println!("                                      Build a Grade-0-erased native ELF or wasm32 binary (alias for `compile`)");
    println!("  {bin_name} test [<dir>]             Run `.qme` examples & adversarial soundness suite (alias for `suite`)");
    println!("  {bin_name} viz <file.qme> [-o|--out <out.html>]");
    println!("                                      Render Grade-0 Semantic Zoom & Ownership Mode Graph HTML/SVG snapshot");
    println!("  {bin_name} lsp                      Start Pure-Rust incremental LSP server over stdio (`qme-salsa`)");
    println!("  {bin_name} repl                     Start interactive `.qme` playground REPL");
    println!("  {bin_name} compile <file.qme> ...   Alias for `build` (Rust `-O3` or direct Cranelift x86-64 ELF)");
    println!("  {bin_name} suite [<dir>]            Alias for `test`");
    println!("  {bin_name} demo [--html <path>]     Run live qme-hooks + Core-QME demos & emit HTML/SVG snapshot");
    println!("  {bin_name} check-governance         Validate rules, skills, agents, hooks, MCP, ADRs, & frozen specs/");
    println!("  {bin_name} mcp | mcp-serve          Start Pure-Rust rmcp stdio MCP server (5 Core-QME tools)");
    println!("  {bin_name} acp-bridge [--client <cmd> [args...] [--prompt <text>]]");
    println!("                                      Start standalone ACP JSON-RPC 2.0 stdio bridge or probe an ACP agent");
    println!("  {bin_name} gate1                    Run Gate 1 Pure-Rust soundness property fuzzing & adversarial suite");
    println!("  {bin_name} gate2                    Run Gate 2 Lean 4 build, axiom audit, leanexport, & pinned doppio");
    println!("  {bin_name} gate3 [--record-jsonl <path>] [--label <name>] [--decision KEEP|DISCARD] [--scorecard <path>]");
    println!("                                      Run Gate 3 systems, incremental-latency, & Semantic Zoom benchmarks");
    println!("  {bin_name} wasm-bench [--json]      Run M4 real `wasm32-unknown-unknown` binary size & `0 B` Grade-0 Wasm bench");
}

fn format_zoom_badges(report: &CheckReport) -> String {
    let mut badges: Vec<String> = Vec::new();
    for ve in &report.verified_edges {
        let b = ve.badge().to_string();
        if !badges.contains(&b) {
            badges.push(b);
        }
    }
    for vc in &report.verified_chains {
        let b = format!("chain:{}", vc.composite_badge());
        if !badges.contains(&b) {
            badges.push(b);
        }
    }
    if badges.is_empty() {
        "none".to_string()
    } else {
        badges.join(", ")
    }
}

fn print_debug_zoom(report: &CheckReport) {
    println!("\n--- Inferred Debug Zoom (Obs_0 — AUTO / UNPROVEN) ---");
    for dz in &report.debug_zooms {
        println!("  fn {}  [{}]", dz.fn_name, dz.auto_badge);
        println!(
            "    L0 (Full Impl)    : {} stmt(s), {} loop(s) ({} unbounded), {} Obs_0 probe(s)",
            dz.statement_count, dz.loop_count, dz.unbounded_loop_count, dz.obs_probe_count
        );
        println!(
            "    L1 (Mode/Effects) : unique=[{}] | once=[{}] | regions=[{}] | effects=[{}] | defers=[{}]",
            dz.unique_resources.join(", "),
            dz.once_handles.join(", "),
            dz.local_regions.join(", "),
            dz.effect_ops.join(", "),
            dz.defer_discharges.join(", "),
        );
        println!(
            "    L2 (Caller View)  : public_effects=[{}] | collapsed=[{}] | obligations=[{}]",
            dz.surviving_public_effects.join(", "),
            dz.collapsed_internal_summary.join("; "),
            dz.caller_obligations.join("; "),
        );
    }
    if !report.verified_edges.is_empty() || !report.verified_chains.is_empty() {
        println!(
            "\n--- Opt-In Explicit Semantic Zoom Contracts (Prop_0 — {}) ---",
            qme_core::zoom::ZOOM_CONTRACT_CAVEAT
        );
        for ve in &report.verified_edges {
            println!(
                "  [{} {}] {} ({} <= {})",
                qme_core::zoom::ZOOM_CONTRACT_STATUS,
                ve.badge(),
                ve.edge().name,
                ve.edge().source_layer,
                ve.edge().target_layer
            );
        }
        for vc in &report.verified_chains {
            println!(
                "  [{} CHAIN {}] {} edge(s) (ts_lifts_under_live={})",
                qme_core::zoom::ZOOM_CONTRACT_STATUS,
                vc.composite_badge(),
                vc.edges().len(),
                vc.used_ts_lift_under_live()
            );
        }
    }
}

fn write_viz_html(
    out_path: &Path,
    title: &str,
    source: &str,
    report: &CheckReport,
) -> Result<usize, String> {
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create dir `{}`: {e}", parent.display()))?;
    }
    let html = render_qme_report_html(title, source, report);
    fs::write(out_path, &html)
        .map_err(|e| format!("failed to write `{}`: {e}", out_path.display()))?;
    Ok(html.len())
}

/// Parses and statically checks a `.qme` source string, printing Rust-style caret
/// diagnostics to stderr on any parse or static check error.
fn check_source_with_carets(file_path: &Path, source: &str) -> Result<(Program, CheckReport), ()> {
    let display_path = file_path.display().to_string();
    let program = match parse_program(source) {
        Ok(p) => p,
        Err(err) => {
            eprintln!("{}", render_parse_error(&display_path, source, &err));
            return Err(());
        }
    };
    let report = check_program(&program);
    if !report.is_ok() {
        eprintln!(
            "{}",
            render_diagnostics(&display_path, source, &report.diagnostics)
        );
        return Err(());
    }
    Ok((program, report))
}

fn run_check_cli(file_path: &Path, opts: &CheckOptions) -> Result<bool, String> {
    let source = fs::read_to_string(file_path)
        .map_err(|e| format!("failed to read `{}`: {e}", file_path.display()))?;
    let title = file_path.display().to_string();

    let parsed = match parse_program(&source) {
        Ok(p) => p,
        Err(err) => {
            eprintln!("{}", render_parse_error(&title, &source, &err));
            if let Some(out_path) = &opts.viz_html {
                let report = check_source(&source);
                let bytes = write_viz_html(out_path, &title, &source, &report)?;
                println!(
                    "[VIZ] Wrote deterministic pure-Rust Grade-0 HTML/SVG snapshot ({bytes} bytes) to {}",
                    out_path.display()
                );
            }
            return Ok(false);
        }
    };

    let report = check_program(&parsed);
    if !report.is_ok() {
        eprintln!(
            "{}",
            render_diagnostics(&title, &source, &report.diagnostics)
        );
        if let Some(out_path) = &opts.viz_html {
            let bytes = write_viz_html(out_path, &title, &source, &report)?;
            println!(
                "[VIZ] Wrote deterministic pure-Rust Grade-0 HTML/SVG snapshot ({bytes} bytes) to {}",
                out_path.display()
            );
        }
        return Ok(false);
    }

    let badges = format_zoom_badges(&report);
    println!("=== Core-QME Check: {title} ===");
    println!(
        "[PASS] 0 diagnostics | {} fn(s), {} effect(s), {} SMT discharge(s), {} zoom edge(s), {} zoom chain(s) | zoom badges: {badges}",
        report.functions.len(),
        report.effects.len(),
        report.smt_discharged,
        report.verified_edges.len(),
        report.verified_chains.len(),
    );

    if opts.show_zoom {
        print_debug_zoom(&report);
    }

    if opts.show_erase || opts.run_eval {
        let (orig_fns, erased_fns) = build_fn_tables(&parsed);
        for item in &parsed.items {
            if let Item::Fn(f) = item {
                let erased = &erased_fns[&f.name];
                if opts.show_erase {
                    println!(
                        "\n--- Grade-0 Erased Form `⌊{}⌋_erase` (Obs_0 & Prop_0 -> ()) ---",
                        f.name
                    );
                    println!("{}", pretty_print_fn(erased));
                }
                if opts.run_eval && f.params.is_empty() && f.effects.is_empty() {
                    let v_orig = eval_zero_arg_in_program(f, &orig_fns);
                    let v_erased = eval_zero_arg_in_program(erased, &erased_fns);
                    match (v_orig, v_erased) {
                        (Ok(a), Ok(b)) if a == b => {
                            println!(
                                "[EVAL] {}() == {} | ⌊{}⌋_erase() == {} (ERASURE EQUIVALENCE VERIFIED)",
                                f.name, a, f.name, b
                            );
                        }
                        (a, b) => {
                            println!(
                                "[EVAL ERROR] {}() -> {:?} vs erased -> {:?}",
                                f.name, a, b
                            );
                        }
                    }
                }
            }
        }
    }

    if let Some(out_path) = &opts.viz_html {
        let bytes = write_viz_html(out_path, &title, &source, &report)?;
        println!(
            "[VIZ] Wrote deterministic pure-Rust Grade-0 HTML/SVG snapshot ({bytes} bytes) to {}",
            out_path.display()
        );
    }

    Ok(true)
}

fn run_viz_cli(file_path: &Path, out_path: &Path) -> Result<bool, String> {
    let source = fs::read_to_string(file_path)
        .map_err(|e| format!("failed to read `{}`: {e}", file_path.display()))?;
    let title = file_path.display().to_string();
    let report = check_source(&source);

    if !report.is_ok() {
        eprintln!(
            "{}",
            render_diagnostics(&title, &source, &report.diagnostics)
        );
    }

    let bytes = write_viz_html(out_path, &title, &source, &report)?;
    let badges = format_zoom_badges(&report);
    println!(
        "[VIZ] Wrote Grade-0 Semantic Zoom & Ownership Mode Graph HTML/SVG snapshot ({bytes} bytes) to {}",
        out_path.display()
    );
    println!(
        "  fns={} | effects={} | smt_discharged={} | zoom_edges={} | zoom_badges={} | diagnostics={}",
        report.functions.len(),
        report.effects.len(),
        report.smt_discharged,
        report.verified_edges.len(),
        badges,
        report.diagnostics.len()
    );
    Ok(true)
}

fn run_compile_cranelift_cli(
    file_path: &Path,
    entry: Option<String>,
    opt_level: String,
    emit_obj: Option<PathBuf>,
    out_bin: Option<PathBuf>,
    int_width: IntWidth,
    safety: CompileSafetyFlags,
) -> Result<bool, String> {
    let _ = validate_opt_level(&opt_level)?;
    let source = fs::read_to_string(file_path)
        .map_err(|e| format!("failed to read `{}`: {e}", file_path.display()))?;
    let display_path = file_path.display().to_string();

    let (program, _report) = match check_source_with_carets(file_path, &source) {
        Ok(ok) => ok,
        Err(()) => return Ok(false),
    };
    let folded = fold_comptime_program(&program);
    if !folded.is_ok() {
        eprintln!(
            "{}",
            render_diagnostics(&display_path, &source, &folded.diagnostics)
        );
        return Ok(false);
    }

    println!(
        "=== Core-QME Compile (Cranelift x86-64, opt_level={opt_level}): {} ===",
        file_path.display()
    );

    if let Some(obj_path) = &emit_obj {
        let opts = CraneliftOptions {
            entry: entry.clone(),
            emit_main: false,
            opt_level: opt_level.clone(),
            int_width,
            overflow_trap: safety.overflow() == OverflowMode::Trap,
            ..CraneliftOptions::default()
        };
        let obj = compile_to_object(&source, &opts)?;
        if let Some(parent) = obj_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed creating dir `{}`: {e}", parent.display()))?;
        }
        fs::write(obj_path, &obj.object_bytes)
            .map_err(|e| format!("failed writing `{}`: {e}", obj_path.display()))?;
        println!(
            "[OBJ]  Wrote Grade-0-erased ELF object ({} bytes, {:.2} ms) to {}",
            obj.object_bytes.len(),
            obj.compile_ms,
            obj_path.display()
        );
        println!(
            "  backend=cranelift | opt_level={} | erased_obs_stmts={} | folded_comptime_calls={} | obj_sha256={}",
            opt_level, obj.erased_obs_stmts, obj.folded_comptime_calls, obj.sha256_hex
        );
    }

    if let Some(bin_path) = &out_bin {
        let opts = CraneliftOptions {
            entry: entry.clone(),
            emit_main: true,
            opt_level: opt_level.clone(),
            int_width,
            overflow_trap: safety.overflow() == OverflowMode::Trap,
            ..CraneliftOptions::default()
        };
        let art = compile_to_native_binary(&source, &opts, bin_path)?;
        println!(
            "[BIN]  Compiled native binary directly via Cranelift + cc to {} (entry={}())",
            art.binary_path.display(),
            art.entry_fn
        );
        println!(
            "  backend=cranelift | opt_level={} | obj_bytes={} | erased_obs_stmts={} | folded_comptime_calls={} | obj_sha256={}",
            opt_level,
            art.object_bytes_len,
            art.erased_obs_stmts,
            art.folded_comptime_calls,
            art.object_sha256_hex
        );
        println!(
            "  latency: cranelift_o={:.2} ms | cc_link={:.2} ms | total={:.2} ms",
            art.compile_o_ms, art.link_ms, art.total_ms
        );
    }

    if emit_obj.is_none() && out_bin.is_none() {
        let opts = CraneliftOptions {
            entry,
            emit_main: false,
            opt_level: opt_level.clone(),
            int_width,
            overflow_trap: safety.overflow() == OverflowMode::Trap,
            ..CraneliftOptions::default()
        };
        let obj = compile_to_object(&source, &opts)?;
        println!(
            "[OK]   Compiled Grade-0-erased Cranelift ELF object ({} bytes, {:.2} ms; pass `-o <bin>` or `--emit-obj <out.o>` to write artifacts)",
            obj.object_bytes.len(),
            obj.compile_ms
        );
        println!(
            "  backend=cranelift | opt_level={} | erased_obs_stmts={} | folded_comptime_calls={} | obj_sha256={}",
            opt_level, obj.erased_obs_stmts, obj.folded_comptime_calls, obj.sha256_hex
        );
    }

    Ok(true)
}

fn wrap_rust_module_with_main_quiet(
    rust_source: &str,
    entry_name: &str,
    ret_is_unit: bool,
) -> String {
    let mut crate_attrs = String::new();
    let mut body = String::new();
    let mut in_header = true;
    for line in rust_source.lines() {
        let trimmed = line.trim();
        if in_header && (trimmed.starts_with("#![") || trimmed.is_empty()) {
            crate_attrs.push_str(line);
            crate_attrs.push('\n');
        } else {
            in_header = false;
            body.push_str("    ");
            body.push_str(line);
            body.push('\n');
        }
    }

    let call = if ret_is_unit {
        format!("__qme_entry::{entry_name}();")
    } else {
        format!("println!(\"{{:?}}\", __qme_entry::{entry_name}());")
    };
    format!("{crate_attrs}mod __qme_entry {{\n{body}}}\n\nfn main() {{\n    {call}\n}}\n")
}

/// Compiles a checked `.qme` program to a temporary native Rust binary without printing
/// compiler banners to stdout, preserving clean stdout piping for `qme run --backend rust`.
fn compile_rust_binary_quiet(
    file_path: &Path,
    source: &str,
    program: &Program,
    entry: Option<&str>,
    int_width: IntWidth,
    bin_out: &Path,
    safety: CompileSafetyFlags,
) -> Result<(), String> {
    qme_harness::playground::reject_unlinked_externs_in(program, safety.mock_externs)?;
    let entry_fn = select_entry_fn(program, entry)?;
    let has_qme_main = program
        .items
        .iter()
        .any(|item| matches!(item, Item::Fn(f) if !f.ret_ty.is_view() && f.name == "main"));
    let ret_is_unit = matches!(entry_fn.ret_ty.kind, TypeKind::Unit);
    let codegen_opts = RustCodegenOptions {
        int_width,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: safety.overflow(),
        extern_linkage: Default::default(),
    };

    let bin_emitted = if !has_qme_main {
        let main_body = if ret_is_unit {
            format!("{}();", entry_fn.name)
        } else {
            format!("println!(\"{{:?}}\", {}());", entry_fn.name)
        };
        emit_rust_binary_source(source, &main_body, &codegen_opts)?
    } else if entry_fn.name == "main" && ret_is_unit {
        emit_rust_from_source(source, &codegen_opts)?
    } else {
        let mut emitted = emit_rust_from_source(source, &codegen_opts)?;
        emitted.rust_source =
            wrap_rust_module_with_main_quiet(&emitted.rust_source, &entry_fn.name, ret_is_unit);
        emitted
    };

    let seq = RUN_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let stem = file_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("qme_bin");
    let tmp_rs = std::env::temp_dir().join(format!("qme_rust_run_{stem}_{pid}_{seq}.rs"));
    fs::write(&tmp_rs, &bin_emitted.rust_source)
        .map_err(|e| format!("failed to write temp Rust `{}`: {e}", tmp_rs.display()))?;

    let output = Command::new("rustc")
        .arg("-C")
        .arg("opt-level=3")
        .arg("-C")
        .arg("target-cpu=native")
        .arg("--edition=2024")
        .arg("-o")
        .arg(bin_out)
        .arg(&tmp_rs)
        .output();
    let _ = fs::remove_file(&tmp_rs);

    let output = output.map_err(|e| format!("failed to spawn `rustc`: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "rustc failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(())
}

fn run_qme_file_cli(
    file_path: &Path,
    backend: &str,
    entry: Option<String>,
    int_width: IntWidth,
    opt_level: String,
    safety: CompileSafetyFlags,
) -> Result<ExitCode, String> {
    let source = fs::read_to_string(file_path)
        .map_err(|e| format!("failed to read `{}`: {e}", file_path.display()))?;
    let display_path = file_path.display().to_string();

    if !matches!(backend, "eval" | "cranelift" | "rust") {
        return Err(format!(
            "unsupported `--backend` value `{backend}` for `run` (expected `eval`, `cranelift`, or `rust`)"
        ));
    }

    let (program, _report) = match check_source_with_carets(file_path, &source) {
        Ok(ok) => ok,
        Err(()) => return Ok(ExitCode::FAILURE),
    };
    let folded = fold_comptime_program(&program);
    if !folded.is_ok() {
        eprintln!(
            "{}",
            render_diagnostics(&display_path, &source, &folded.diagnostics)
        );
        return Ok(ExitCode::FAILURE);
    }

    match backend {
        "eval" => {
            let entry_fn = select_entry_fn(&folded.program, entry.as_deref())?;
            let (_orig_fns, erased_fns) = build_fn_tables(&folded.program);
            let erased_entry = erased_fns
                .get(&entry_fn.name)
                .ok_or_else(|| format!("missing erased entry `{}`", entry_fn.name))?;
            let val = eval_zero_arg_in_program(erased_entry, &erased_fns)
                .map_err(|e| format!("eval error: {e}"))?;
            println!("{val}");
            Ok(ExitCode::SUCCESS)
        }
        "cranelift" => {
            let _ = validate_opt_level(&opt_level)?;
            let opts = CraneliftOptions {
                entry,
                opt_level,
                int_width,
                overflow_trap: safety.overflow() == OverflowMode::Trap,
            ..CraneliftOptions::default()
            };
            let res = compile_and_run_cranelift_with_opts(&source, &opts, &[])?;
            if !res.stdout.is_empty() {
                print!("{}", res.stdout);
            }
            if !res.stderr.is_empty() {
                eprint!("{}", res.stderr);
            }
            if res.exit_code == 0 {
                Ok(ExitCode::SUCCESS)
            } else {
                Ok(ExitCode::from(res.exit_code as u8))
            }
        }
        "rust" => {
            let pid = std::process::id();
            let seq = RUN_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let tmp_bin = std::env::temp_dir().join(format!("qme_rust_run_{pid}_{seq}"));
            compile_rust_binary_quiet(
                file_path,
                &source,
                &folded.program,
                entry.as_deref(),
                int_width,
                &tmp_bin,
                safety,
            )?;
            let out = Command::new(&tmp_bin).output();
            let _ = fs::remove_file(&tmp_bin);
            let out = out.map_err(|e| format!("failed executing compiled Rust binary: {e}"))?;
            if !out.stdout.is_empty() {
                print!("{}", String::from_utf8_lossy(&out.stdout));
            }
            if !out.stderr.is_empty() {
                eprint!("{}", String::from_utf8_lossy(&out.stderr));
            }
            if out.status.success() {
                Ok(ExitCode::SUCCESS)
            } else {
                Ok(ExitCode::from(out.status.code().unwrap_or(1) as u8))
            }
        }
        _ => unreachable!(),
    }
}

/// Safety-relevant flags of the compiling subcommands (`run`, `build`, `compile`).
#[derive(Debug, Clone, Copy, Default)]
struct CompileSafetyFlags {
    overflow: Option<OverflowMode>,
    mock_externs: bool,
}

impl CompileSafetyFlags {
    /// Consumes `--overflow trap|wrap` or `--mock-externs` at `args[i]`, returning how many
    /// arguments were taken (`0` if `args[i]` is neither). Repeating `--overflow` is an error.
    fn take(&mut self, bin_name: &str, args: &[String], i: usize) -> Result<usize, String> {
        match args[i].as_str() {
            "--mock-externs" => {
                self.mock_externs = true;
                Ok(1)
            }
            "--overflow" => {
                let value = args
                    .get(i + 1)
                    .ok_or_else(|| "`--overflow` requires `trap` or `wrap`".to_string())?;
                let mode = OverflowMode::parse(value)?;
                if self.overflow.is_some() {
                    return Err("`--overflow` given more than once".to_string());
                }
                if mode == OverflowMode::Wrap {
                    eprintln!(
                        "{bin_name} warning: `--overflow wrap` disables integer overflow traps; SMT-discharged `proof`/refinement facts are NOT guaranteed to hold in this binary (ADR-030)"
                    );
                }
                self.overflow = Some(mode);
                Ok(2)
            }
            _ => Ok(0),
        }
    }

    fn overflow(self) -> OverflowMode {
        self.overflow.unwrap_or_default()
    }
}

/// Returns the value following the flag at `args[i]`, or prints `requirement` as a CLI error.
fn flag_value<'a>(
    bin_name: &str,
    args: &'a [String],
    i: usize,
    requirement: &str,
) -> Option<&'a String> {
    let value = args.get(i + 1);
    if value.is_none() {
        eprintln!("{bin_name} error: {requirement}");
    }
    value
}

/// Shared CLI dispatch entrypoint invoked by both `qme` and `qme-harness`.
pub fn run_cli(bin_name: &str) -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_help(bin_name);
        return ExitCode::SUCCESS;
    }
    if matches!(args[0].as_str(), "-V" | "--version") {
        println!("{bin_name} {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }

    let repo_root = find_repo_root();

    match args[0].as_str() {
        "check" => {
            let mut file_path: Option<PathBuf> = None;
            let mut opts = CheckOptions::default();
            let mut i = 1usize;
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
                        let Some(out) =
                            flag_value(bin_name, &args, i, "`--viz-html` requires an output path")
                        else {
                            return ExitCode::FAILURE;
                        };
                        opts.viz_html = Some(PathBuf::from(out));
                        i += 2;
                    }
                    other if other.starts_with('-') => {
                        eprintln!("{bin_name} error: unknown flag `{other}` for `check`");
                        return ExitCode::FAILURE;
                    }
                    pos => {
                        if file_path.is_some() {
                            eprintln!(
                                "{bin_name} error: unexpected extra argument `{pos}` for `check`"
                            );
                            return ExitCode::FAILURE;
                        }
                        file_path = Some(PathBuf::from(pos));
                        i += 1;
                    }
                }
            }
            let Some(file_path) = file_path else {
                eprintln!("{bin_name} error: `check` requires a `.qme` file path");
                return ExitCode::FAILURE;
            };
            match run_check_cli(&file_path, &opts) {
                Ok(true) => ExitCode::SUCCESS,
                Ok(false) => ExitCode::FAILURE,
                Err(err) => {
                    eprintln!("{bin_name} check error: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "viz" => {
            let mut file_path: Option<PathBuf> = None;
            let mut out_path: Option<PathBuf> = None;
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "-o" | "--out" => {
                        let Some(out) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`-o`/`--out` requires an output `.html` path",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        out_path = Some(PathBuf::from(out));
                        i += 2;
                    }
                    other if other.starts_with('-') => {
                        eprintln!("{bin_name} error: unknown flag `{other}` for `viz`");
                        return ExitCode::FAILURE;
                    }
                    pos => {
                        if file_path.is_some() {
                            eprintln!(
                                "{bin_name} error: unexpected extra argument `{pos}` for `viz`"
                            );
                            return ExitCode::FAILURE;
                        }
                        file_path = Some(PathBuf::from(pos));
                        i += 1;
                    }
                }
            }
            let Some(file_path) = file_path else {
                eprintln!("{bin_name} error: `viz` requires a `.qme` file path");
                return ExitCode::FAILURE;
            };
            let target_out = out_path.unwrap_or_else(|| {
                let stem = file_path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("qme");
                repo_root.join("target").join(format!("{stem}_viz.html"))
            });
            match run_viz_cli(&file_path, &target_out) {
                Ok(true) => ExitCode::SUCCESS,
                Ok(false) => ExitCode::FAILURE,
                Err(err) => {
                    eprintln!("{bin_name} viz error: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "build" | "compile" => {
            let subcmd = args[0].as_str();
            let mut file_path: Option<PathBuf> = None;
            let mut backend = "rust".to_string();
            let mut opt_level = "speed".to_string();
            let mut emit_obj: Option<PathBuf> = None;
            let mut opts = CompileOptions::default();
            let mut safety = CompileSafetyFlags::default();
            let mut i = 1usize;
            while i < args.len() {
                match safety.take(bin_name, &args, i) {
                    Ok(0) => {}
                    Ok(n) => {
                        i += n;
                        continue;
                    }
                    Err(err) => {
                        eprintln!("{bin_name} error: {err}");
                        return ExitCode::FAILURE;
                    }
                }
                match args[i].as_str() {
                    "--backend" => {
                        let Some(b) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--backend` requires `rust` or `cranelift`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        if b != "rust" && b != "cranelift" {
                            eprintln!(
                                "{bin_name} error: unsupported `--backend` value `{b}` (expected `rust` or `cranelift`)"
                            );
                            return ExitCode::FAILURE;
                        }
                        backend = b.clone();
                        i += 2;
                    }
                    "--opt-level" => {
                        let Some(level) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--opt-level` requires `none`, `speed`, or `speed_and_size`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        if let Err(err) = validate_opt_level(level) {
                            eprintln!("{bin_name} error: {err}");
                            return ExitCode::FAILURE;
                        }
                        opt_level = level.clone();
                        i += 2;
                    }
                    "--emit-rust" => {
                        let Some(out) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--emit-rust` requires an output `.rs` path",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        opts.emit_rust = Some(PathBuf::from(out));
                        i += 2;
                    }
                    "--emit-obj" => {
                        let Some(out) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--emit-obj` requires an output `.o` path",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        emit_obj = Some(PathBuf::from(out));
                        i += 2;
                    }
                    "--out" | "-o" => {
                        let Some(out) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`-o`/`--out` requires an output binary path",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        opts.out_bin = Some(PathBuf::from(out));
                        i += 2;
                    }
                    "--int-width" => {
                        let Some(width) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--int-width` requires `i64` or `i128`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        opts.int_width = match width.as_str() {
                            "i64" => IntWidth::I64,
                            "i128" => IntWidth::I128,
                            other => {
                                eprintln!(
                                    "{bin_name} error: unsupported `--int-width` value `{other}` (expected `i64` or `i128`)"
                                );
                                return ExitCode::FAILURE;
                            }
                        };
                        i += 2;
                    }
                    "--entry" => {
                        let Some(fn_name) =
                            flag_value(bin_name, &args, i, "`--entry` requires a function name")
                        else {
                            return ExitCode::FAILURE;
                        };
                        opts.entry = Some(fn_name.clone());
                        i += 2;
                    }
                    "--no-std" => {
                        opts.no_std = true;
                        i += 1;
                    }
                    "--export" => {
                        let Some(list) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--export` requires a comma-separated list of function names",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        opts.exports
                            .extend(list.split(',').filter(|n| !n.is_empty()).map(str::to_string));
                        i += 2;
                    }
                    "--target" => {
                        let Some(target) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--target` requires `native` or `wasm32`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        match target.as_str() {
                            "native" => opts.target_wasm32 = false,
                            "wasm32" | "wasm32-unknown-unknown" => opts.target_wasm32 = true,
                            other => {
                                eprintln!(
                                    "{bin_name} error: unsupported `--target` value `{other}` (expected `native` or `wasm32`)"
                                );
                                return ExitCode::FAILURE;
                            }
                        }
                        i += 2;
                    }
                    other if other.starts_with('-') => {
                        eprintln!("{bin_name} error: unknown flag `{other}` for `{subcmd}`");
                        return ExitCode::FAILURE;
                    }
                    pos => {
                        if file_path.is_some() {
                            eprintln!(
                                "{bin_name} error: unexpected extra argument `{pos}` for `{subcmd}`"
                            );
                            return ExitCode::FAILURE;
                        }
                        file_path = Some(PathBuf::from(pos));
                        i += 1;
                    }
                }
            }
            let Some(file_path) = file_path else {
                eprintln!("{bin_name} error: `{subcmd}` requires a `.qme` file path");
                return ExitCode::FAILURE;
            };
            if backend == "cranelift" {
                if opts.emit_rust.is_some() || opts.no_std || opts.target_wasm32 {
                    eprintln!(
                        "{bin_name} error: `--emit-rust`, `--no-std`, and `--target wasm32` are only valid with `--backend rust`"
                    );
                    return ExitCode::FAILURE;
                }
                match run_compile_cranelift_cli(
                    &file_path,
                    opts.entry,
                    opt_level,
                    emit_obj,
                    opts.out_bin,
                    opts.int_width,
                    safety,
                ) {
                    Ok(true) => ExitCode::SUCCESS,
                    Ok(false) => ExitCode::FAILURE,
                    Err(err) => {
                        eprintln!("{bin_name} {subcmd} (cranelift) error: {err}");
                        ExitCode::FAILURE
                    }
                }
            } else {
                if emit_obj.is_some() {
                    eprintln!(
                        "{bin_name} error: `--emit-obj` is only valid with `--backend cranelift`"
                    );
                    return ExitCode::FAILURE;
                }
                let source = match fs::read_to_string(&file_path) {
                    Ok(s) => s,
                    Err(err) => {
                        eprintln!(
                            "{bin_name} {subcmd} error: failed to read `{}`: {err}",
                            file_path.display()
                        );
                        return ExitCode::FAILURE;
                    }
                };
                let (program, _report) = match check_source_with_carets(&file_path, &source) {
                    Ok(ok) => ok,
                    Err(()) => return ExitCode::FAILURE,
                };
                let folded = fold_comptime_program(&program);
                if !folded.is_ok() {
                    eprintln!(
                        "{}",
                        render_diagnostics(
                            &file_path.display().to_string(),
                            &source,
                            &folded.diagnostics
                        )
                    );
                    return ExitCode::FAILURE;
                }
                opts.overflow = safety.overflow();
                opts.mock_externs = safety.mock_externs;
                match run_compile_file(&file_path, &opts) {
                    Ok(true) => ExitCode::SUCCESS,
                    Ok(false) => ExitCode::FAILURE,
                    Err(err) => {
                        eprintln!("{bin_name} {subcmd} error: {err}");
                        ExitCode::FAILURE
                    }
                }
            }
        }
        "run" => {
            let mut file_path: Option<PathBuf> = None;
            let mut backend = "eval".to_string();
            let mut opt_level = "speed".to_string();
            let mut entry: Option<String> = None;
            let mut int_width = IntWidth::I64;
            let mut safety = CompileSafetyFlags::default();
            let mut i = 1usize;
            while i < args.len() {
                match safety.take(bin_name, &args, i) {
                    Ok(0) => {}
                    Ok(n) => {
                        i += n;
                        continue;
                    }
                    Err(err) => {
                        eprintln!("{bin_name} error: {err}");
                        return ExitCode::FAILURE;
                    }
                }
                match args[i].as_str() {
                    "--backend" => {
                        let Some(b) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--backend` requires `eval`, `cranelift`, or `rust`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        backend = b.clone();
                        i += 2;
                    }
                    "--opt-level" => {
                        let Some(level) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--opt-level` requires `none`, `speed`, or `speed_and_size`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        if let Err(err) = validate_opt_level(level) {
                            eprintln!("{bin_name} error: {err}");
                            return ExitCode::FAILURE;
                        }
                        opt_level = level.clone();
                        i += 2;
                    }
                    "--entry" => {
                        let Some(fn_name) =
                            flag_value(bin_name, &args, i, "`--entry` requires a function name")
                        else {
                            return ExitCode::FAILURE;
                        };
                        entry = Some(fn_name.clone());
                        i += 2;
                    }
                    "--int-width" => {
                        let Some(width) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--int-width` requires `i64` or `i128`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        int_width = match width.as_str() {
                            "i64" => IntWidth::I64,
                            "i128" => IntWidth::I128,
                            other => {
                                eprintln!(
                                    "{bin_name} error: unsupported `--int-width` value `{other}` (expected `i64` or `i128`)"
                                );
                                return ExitCode::FAILURE;
                            }
                        };
                        i += 2;
                    }
                    other if other.starts_with('-') => {
                        eprintln!("{bin_name} error: unknown flag `{other}` for `run`");
                        return ExitCode::FAILURE;
                    }
                    pos => {
                        if file_path.is_some() {
                            eprintln!(
                                "{bin_name} error: unexpected extra argument `{pos}` for `run`"
                            );
                            return ExitCode::FAILURE;
                        }
                        file_path = Some(PathBuf::from(pos));
                        i += 1;
                    }
                }
            }
            let Some(file_path) = file_path else {
                eprintln!("{bin_name} error: `run` requires a `.qme` file path");
                return ExitCode::FAILURE;
            };
            match run_qme_file_cli(&file_path, &backend, entry, int_width, opt_level, safety) {
                Ok(code) => code,
                Err(err) => {
                    eprintln!("{bin_name} run error: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "repl" => match run_repl() {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("{bin_name} repl error: {err}");
                ExitCode::FAILURE
            }
        },
        "test" | "suite" => {
            let subcmd = args[0].as_str();
            let dir = args
                .get(1)
                .map_or_else(|| repo_root.join("examples"), PathBuf::from);
            match run_suite(&dir) {
                Ok(true) => ExitCode::SUCCESS,
                Ok(false) => ExitCode::FAILURE,
                Err(err) => {
                    eprintln!("{bin_name} {subcmd} error: {err}");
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
                    eprintln!("{bin_name} error: `--html` requires a file path argument");
                    return ExitCode::FAILURE;
                }
                eprintln!("{bin_name} error: unknown argument `{}` for `demo`", args[i]);
                return ExitCode::FAILURE;
            }
            match run_demo(&repo_root, &html_path) {
                Ok(()) => ExitCode::SUCCESS,
                Err(err) => {
                    eprintln!("{bin_name} demo FAILED: {err}");
                    ExitCode::FAILURE
                }
            }
        }
        "lsp" => match run_stdio_lsp() {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("{bin_name} lsp FAILED: {err}");
                ExitCode::FAILURE
            }
        },
        "mcp" | "mcp-serve" => match run_mcp_stdio_server(repo_root) {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("{bin_name} mcp-serve FAILED: {err}");
                ExitCode::FAILURE
            }
        },
        "acp-bridge" => {
            if args.len() == 1 {
                match run_acp_stdio_bridge(repo_root) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(err) => {
                        eprintln!("{bin_name} acp-bridge FAILED: {err}");
                        ExitCode::FAILURE
                    }
                }
            } else if args.get(1).map(String::as_str) == Some("--client") {
                let Some(program) = args.get(2) else {
                    eprintln!("{bin_name} error: `acp-bridge --client` requires a program name (e.g. `agy`)");
                    return ExitCode::FAILURE;
                };
                let mut client_args = Vec::new();
                let mut prompt_text = None;
                let mut i = 3usize;
                while i < args.len() {
                    if args[i] == "--prompt" {
                        let Some(text) = flag_value(bin_name, &args, i, "`--prompt` requires text")
                        else {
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
                        eprintln!("{bin_name} acp-bridge --client FAILED: {err}");
                        ExitCode::FAILURE
                    }
                }
            } else {
                eprintln!("{bin_name} error: unknown arguments `{:?}` for `acp-bridge`", &args[1..]);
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
                        let Some(path) =
                            flag_value(bin_name, &args, i, "`--record-jsonl` requires a file path")
                        else {
                            return ExitCode::FAILURE;
                        };
                        opts.record_jsonl = Some(PathBuf::from(path));
                        i += 2;
                    }
                    "--label" => {
                        let Some(label) =
                            flag_value(bin_name, &args, i, "`--label` requires a run label")
                        else {
                            return ExitCode::FAILURE;
                        };
                        opts.label = Some(label.clone());
                        i += 2;
                    }
                    "--decision" => {
                        let Some(dec) = flag_value(
                            bin_name,
                            &args,
                            i,
                            "`--decision` requires `KEEP` or `DISCARD`",
                        ) else {
                            return ExitCode::FAILURE;
                        };
                        if dec != "KEEP" && dec != "DISCARD" {
                            eprintln!(
                                "{bin_name} error: unsupported `--decision` value `{dec}` (expected `KEEP` or `DISCARD`)"
                            );
                            return ExitCode::FAILURE;
                        }
                        opts.decision = Some(dec.clone());
                        i += 2;
                    }
                    "--scorecard" => {
                        let Some(path) =
                            flag_value(bin_name, &args, i, "`--scorecard` requires a file path")
                        else {
                            return ExitCode::FAILURE;
                        };
                        opts.scorecard = Some(PathBuf::from(path));
                        i += 2;
                    }
                    other => {
                        eprintln!("{bin_name} error: unknown flag `{other}` for `gate3`");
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
                    eprintln!("{bin_name} export-challenge FAILED: {err}");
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
                        eprintln!("{bin_name} error: unknown flag `{other}` for `wasm-bench`");
                        return ExitCode::FAILURE;
                    }
                }
            }
            ExitCode::from(run_wasm_bench_cli(&repo_root, &opts))
        }
        other => {
            eprintln!("{bin_name} error: unknown subcommand `{other}`");
            print_help(bin_name);
            ExitCode::FAILURE
        }
    }
}

#[allow(dead_code)]
fn main() -> ExitCode {
    run_cli("qme-harness")
}
