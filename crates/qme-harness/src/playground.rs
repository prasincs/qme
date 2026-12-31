//! M0.5 / M2.5 `.qme` Parser/Typecheck/Compile CLI Playground, Interactive REPL, & Adversarial Suite Runner.
//!
//! Subcommands:
//! - `qme-harness check <file.qme> [--erase] [--eval] [--zoom] [--viz-html <out.html>]`
//! - `qme-harness compile <file.qme> [--emit-rust <out.rs>] [--out <bin>] [--int-width i64|i128] [--entry <fn_name>]`
//! - `qme-harness repl`
//! - `qme-harness suite [<dir>]`

use qme_core::codegen_rust::{
    IntWidth, RustCodegenOptions, emit_rust_binary_source, emit_rust_from_source,
    emit_rust_no_std_from_source, emit_wasm_no_std_crate,
};
use qme_core::lang::{
    CheckReport, FnDecl, Item, TypeKind, build_fn_tables, check_program, check_source,
    erase_fn_grade0, eval_zero_arg_in_program, parse_program, pretty_print_fn,
};
use qme_viz::render_qme_report_html;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static COMPILE_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Options for `qme-harness check`.
#[derive(Debug, Default)]
pub struct CheckOptions {
    pub show_erase: bool,
    pub run_eval: bool,
    pub show_zoom: bool,
    pub viz_html: Option<PathBuf>,
}

/// Options for `qme-harness compile` / `qme build`.
#[derive(Debug, Clone)]
pub struct CompileOptions {
    pub emit_rust: Option<PathBuf>,
    pub out_bin: Option<PathBuf>,
    pub int_width: IntWidth,
    pub entry: Option<String>,
    pub no_std: bool,
    pub target_wasm32: bool,
    /// Integer overflow behaviour of compiled code (`--overflow trap|wrap`, default `trap`).
    pub overflow: qme_core::codegen_rust::OverflowMode,
    /// Allow compiling `extern fn` declarations to recording test doubles (`--mock-externs`).
    pub mock_externs: bool,
    /// `wasm32` host interface: functions to export under their own names (`--export a,b`).
    /// When non-empty, `extern fn` declarations become validated host imports.
    pub exports: Vec<String>,
}

/// Assembles the complete crate source of a host-driven `wasm32` module: the checked,
/// Grade-0-erased user module (under `#[forbid(unsafe_code)]`, with `extern fn` lowered to
/// host imports) plus the validated boundary glue for `opts.exports`.
pub fn wasm_host_crate_source(source: &str, opts: &CompileOptions) -> Result<String, String> {
    use qme_core::codegen_rust::ExternLinkage;
    use qme_core::runtime_tcb::wasm_host::{HostGlueOptions, emit_host_glue};

    let codegen_opts = RustCodegenOptions {
        int_width: opts.int_width,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: opts.overflow,
        extern_linkage: ExternLinkage::HostImport,
    };
    let emitted = if opts.no_std {
        emit_rust_no_std_from_source(source, &codegen_opts)?
    } else {
        emit_rust_from_source(source, &codegen_opts)?
    };
    let program =
        parse_program(source).map_err(|e| format!("parse error at {}: {}", e.span, e.message))?;
    let glue = emit_host_glue(
        &program,
        &HostGlueOptions {
            int_width: opts.int_width,
            exports: opts.exports.clone(),
            user_module: "__qme_mod".to_string(),
            import_module: "env".to_string(),
        },
    )?;
    if opts.no_std {
        return Ok(emit_wasm_no_std_crate(&[("__qme_mod", emitted.rust_source.as_str())], &glue));
    }
    let mut s = String::from(
        "#![allow(dead_code, unused_variables, unused_parens, unused_mut, unreachable_code, non_camel_case_types, clippy::all)]\n#[forbid(unsafe_code)]\npub mod __qme_mod {\n",
    );
    for line in emitted.rust_source.lines() {
        let t = line.trim();
        if t == "#![forbid(unsafe_code)]" || t.starts_with("#![allow(") {
            continue;
        }
        s.push_str("    ");
        s.push_str(line);
        s.push('\n');
    }
    s.push_str("}\n\n");
    s.push_str(&glue);
    Ok(s)
}

/// Compiles a complete crate source to a size-optimized `wasm32-unknown-unknown` cdylib.
fn compile_wasm_cdylib(crate_src: &str, bin_out: &Path, stem: &str) -> Result<(), String> {
    ensure_parent_dir(bin_out)?;
    let seq = COMPILE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp_rs = std::env::temp_dir().join(format!("qme_wasm_compile_{stem}_{pid}_{seq}.rs"));
    fs::write(&tmp_rs, crate_src)
        .map_err(|e| format!("failed to write temp Wasm Rust `{}`: {e}", tmp_rs.display()))?;
    let output = Command::new("rustc")
        .args([
            "--target=wasm32-unknown-unknown",
            "--crate-type=cdylib",
            "-C",
            "opt-level=z",
            "-C",
            "lto=fat",
            "-C",
            "panic=abort",
            "-C",
            "strip=symbols",
            "--edition=2024",
        ])
        .arg("-o")
        .arg(bin_out)
        .arg(&tmp_rs)
        .output();
    let _ = fs::remove_file(&tmp_rs);
    let output = output.map_err(|e| format!("failed to spawn `rustc` for wasm32: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "rustc wasm32 failed (exit {:?}):\nstdout:\n{}\nstderr:\n{}",
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(())
}

/// `extern fn` has no real linkage yet: the Rust backend lowers it to a recording test double
/// whose `Bool` result is guessed from the function's *name* (so `verify_signature` answers
/// `true`). Compiling that into a user-facing binary must be an explicit choice.
pub fn reject_unlinked_externs(source: &str, mock_externs: bool) -> Result<(), String> {
    match qme_core::lang::parse_program(source) {
        Ok(program) => reject_unlinked_externs_in(&program, mock_externs),
        Err(_) => Ok(()), // parse errors are reported by the normal check path
    }
}

/// [`reject_unlinked_externs`] for an already-parsed program.
pub fn reject_unlinked_externs_in(
    program: &qme_core::lang::ast::Program,
    mock_externs: bool,
) -> Result<(), String> {
    if mock_externs {
        return Ok(());
    }
    let names: Vec<&str> = program
        .items
        .iter()
        .filter_map(|item| match item {
            qme_core::lang::ast::Item::ExternFn(ef) => Some(ef.name.as_str()),
            _ => None,
        })
        .collect();
    if names.is_empty() {
        return Ok(());
    }
    Err(format!(
        "E-Extern-Unlinked: `extern fn` {} has no host implementation; the compiled backend would substitute a test double that returns a default value (`Bool` results default to `true` unless the name contains `fail`/`err`/`cancel`/`abort`). Pass `--mock-externs` to compile with test doubles anyway",
        names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
    ))
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            emit_rust: None,
            out_bin: None,
            int_width: IntWidth::I64,
            entry: None,
            no_std: false,
            target_wasm32: false,
            overflow: qme_core::codegen_rust::OverflowMode::Trap,
            mock_externs: false,
            exports: Vec::new(),
        }
    }
}

/// Checks a `.qme` file, prints diagnostics / optional Grade-0 erasure, pure eval,
/// Inferred Debug Zoom, and exports HTML/SVG report if requested.
pub fn run_check_file(path: &Path, opts: &CheckOptions) -> Result<bool, String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    let title = path.display().to_string();

    let parsed = match parse_program(&source) {
        Ok(p) => p,
        Err(err) => {
            println!("=== Core-QME Check: {title} ===");
            println!("[FAIL] [E-Parse] {err}");
            return Ok(false);
        }
    };

    let report = check_program(&parsed);
    println!("=== Core-QME Check: {title} ===");
    if report.is_ok() {
        println!(
            "[PASS] 0 diagnostics | {} effect(s), {} fn(s), {} verified zoom edge(s), {} verified chain(s)",
            report.effects.len(),
            report.functions.len(),
            report.verified_edges.len(),
            report.verified_chains.len()
        );
    } else {
        println!("[FAIL] {} diagnostic(s):", report.diagnostics.len());
        for d in &report.diagnostics {
            println!("  {d}");
        }
    }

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
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
        }
        let html = render_qme_report_html(&title, &source, &report);
        fs::write(out_path, &html)
            .map_err(|e| format!("failed to write {}: {e}", out_path.display()))?;
        println!(
            "[VIZ] Wrote deterministic pure-Rust Grade-0 HTML/SVG snapshot ({} bytes) to {}",
            html.len(),
            out_path.display()
        );
    }

    Ok(report.is_ok())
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

/// Runs all `.qme` files recursively under `root_dir`, verifying must-pass examples
/// and `// expect-error: CODE` adversarial counterexamples.
pub fn run_suite(root_dir: &Path) -> Result<bool, String> {
    let mut files = Vec::new();
    collect_qme_files(root_dir, &mut files)?;
    files.sort();
    if files.is_empty() {
        return Err(format!("no `.qme` files found under {}", root_dir.display()));
    }

    println!("========================================================================");
    println!("  Core-QME M0.5 `.qme` Examples & Adversarial Soundness Suite");
    println!("  Directory: {}", root_dir.display());
    println!("========================================================================");

    let mut passed = 0usize;
    let mut failed = 0usize;

    for file in &files {
        let rel = file.strip_prefix(root_dir).unwrap_or(file).display().to_string();
        let src = fs::read_to_string(file)
            .map_err(|e| format!("failed reading {}: {e}", file.display()))?;
        let report = check_source(&src);

        if report.expected_errors.is_empty() {
            if report.is_ok() {
                passed += 1;
                println!(
                    "  [PASS  must-pass ] {:<44} ({} fn, {} zoom)",
                    rel,
                    report.functions.len(),
                    report.verified_edges.len()
                );
            } else {
                failed += 1;
                println!("  [FAIL  must-pass ] {rel}");
                for d in &report.diagnostics {
                    println!("      unexpected: {d}");
                }
            }
        } else {
            let mut missing = Vec::new();
            for expected in &report.expected_errors {
                let matched = report
                    .diagnostics
                    .iter()
                    .any(|d| d.code == *expected || d.message.contains(expected.as_str()));
                if !matched {
                    missing.push(expected.clone());
                }
            }
            if missing.is_empty() {
                passed += 1;
                println!(
                    "  [PASS  must-fail ] {:<44} (caught: {})",
                    rel,
                    report.expected_errors.join(", ")
                );
            } else {
                failed += 1;
                println!(
                    "  [FAIL  must-fail ] {rel} — missing expected error(s): {}",
                    missing.join(", ")
                );
                for d in &report.diagnostics {
                    println!("      actual: {d}");
                }
            }
        }
    }

    println!("------------------------------------------------------------------------");
    println!(
        "Suite Result: {passed}/{} passed, {failed} failed.",
        passed + failed
    );
    Ok(failed == 0)
}

fn collect_qme_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory `{}`: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            collect_qme_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("qme") {
            out.push(path);
        }
    }
    Ok(())
}

/// Runs an interactive `.qme` playground REPL on stdin/stdout.
pub fn run_repl() -> Result<(), String> {
    println!("Core-QME M0.5 Interactive Playground REPL (Rust + Sub-DSLs)");
    println!("Type `.qme` declarations, then run `:check`, `:zoom`, `:erase`, `:eval`, `:viz <path>`, `:clear`, or `:quit`.");
    println!("Single-line snippets are buffered until you run a command (or enter an empty line to auto-check).");

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    let mut buffer = String::new();

    loop {
        if buffer.is_empty() {
            print!("qme> ");
        } else {
            print!("...> ");
        }
        stdout.flush().map_err(|e| e.to_string())?;

        let mut line = String::new();
        let n = stdin
            .lock()
            .read_line(&mut line)
            .map_err(|e| format!("stdin read error: {e}"))?;
        if n == 0 {
            break;
        }
        let trimmed = line.trim();

        match trimmed {
            ":quit" | ":q" | ":exit" => break,
            ":help" | ":h" => {
                println!("Commands:");
                println!("  :check       Check buffered .qme source");
                println!("  :zoom        Check + show Inferred Obs_0 Debug Zoom & verified zoom edges");
                println!("  :erase       Show Grade-0 erased functions `⌊M⌋_erase`");
                println!("  :eval        Evaluate pure 0-arg functions before & after Grade-0 erasure");
                println!("  :viz <path>  Export standalone HTML/SVG report to <path>");
                println!("  :clear       Clear input buffer");
                println!("  :quit        Exit REPL");
            }
            ":clear" => {
                buffer.clear();
                println!("Buffer cleared.");
            }
            ":check" | "" => {
                if !buffer.trim().is_empty() {
                    let report = check_source(&buffer);
                    if report.is_ok() {
                        println!(
                            "[PASS] 0 diagnostics ({} fn, {} zoom)",
                            report.functions.len(),
                            report.verified_edges.len()
                        );
                    } else {
                        for d in &report.diagnostics {
                            println!("  {d}");
                        }
                    }
                }
            }
            ":zoom" => {
                let report = check_source(&buffer);
                print_debug_zoom(&report);
            }
            ":erase" => match parse_program(&buffer) {
                Ok(p) => {
                    for item in &p.items {
                        if let Item::Fn(f) = item {
                            println!("{}", pretty_print_fn(&erase_fn_grade0(f)));
                        }
                    }
                }
                Err(e) => println!("[E-Parse] {e}"),
            },
            ":eval" => match parse_program(&buffer) {
                Ok(p) => {
                    let (orig_fns, erased_fns) = build_fn_tables(&p);
                    for item in &p.items {
                        if let Item::Fn(f) = item {
                            let erased = &erased_fns[&f.name];
                            println!(
                                "{}() => {:?} | erased => {:?}",
                                f.name,
                                eval_zero_arg_in_program(f, &orig_fns),
                                eval_zero_arg_in_program(erased, &erased_fns)
                            );
                        }
                    }
                }
                Err(e) => println!("[E-Parse] {e}"),
            },
            cmd if cmd.starts_with(":viz ") => {
                let out_path = PathBuf::from(cmd.trim_start_matches(":viz ").trim());
                let report = check_source(&buffer);
                let html = render_qme_report_html("repl_session.qme", &buffer, &report);
                fs::write(&out_path, &html)
                    .map_err(|e| format!("failed to write {}: {e}", out_path.display()))?;
                println!("Wrote {} bytes to {}", html.len(), out_path.display());
            }
            _ => {
                buffer.push_str(&line);
            }
        }
    }

    Ok(())
}

/// Compiles a `.qme` file via Core-QME's Grade-0-erased native Rust backend.
///
/// - When `opts.emit_rust` is set, writes the Grade-0-erased Rust module and prints
///   `erased_obs_stmts`, `folded_comptime_calls`, and `sha256_hex`.
/// - When `opts.out_bin` is set, invokes `rustc -C opt-level=3 -C target-cpu=native`
///   wrapping `--entry` (or auto-selecting the first zero-arg `demo_*` / `main` fn)
///   and reports the compiled binary path and ELF `.text` byte size.
pub fn run_compile_file(path: &Path, opts: &CompileOptions) -> Result<bool, String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    let title = path.display().to_string();
    if !opts.exports.is_empty() {
        if !opts.target_wasm32 {
            return Err("`--export` requires `--target wasm32`".to_string());
        }
        if opts.mock_externs {
            return Err(
                "`--mock-externs` cannot be combined with `--export`: host builds link `extern fn` to real imports".to_string(),
            );
        }
        let Some(bin_out) = &opts.out_bin else {
            return Err("`--export` requires an output path (`-o <out.wasm>`)".to_string());
        };
        println!("=== Core-QME Compile: {title} ===");
        let crate_src = wasm_host_crate_source(&source, opts)?;
        let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("qme_wasm");
        compile_wasm_cdylib(&crate_src, bin_out, stem)?;
        let wasm_len = fs::metadata(bin_out).map(|m| m.len()).unwrap_or(0);
        println!(
            "[WASM] Compiled {} host-interface `wasm32-unknown-unknown` cdylib to {} ({wasm_len} bytes, exports={})",
            if opts.no_std { "#![no_std]" } else { "std" },
            bin_out.display(),
            opts.exports.join(",")
        );
        return Ok(true);
    }
    reject_unlinked_externs(&source, opts.mock_externs)?;
    let codegen_opts = RustCodegenOptions {
        int_width: opts.int_width,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: opts.overflow,
        extern_linkage: Default::default(),
    };
    let width_label = match opts.int_width {
        IntWidth::I64 => "i64",
        IntWidth::I128 => "i128",
    };

    println!("=== Core-QME Compile: {title} ===");

    let mut printed_telemetry = false;

    if let Some(rust_out) = &opts.emit_rust {
        let emitted = if opts.no_std {
            emit_rust_no_std_from_source(&source, &codegen_opts)?
        } else {
            emit_rust_from_source(&source, &codegen_opts)?
        };
        ensure_parent_dir(rust_out)?;
        fs::write(rust_out, &emitted.rust_source)
            .map_err(|e| format!("failed to write `{}`: {e}", rust_out.display()))?;
        println!(
            "[RUST] Wrote Grade-0-erased{} Rust module ({} bytes) to {}",
            if opts.no_std { " no_std-compatible" } else { "" },
            emitted.rust_source.len(),
            rust_out.display()
        );
        println!(
            "  int_width={} | no_std={} | erased_obs_stmts={} | folded_comptime_calls={} | sha256_hex={}",
            width_label,
            opts.no_std,
            emitted.erased_obs_stmts,
            emitted.folded_comptime_calls,
            emitted.sha256_hex
        );
        printed_telemetry = true;
    }

    if let Some(bin_out) = &opts.out_bin {
        let parsed = parse_program(&source)
            .map_err(|e| format!("parse error at {}: {}", e.span, e.message))?;
        let entry = select_entry_fn(&parsed, opts.entry.as_deref(), path)?;
        let ret_is_unit = matches!(entry.ret_ty.kind, TypeKind::Unit);

        if opts.target_wasm32 {
            if !entry.effects.is_empty() {
                return Err(format!(
                    "entry function `{}()` has unhandled effects (`! {}`) and cannot be exported directly as `extern \"C\" fn qme_entry()`; provide handlers inside a pure wrapper function",
                    entry.name,
                    entry.effects.join(", ")
                ));
            }
            let emitted = if opts.no_std {
                emit_rust_no_std_from_source(&source, &codegen_opts)?
            } else {
                emit_rust_from_source(&source, &codegen_opts)?
            };
            if !printed_telemetry {
                println!(
                    "  target=wasm32 | int_width={} | no_std={} | erased_obs_stmts={} | folded_comptime_calls={} | sha256_hex={}",
                    width_label,
                    opts.no_std,
                    emitted.erased_obs_stmts,
                    emitted.folded_comptime_calls,
                    emitted.sha256_hex
                );
            }
            let mut base_ret = &entry.ret_ty.kind;
            while let TypeKind::Refined { base, .. } = base_ret {
                base_ret = &base.kind;
            }
            let entry_ident = escape_rust_ident_for_entry(&entry.name);
            let entry_call = match base_ret {
                TypeKind::Unit => format!("__qme_mod::{entry_ident}();\n    0_i64"),
                TypeKind::Bool => format!("if __qme_mod::{entry_ident}() {{ 1_i64 }} else {{ 0_i64 }}"),
                TypeKind::Float => format!("__qme_mod::{entry_ident}().to_bits() as i64"),
                TypeKind::Int
                | TypeKind::Nat
                | TypeKind::I64
                | TypeKind::U64
                | TypeKind::U32
                | TypeKind::U8
                | TypeKind::Usize => format!("__qme_mod::{entry_ident}() as i64"),
                _ => format!("let _ = core::hint::black_box(__qme_mod::{entry_ident}());\n    0_i64"),
            };
            let entry_wrapper = format!(
                "#[unsafe(no_mangle)]\npub extern \"C\" fn qme_entry() -> i64 {{\n    {entry_call}\n}}\n"
            );
            let crate_src = if opts.no_std {
                emit_wasm_no_std_crate(&[("__qme_mod", emitted.rust_source.as_str())], &entry_wrapper)
            } else {
                let mut s = String::from(
                    "#![allow(dead_code, unused_variables, unused_parens, unused_mut, unreachable_code, non_camel_case_types, clippy::all)]\n#[forbid(unsafe_code)]\npub mod __qme_mod {\n",
                );
                for line in emitted.rust_source.lines() {
                    let t = line.trim();
                    if t == "#![forbid(unsafe_code)]" || t.starts_with("#![allow(") {
                        continue;
                    }
                    s.push_str("    ");
                    s.push_str(line);
                    s.push('\n');
                }
                s.push_str("}\n\n");
                s.push_str(&entry_wrapper);
                s
            };

            let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("qme_wasm");
            compile_wasm_cdylib(&crate_src, bin_out, stem)?;
            let wasm_len = fs::metadata(bin_out).map(|m| m.len()).unwrap_or(0);
            println!(
                "[WASM] Compiled {} `wasm32-unknown-unknown` cdylib to {} ({wasm_len} bytes, export=qme_entry -> {}())",
                if opts.no_std { "#![no_std]" } else { "std" },
                bin_out.display(),
                entry.name
            );
            return Ok(true);
        }

        if opts.no_std {
            return Err(
                "`--no-std` binary output requires `--target wasm32` (or use `--emit-rust <out.rs>` for a portable `#![no_std]` Rust module)".to_string(),
            );
        }

        let has_qme_main = parsed
            .items
            .iter()
            .any(|item| matches!(item, Item::Fn(f) if !f.ret_ty.is_view() && f.name == "main"));

        let bin_emitted = if !has_qme_main {
            let main_body = if ret_is_unit {
                format!("{}();", entry.name)
            } else {
                format!("println!(\"{{:?}}\", {}());", entry.name)
            };
            emit_rust_binary_source(&source, &main_body, &codegen_opts)?
        } else if entry.name == "main" && ret_is_unit {
            emit_rust_from_source(&source, &codegen_opts)?
        } else {
            let mut emitted = emit_rust_from_source(&source, &codegen_opts)?;
            emitted.rust_source =
                wrap_rust_module_with_main(&emitted.rust_source, &entry.name, ret_is_unit);
            emitted
        };

        if !printed_telemetry {
            println!(
                "  int_width={} | erased_obs_stmts={} | folded_comptime_calls={} | sha256_hex={}",
                width_label,
                bin_emitted.erased_obs_stmts,
                bin_emitted.folded_comptime_calls,
                bin_emitted.sha256_hex
            );
            printed_telemetry = true;
        }

        ensure_parent_dir(bin_out)?;

        let seq = COMPILE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("qme_bin");
        let tmp_rs = std::env::temp_dir().join(format!("qme_compile_{stem}_{pid}_{seq}.rs"));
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

        let text_bytes_label = match read_elf_text_size_bytes(bin_out) {
            Ok(bytes) => format!("{bytes} bytes"),
            Err(reason) => format!("unavailable ({reason})"),
        };
        println!(
            "[BIN]  Compiled native binary to {} (entry={}(), .text={})",
            bin_out.display(),
            entry.name,
            text_bytes_label
        );
    }

    if !printed_telemetry {
        let emitted = if opts.no_std {
            emit_rust_no_std_from_source(&source, &codegen_opts)?
        } else {
            emit_rust_from_source(&source, &codegen_opts)?
        };
        println!(
            "[OK]   Checked & lowered Grade-0-erased{} Rust ({} bytes; pass `--emit-rust <out.rs>` or `--out <bin>` to write artifacts)",
            if opts.no_std { " no_std-compatible" } else { "" },
            emitted.rust_source.len()
        );
        println!(
            "  int_width={} | no_std={} | erased_obs_stmts={} | folded_comptime_calls={} | sha256_hex={}",
            width_label,
            opts.no_std,
            emitted.erased_obs_stmts,
            emitted.folded_comptime_calls,
            emitted.sha256_hex
        );
    }

    Ok(true)
}

fn escape_rust_ident_for_entry(name: &str) -> String {
    match name {
        "as" | "break" | "const" | "continue" | "crate" | "else" | "enum" | "extern" | "false"
        | "fn" | "for" | "if" | "impl" | "in" | "let" | "loop" | "match" | "mod" | "move"
        | "mut" | "pub" | "ref" | "return" | "self" | "Self" | "static" | "struct" | "super"
        | "trait" | "true" | "type" | "unsafe" | "use" | "where" | "while" | "async" | "await"
        | "dyn" | "abstract" | "become" | "box" | "do" | "final" | "macro" | "override"
        | "priv" | "typeof" | "unsized" | "virtual" | "yield" | "try" | "gen" => {
            format!("r#{name}")
        }
        _ => name.to_string(),
    }
}

fn ensure_parent_dir(path: &Path) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory `{}`: {e}", parent.display()))?;
    }
    Ok(())
}

fn select_entry_fn<'a>(
    program: &'a qme_core::lang::Program,
    requested: Option<&str>,
    path: &Path,
) -> Result<&'a FnDecl, String> {
    let fns: Vec<&FnDecl> = program
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(f) if !f.ret_ty.is_view() => Some(f),
            _ => None,
        })
        .collect();

    if let Some(name) = requested {
        let Some(found) = fns.iter().copied().find(|f| f.name == name) else {
            return Err(format!(
                "entry function `{name}` not found in `{}`",
                path.display()
            ));
        };
        if !found.params.is_empty() {
            return Err(format!(
                "entry function `{name}` takes {} parameter(s); `--out` requires a zero-argument entry function",
                found.params.len()
            ));
        }
        return Ok(found);
    }

    if let Some(demo) = fns
        .iter()
        .copied()
        .find(|f| f.params.is_empty() && f.name.starts_with("demo_"))
    {
        return Ok(demo);
    }
    if let Some(main_fn) = fns
        .iter()
        .copied()
        .find(|f| f.params.is_empty() && f.name == "main")
    {
        return Ok(main_fn);
    }
    if let Some(first_zero_arg) = fns.iter().copied().find(|f| f.params.is_empty()) {
        return Ok(first_zero_arg);
    }

    Err(format!(
        "no zero-argument `demo_*`, `main`, or entry function found in `{}`; specify `--entry <fn_name>`",
        path.display()
    ))
}

/// Wraps an emitted Rust module inside `mod __qme_entry` when the `.qme` source itself
/// defines a `fn main` (e.g. `fn main() -> Int`) so the generated Rust binary has a single
/// valid `fn main()` entrypoint.
fn wrap_rust_module_with_main(rust_source: &str, entry_name: &str, ret_is_unit: bool) -> String {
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

/// Reads the `.text` section size in bytes from an ELF binary using `readelf -W -S`.
fn read_elf_text_size_bytes(bin_path: &Path) -> Result<u64, String> {
    let out = Command::new("readelf")
        .arg("-W")
        .arg("-S")
        .arg(bin_path)
        .output()
        .map_err(|e| format!("failed to spawn `readelf`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "readelf exited with {:?}: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    for line in stdout.lines() {
        if let Some(pos) = line.find(" .text ") {
            let after = &line[pos + " .text ".len()..];
            let cols: Vec<&str> = after.split_whitespace().collect();
            if cols.len() >= 4
                && let Ok(sz) = u64::from_str_radix(cols[3], 16)
            {
                return Ok(sz);
            }
        }
    }
    Err("`.text` section not found in ELF section headers".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn examples_and_adversarial_suite_all_pass() {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root")
            .to_path_buf();
        let examples_dir = repo_root.join("examples");
        let ok = run_suite(&examples_dir).expect("suite execution");
        assert!(
            ok,
            "expected all examples/ and examples/adversarial/ `.qme` tests to pass"
        );
    }

    #[test]
    fn compile_clbg_fannkuch_emits_rust_and_native_binary() {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root")
            .to_path_buf();
        let qme_path = repo_root.join("examples/clbg_fannkuch.qme");
        let tmp_dir = std::env::temp_dir().join(format!(
            "qme_harness_compile_test_{}",
            std::process::id()
        ));
        fs::create_dir_all(&tmp_dir).expect("create temp dir");
        let rs_out = tmp_dir.join("clbg_fannkuch.rs");
        let bin_out = tmp_dir.join("clbg_fannkuch_bin");

        let opts = CompileOptions {
            emit_rust: Some(rs_out.clone()),
            out_bin: Some(bin_out.clone()),
            int_width: IntWidth::I64,
            entry: None,
            ..CompileOptions::default()
        };
        let ok = run_compile_file(&qme_path, &opts).expect("compile clbg_fannkuch.qme");
        assert!(ok);
        assert!(rs_out.is_file(), "emitted Rust file should exist");
        assert!(bin_out.is_file(), "compiled binary should exist");

        let run_out = Command::new(&bin_out)
            .output()
            .expect("run compiled binary");
        assert!(run_out.status.success(), "compiled binary should succeed");
        assert_eq!(
            String::from_utf8_lossy(&run_out.stdout).trim(),
            "(228, 16)"
        );

        let _ = fs::remove_dir_all(&tmp_dir);
    }
}
