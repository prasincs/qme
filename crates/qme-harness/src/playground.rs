//! M0.5 `.qme` Parser/Typecheck CLI Playground, Interactive REPL, & Adversarial Suite Runner.
//!
//! Subcommands:
//! - `qme-harness check <file.qme> [--erase] [--eval] [--zoom] [--viz-html <out.html>]`
//! - `qme-harness repl`
//! - `qme-harness suite [<dir>]`

use qme_core::lang::{
    CheckReport, Item, build_fn_tables, check_program, check_source, erase_fn_grade0,
    eval_zero_arg_in_program, parse_program, pretty_print_fn,
};
use qme_viz::render_qme_report_html;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

/// Options for `qme-harness check`.
#[derive(Debug, Default)]
pub struct CheckOptions {
    pub show_erase: bool,
    pub run_eval: bool,
    pub show_zoom: bool,
    pub viz_html: Option<PathBuf>,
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
        println!("\n--- Opt-In Explicit Verified Semantic Zoom (Prop_0) ---");
        for ve in &report.verified_edges {
            println!(
                "  [VERIFIED {}] {} ({} <= {})",
                ve.badge(),
                ve.edge().name,
                ve.edge().source_layer,
                ve.edge().target_layer
            );
        }
        for vc in &report.verified_chains {
            println!(
                "  [VERIFIED CHAIN {}] {} edge(s) (ts_lifts_under_live={})",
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
}
