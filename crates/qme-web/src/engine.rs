//! Pure-Rust Local Compiler, Checker, Evaluator, Codegen, & Grade-0 Visualizer Engine.
//!
//! Uses ONLY stable public library APIs of `qme-core`, `qme-smt`, and `qme-viz`
//! (never exhaustively matching `qme_core::lang::ast::{Item, Stmt, Expr}`) so
//! concurrent frontend language extensions stay cleanly decoupled.

#![forbid(unsafe_code)]

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_from_source};
use qme_core::lang::eval::eval_program_fn_with_hooks;
use qme_core::lang::{EvalValue, Item, check_program, check_source, parse_program};
use qme_viz::ModeGraphOptions;
use qme_viz::wasm_api::{WasmDiagnostic, WasmProjectionBundle, project_qme_source};
use std::collections::BTreeMap;

/// Summary of a verified Semantic Zoom edge or chain badge for UI rendering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZoomBadgeSummary {
    pub label: String,
    pub badge: String,
    pub is_chain: bool,
}

/// Complete outcome of running `qme-core` + `qme-smt` + `qme-viz` locally on `.qme` source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlaygroundAnalysis {
    pub ok: bool,
    pub source_sha256: String,
    pub diagnostics: Vec<WasmDiagnostic>,
    pub expected_errors: Vec<String>,
    pub smt_discharged: usize,
    pub function_count: usize,
    pub effect_count: usize,
    pub zoom_badges: Vec<ZoomBadgeSummary>,
    pub resource_critical_count: usize,
    pub collapsed_shared_count: usize,
    pub mode_graph_svg: String,
    pub effect_tree_svg: String,
    pub zoom_lattice_svg: Option<String>,
    pub runnable_entries: Vec<(String, usize)>,
}

/// Outcome of executing a `.qme` program locally in the browser evaluator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvalOutcome {
    pub entry_fn: String,
    pub value: String,
    pub smt_discharged: usize,
}

/// Outcome of emitting Grade-0-erased safe Rust source from `.qme`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitRustOutcome {
    pub rust_source: String,
    pub erased_obs_stmts: usize,
    pub folded_comptime_calls: usize,
    pub sha256_hex: String,
}

/// Runs full static checking (`qme-core` + `qme-smt`) and Grade-0 visualization (`qme-viz`).
pub fn analyze_source(
    title: &str,
    source: &str,
    collapse_trivial_shared: bool,
) -> PlaygroundAnalysis {
    let report = check_source(source);
    let bundle: WasmProjectionBundle = project_qme_source(
        title,
        source,
        ModeGraphOptions {
            collapse_trivial_shared,
            shared_collapse_threshold: 1,
        },
    );

    let mut zoom_badges = Vec::new();
    for edge in &report.verified_edges {
        let meta = edge.edge();
        zoom_badges.push(ZoomBadgeSummary {
            label: format!("{} <= {}", meta.source_layer, meta.target_layer),
            badge: format!("{:?}", edge.badge()).to_ascii_uppercase(),
            is_chain: false,
        });
    }
    for (idx, chain) in report.verified_chains.iter().enumerate() {
        let composite = format!("{:?}", chain.composite_badge()).to_ascii_uppercase();
        zoom_badges.push(ZoomBadgeSummary {
            label: format!("Chain #{} ({} edges)", idx + 1, chain.edges().len()),
            badge: composite,
            is_chain: true,
        });
    }

    let runnable_entries = collect_runnable_entries(source);

    PlaygroundAnalysis {
        ok: report.is_ok(),
        source_sha256: bundle.source_sha256,
        diagnostics: bundle.diagnostics,
        expected_errors: report.expected_errors,
        smt_discharged: report.smt_discharged,
        function_count: report.functions.len(),
        effect_count: report.effects.len(),
        zoom_badges,
        resource_critical_count: bundle.resource_critical_count,
        collapsed_shared_count: bundle.collapsed_shared_count,
        mode_graph_svg: bundle.mode_graph_svg,
        effect_tree_svg: bundle.effect_tree_svg,
        zoom_lattice_svg: bundle.zoom_lattice_svg,
        runnable_entries,
    }
}

/// Lists zero-arg and single-arg functions in a `.qme` program without exhaustively matching `Item`.
fn collect_runnable_entries(source: &str) -> Vec<(String, usize)> {
    let Ok(program) = parse_program(source) else {
        return Vec::new();
    };
    let mut entries = Vec::new();
    for item in &program.items {
        if let Item::Fn(f) = item
            && f.params.len() <= 1
        {
            entries.push((f.name.clone(), f.params.len()));
        }
    }
    entries
}

/// Fail-closed parse -> static check -> Grade-0-erased evaluation of a `.qme` entry point.
pub fn run_source(
    source: &str,
    preferred_entry: Option<&str>,
    default_int_arg: Option<i128>,
) -> Result<EvalOutcome, String> {
    let program = parse_program(source)
        .map_err(|e| format!("[E-Parse] {}: {}", e.span, e.message))?;
    let report = check_program(&program);
    if !report.is_ok() {
        let lines: Vec<String> = report.diagnostics.iter().map(ToString::to_string).collect();
        return Err(format!(
            "Static verification failed ({} diagnostic(s)) — execution blocked fail-closed:\n{}",
            lines.len(),
            lines.join("\n")
        ));
    }

    let mut candidates: Vec<(String, usize)> = Vec::new();
    for item in &program.items {
        if let Item::Fn(f) = item {
            candidates.push((f.name.clone(), f.params.len()));
        }
    }

    let chosen = preferred_entry
        .and_then(|name| candidates.iter().find(|(n, _)| n == name).cloned())
        .or_else(|| {
            candidates
                .iter()
                .find(|(n, arity)| *arity == 0 && (n == "main" || n.starts_with("demo_")))
                .cloned()
        })
        .or_else(|| candidates.iter().find(|(_, arity)| *arity == 0).cloned())
        .or_else(|| {
            candidates
                .iter()
                .find(|(n, arity)| *arity == 1 && n.starts_with("demo_"))
                .cloned()
        });

    let Some((entry_fn, arity)) = chosen else {
        return Err(
            "No runnable zero-argument (`main` / `demo_*`) function found in this module."
                .to_string(),
        );
    };

    let args = if arity == 0 {
        Vec::new()
    } else {
        vec![EvalValue::Int(default_int_arg.unwrap_or(5))]
    };

    let outcome = eval_program_fn_with_hooks(&program, &entry_fn, args, BTreeMap::new(), true)?;
    let value = match outcome.result {
        Ok(v) => v.to_string(),
        Err(abort) => format!("Abort({}.{} code={})", abort.effect, abort.op, abort.code),
    };

    Ok(EvalOutcome {
        entry_fn: if arity == 0 {
            format!("{entry_fn}()")
        } else {
            format!("{entry_fn}({})", default_int_arg.unwrap_or(5))
        },
        value,
        smt_discharged: report.smt_discharged,
    })
}

/// Emits Grade-0-erased safe Rust source (`#![forbid(unsafe_code)]`) from `.qme`.
pub fn emit_rust_erased(source: &str, int_width: IntWidth) -> Result<EmitRustOutcome, String> {
    let opts = RustCodegenOptions {
        int_width,
        fold_comptime: true,
        emit_forbid_unsafe: true,
        overflow: qme_core::codegen_rust::OverflowMode::Trap,
        extern_linkage: Default::default(),
    };
    let emitted = emit_rust_from_source(source, &opts)?;
    Ok(EmitRustOutcome {
        rust_source: emitted.rust_source,
        erased_obs_stmts: emitted.erased_obs_stmts,
        folded_comptime_calls: emitted.folded_comptime_calls,
        sha256_hex: emitted.sha256_hex,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::examples::{CURATED_EXAMPLES, ExampleKind, find_example};

    #[test]
    fn all_curated_showcases_pass_check_and_emit_rust_and_svg() {
        for ex in CURATED_EXAMPLES
            .iter()
            .filter(|e| e.kind == ExampleKind::Showcase)
        {
            let analysis = analyze_source(ex.path, ex.source, true);
            assert!(
                analysis.ok,
                "showcase `{}` failed static check: {:?}",
                ex.id, analysis.diagnostics
            );
            assert!(analysis.mode_graph_svg.starts_with("<svg "));
            assert!(analysis.effect_tree_svg.starts_with("<svg "));
            assert_eq!(analysis.source_sha256.len(), 64);

            let emitted = emit_rust_erased(ex.source, ex.int_width)
                .unwrap_or_else(|e| panic!("emit_rust failed for `{}`: {e}", ex.id));
            assert!(emitted.rust_source.contains("#![forbid(unsafe_code)]"));
        }
    }

    #[test]
    fn all_curated_adversarial_examples_fail_with_expected_codes() {
        for ex in CURATED_EXAMPLES
            .iter()
            .filter(|e| e.kind == ExampleKind::Adversarial)
        {
            let analysis = analyze_source(ex.path, ex.source, true);
            assert!(
                !analysis.ok,
                "adversarial example `{}` unexpectedly passed!",
                ex.id
            );
            let codes: Vec<&str> = analysis.diagnostics.iter().map(|d| d.code.as_str()).collect();
            for expected in ex.expected_errors {
                assert!(
                    codes.contains(expected),
                    "adversarial `{}` missing expected diagnostic `{expected}`; got {codes:?}",
                    ex.id
                );
            }
            assert!(
                run_source(ex.source, ex.default_entry, ex.default_int_arg).is_err(),
                "adversarial `{}` must be blocked fail-closed from execution",
                ex.id
            );
        }
    }

    #[test]
    fn sieve_and_channel_and_effects_evaluate_cleanly() {
        let sieve = find_example("sieve_of_eratosthenes");
        let r_sieve = run_source(sieve.source, sieve.default_entry, sieve.default_int_arg)
            .expect("sieve eval");
        assert_eq!(r_sieve.value, "8");

        let ch = find_example("async_channel_l3");
        let r_ch =
            run_source(ch.source, ch.default_entry, ch.default_int_arg).expect("channel eval");
        assert_eq!(r_ch.value, "(true, true, true)");
        assert!(r_ch.smt_discharged >= 13);

        let eff = find_example("effect_handler_bench");
        let r_eff =
            run_source(eff.source, eff.default_entry, eff.default_int_arg).expect("effect eval");
        assert!(r_eff.value.starts_with('('));

        let usr = find_example("user_handlers_demo");
        let r_usr =
            run_source(usr.source, usr.default_entry, usr.default_int_arg).expect("user handlers");
        assert!(r_usr.value.starts_with('('));

        let json = find_example("blood_json_parser");
        let r_json =
            run_source(json.source, json.default_entry, json.default_int_arg).expect("json eval");
        assert_eq!(r_json.value, "2324");
    }
}
