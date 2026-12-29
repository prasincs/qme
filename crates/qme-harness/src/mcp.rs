//! Pure-Rust Model Context Protocol (MCP) Stdio Server (`qme-harness mcp` / `qme-harness mcp-serve`).
//!
//! Built on `rmcp 3.17.1` with `default-features = false` (`ADR-010`, mitigating `RUSTSEC-2026-0543`
//! by keeping `chrono` completely out of the dependency graph and avoiding HTTP/OAuth client bloat).
//!
//! Exposes 5 Core-QME verification & visualization tools:
//! - `qme_check`   : parse + statically check `.qme` source (diagnostics, bindings, zoom edges, debug zoom)
//! - `qme_eval`    : evaluate zero-arg pure function(s) + verify Grade-0 (`Obs_0`) erasure equivalence
//! - `qme_viz_svg` : generate deterministic Grade-0 SVG/HTML snapshot (`ADR-015` SHARED collapsing)
//! - `qme_gate1`   : execute Gate 1 soundness fuzzing & return verbatim stdout/stderr receipt
//! - `qme_gate2`   : execute Gate 2 Lean 4 + Comparator + Doppio & return verbatim receipt

use crate::gate1::{load_gate1_config, run_command_with_timeout};
use qme_core::lang::{
    CheckReport, Diagnostic, Item, build_fn_tables, check_program, check_source,
    eval_zero_arg_in_program, parse_program, pretty_print_fn,
};
use qme_viz::{ModeGraphOptions, project_qme_source};
use rmcp::handler::server::wrapper::Parameters;
use rmcp::model::{CallToolResult, Implementation, ServerCapabilities, ServerConfig};
use rmcp::{ErrorData, ServerHandler, serve_server, tool, tool_handler, tool_router};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use tokio::io::{AsyncRead, AsyncWrite};

fn default_true() -> bool {
    true
}

/// Input payload for `qme_check`.
#[derive(Debug, Clone, Deserialize, JsonSchema)]
pub struct QmeCheckInput {
    /// Core-QME `.qme` source code to parse and statically check.
    pub source: String,
}

/// Structured output payload for `qme_check`.
#[derive(Debug, Clone, Serialize)]
pub struct QmeCheckOutput {
    pub ok: bool,
    pub diagnostic_count: usize,
    pub report: CheckReport,
}

/// Input payload for `qme_eval`.
#[derive(Debug, Clone, Deserialize, JsonSchema)]
pub struct QmeEvalInput {
    /// Core-QME `.qme` source code containing zero-argument pure function(s).
    pub source: String,
    /// Optional function name to evaluate. When omitted, all zero-arg pure functions are evaluated.
    #[serde(default)]
    pub fn_name: Option<String>,
}

/// Evaluation and Grade-0 erasure-equivalence result for a single zero-arg function.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QmeEvalFnResult {
    pub fn_name: String,
    pub original_value: Option<String>,
    pub erased_value: Option<String>,
    pub erasure_equivalent: bool,
    pub erased_form: String,
    pub error: Option<String>,
}

/// Structured output payload for `qme_eval`.
#[derive(Debug, Clone, Serialize)]
pub struct QmeEvalOutput {
    pub ok: bool,
    pub check_ok: bool,
    pub diagnostics: Vec<Diagnostic>,
    pub results: Vec<QmeEvalFnResult>,
}

/// Input payload for `qme_viz_svg`.
#[derive(Debug, Clone, Deserialize, JsonSchema)]
pub struct QmeVizInput {
    /// Core-QME `.qme` source code to project into Grade-0 (`Obs_0`) SVG/HTML.
    pub source: String,
    /// Optional report title (defaults to `"inline.qme"`).
    #[serde(default)]
    pub title: Option<String>,
    /// Collapse trivial scalar `SHARED` (`aliased`, `many`, `global`) bindings into a summary node (`ADR-015`).
    #[serde(default = "default_true")]
    pub collapse_trivial_shared: bool,
    /// Include standalone zero-JS HTML5 report alongside SVG projections (defaults to `true`).
    #[serde(default = "default_true")]
    pub include_html: bool,
}

/// Structured output payload for `qme_viz_svg`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QmeVizOutput {
    pub ok: bool,
    pub source_sha256: String,
    pub title: String,
    pub diagnostic_count: usize,
    pub resource_critical_count: usize,
    pub collapsed_shared_count: usize,
    pub collapsed_shared_bindings: Vec<String>,
    pub mode_graph_svg: String,
    pub effect_tree_svg: String,
    pub zoom_lattice_svg: Option<String>,
    pub report_html: Option<String>,
}

/// Input payload for `qme_gate1`.
#[derive(Debug, Clone, Default, Deserialize, JsonSchema)]
pub struct QmeGate1Input {
    /// Optional `PROPTEST_CASES` override for faster exploratory runs (omit for full configured budget).
    #[serde(default)]
    pub proptest_cases: Option<u32>,
}

/// Input payload for `qme_gate2`.
#[derive(Debug, Clone, Default, Deserialize, JsonSchema)]
pub struct QmeGate2Input {}

/// Verbatim subprocess receipt for Gate 1 or Gate 2 execution.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GateReceipt {
    pub gate: String,
    pub passed: bool,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub elapsed_ms: u64,
    pub stdout: String,
    pub stderr: String,
}

/// Executes `qme_check` on raw `.qme` source.
pub fn execute_qme_check(input: &QmeCheckInput) -> QmeCheckOutput {
    let report = check_source(&input.source);
    QmeCheckOutput {
        ok: report.is_ok(),
        diagnostic_count: report.diagnostics.len(),
        report,
    }
}

/// Executes `qme_eval` on raw `.qme` source, verifying Grade-0 (`Obs_0` & `Prop_0`) erasure equivalence.
pub fn execute_qme_eval(input: &QmeEvalInput) -> QmeEvalOutput {
    let parsed = match parse_program(&input.source) {
        Ok(p) => p,
        Err(err) => {
            return QmeEvalOutput {
                ok: false,
                check_ok: false,
                diagnostics: vec![Diagnostic {
                    code: "E-Parse".to_string(),
                    message: err.message,
                    span: err.span,
                }],
                results: Vec::new(),
            };
        }
    };

    let report = check_program(&parsed);
    let check_ok = report.is_ok();
    let (orig_fns, erased_fns) = build_fn_tables(&parsed);

    let mut results = Vec::new();
    let mut matched_target = input.fn_name.is_none();

    for item in &parsed.items {
        if let Item::Fn(f) = item {
            if let Some(target) = &input.fn_name
                && &f.name != target
            {
                continue;
            }
            matched_target = true;

            if !f.params.is_empty() || !f.effects.is_empty() {
                if input.fn_name.is_some() {
                    results.push(QmeEvalFnResult {
                        fn_name: f.name.clone(),
                        original_value: None,
                        erased_value: None,
                        erasure_equivalent: false,
                        erased_form: pretty_print_fn(&erased_fns[&f.name]),
                        error: Some(format!(
                            "function `{}` requires {} param(s) and {} effect(s); `qme_eval` only evaluates zero-arg pure functions",
                            f.name,
                            f.params.len(),
                            f.effects.len()
                        )),
                    });
                }
                continue;
            }

            let erased = &erased_fns[&f.name];
            let erased_form = pretty_print_fn(erased);
            let orig_val = eval_zero_arg_in_program(f, &orig_fns);
            let erased_val = eval_zero_arg_in_program(erased, &erased_fns);

            match (orig_val, erased_val) {
                (Ok(a), Ok(b)) => {
                    let eq = a == b;
                    results.push(QmeEvalFnResult {
                        fn_name: f.name.clone(),
                        original_value: Some(a.to_string()),
                        erased_value: Some(b.to_string()),
                        erasure_equivalent: eq,
                        erased_form,
                        error: if eq {
                            None
                        } else {
                            Some(format!("erasure mismatch: orig={a} vs erased={b}"))
                        },
                    });
                }
                (orig_r, erased_r) => {
                    results.push(QmeEvalFnResult {
                        fn_name: f.name.clone(),
                        original_value: orig_r.as_ref().ok().map(ToString::to_string),
                        erased_value: erased_r.as_ref().ok().map(ToString::to_string),
                        erasure_equivalent: false,
                        erased_form,
                        error: Some(format!(
                            "evaluation failed: orig={orig_r:?}, erased={erased_r:?}"
                        )),
                    });
                }
            }
        }
    }

    if !matched_target && let Some(target) = &input.fn_name {
        results.push(QmeEvalFnResult {
            fn_name: target.clone(),
            original_value: None,
            erased_value: None,
            erasure_equivalent: false,
            erased_form: String::new(),
            error: Some(format!("function `{target}` not found in `.qme` source")),
        });
    }

    let ok = check_ok
        && !results.is_empty()
        && results
            .iter()
            .all(|r| r.erasure_equivalent && r.error.is_none());

    QmeEvalOutput {
        ok,
        check_ok,
        diagnostics: report.diagnostics,
        results,
    }
}

/// Executes `qme_viz_svg` on raw `.qme` source.
pub fn execute_qme_viz_svg(input: &QmeVizInput) -> QmeVizOutput {
    let title = input.title.as_deref().unwrap_or("inline.qme");
    let bundle = project_qme_source(
        title,
        &input.source,
        ModeGraphOptions {
            collapse_trivial_shared: input.collapse_trivial_shared,
            shared_collapse_threshold: 1,
        },
    );
    QmeVizOutput {
        ok: bundle.ok,
        source_sha256: bundle.source_sha256,
        title: bundle.title,
        diagnostic_count: bundle.diagnostic_count,
        resource_critical_count: bundle.resource_critical_count,
        collapsed_shared_count: bundle.collapsed_shared_count,
        collapsed_shared_bindings: bundle.collapsed_shared_bindings,
        mode_graph_svg: bundle.mode_graph_svg,
        effect_tree_svg: bundle.effect_tree_svg,
        zoom_lattice_svg: bundle.zoom_lattice_svg,
        report_html: if input.include_html {
            Some(bundle.report_html)
        } else {
            None
        },
    }
}

/// Locates the `qme-harness` binary so gate invocations never pollute stdio JSON-RPC pipes.
pub fn locate_qme_harness_bin(repo_root: &Path) -> Result<PathBuf, String> {
    if let Ok(explicit) = env::var("QME_HARNESS_BIN") {
        let p = PathBuf::from(explicit.trim());
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Ok(exe) = env::current_exe() {
        if exe
            .file_stem()
            .and_then(|s| s.to_str())
            .is_some_and(|stem| stem == "qme-harness")
            && exe.is_file()
        {
            return Ok(exe);
        }
        if let Some(dir) = exe.parent() {
            let direct = dir.join("qme-harness");
            if direct.is_file() {
                return Ok(direct);
            }
            if let Some(parent) = dir.parent() {
                let sibling = parent.join("qme-harness");
                if sibling.is_file() {
                    return Ok(sibling);
                }
            }
        }
    }
    for rel in ["target/release/qme-harness", "target/debug/qme-harness"] {
        let cand = repo_root.join(rel);
        if cand.is_file() {
            return Ok(cand);
        }
    }
    Err(
        "could not locate `qme-harness` binary (set QME_HARNESS_BIN or run `cargo build -p qme-harness`)"
            .to_string(),
    )
}

/// Executes Gate 1 via isolated `qme-harness gate1` subprocess and returns verbatim receipt.
pub fn execute_qme_gate1(repo_root: &Path, input: &QmeGate1Input) -> Result<GateReceipt, String> {
    let bin = locate_qme_harness_bin(repo_root)?;
    let timeout_secs = load_gate1_config(repo_root)
        .map(|c| c.wall_timeout_seconds.saturating_add(15))
        .unwrap_or(120);

    let mut cmd = Command::new(&bin);
    cmd.arg("gate1").current_dir(repo_root);
    if let Some(cases) = input.proptest_cases {
        cmd.env("PROPTEST_CASES", cases.to_string());
    }

    let outcome = run_command_with_timeout(&mut cmd, Duration::from_secs(timeout_secs), false)?;
    Ok(GateReceipt {
        gate: "gate1".to_string(),
        passed: outcome.succeeded(),
        exit_code: outcome.exit_code,
        timed_out: outcome.timed_out,
        elapsed_ms: u64::try_from(outcome.elapsed.as_millis()).unwrap_or(u64::MAX),
        stdout: outcome.stdout,
        stderr: outcome.stderr,
    })
}

/// Executes Gate 2 via isolated `qme-harness gate2` subprocess and returns verbatim receipt.
pub fn execute_qme_gate2(repo_root: &Path) -> Result<GateReceipt, String> {
    let bin = locate_qme_harness_bin(repo_root)?;
    let mut cmd = Command::new(&bin);
    cmd.arg("gate2").current_dir(repo_root);

    let outcome = run_command_with_timeout(&mut cmd, Duration::from_secs(600), false)?;
    Ok(GateReceipt {
        gate: "gate2".to_string(),
        passed: outcome.succeeded(),
        exit_code: outcome.exit_code,
        timed_out: outcome.timed_out,
        elapsed_ms: u64::try_from(outcome.elapsed.as_millis()).unwrap_or(u64::MAX),
        stdout: outcome.stdout,
        stderr: outcome.stderr,
    })
}

/// Shared JSON tool dispatcher used by both MCP and ACP bridges.
pub fn dispatch_tool_json(repo_root: &Path, tool_name: &str, args: Value) -> Result<Value, String> {
    match tool_name {
        "qme_check" => {
            let input: QmeCheckInput = serde_json::from_value(args)
                .map_err(|e| format!("invalid `qme_check` arguments: {e}"))?;
            serde_json::to_value(execute_qme_check(&input)).map_err(|e| e.to_string())
        }
        "qme_eval" => {
            let input: QmeEvalInput = serde_json::from_value(args)
                .map_err(|e| format!("invalid `qme_eval` arguments: {e}"))?;
            serde_json::to_value(execute_qme_eval(&input)).map_err(|e| e.to_string())
        }
        "qme_viz_svg" => {
            let input: QmeVizInput = serde_json::from_value(args)
                .map_err(|e| format!("invalid `qme_viz_svg` arguments: {e}"))?;
            serde_json::to_value(execute_qme_viz_svg(&input)).map_err(|e| e.to_string())
        }
        "qme_gate1" => {
            let input: QmeGate1Input = if args.is_null() {
                QmeGate1Input::default()
            } else {
                serde_json::from_value(args)
                    .map_err(|e| format!("invalid `qme_gate1` arguments: {e}"))?
            };
            serde_json::to_value(execute_qme_gate1(repo_root, &input)?).map_err(|e| e.to_string())
        }
        "qme_gate2" => {
            let _input: QmeGate2Input = if args.is_null() {
                QmeGate2Input::default()
            } else {
                serde_json::from_value(args)
                    .map_err(|e| format!("invalid `qme_gate2` arguments: {e}"))?
            };
            serde_json::to_value(execute_qme_gate2(repo_root)?).map_err(|e| e.to_string())
        }
        other => Err(format!(
            "unknown Core-QME tool `{other}` (expected one of: qme_check, qme_eval, qme_viz_svg, qme_gate1, qme_gate2)"
        )),
    }
}

fn to_structured_result<T: Serialize>(value: &T) -> Result<CallToolResult, ErrorData> {
    let val = serde_json::to_value(value)
        .map_err(|e| ErrorData::internal_error(format!("failed to serialize tool result: {e}"), None))?;
    Ok(CallToolResult::structured(val))
}

/// Core-QME `rmcp` MCP Server exposing all 5 verification & visualization tools.
#[derive(Debug, Clone)]
pub struct QmeMcpServer {
    repo_root: PathBuf,
}

#[tool_router]
impl QmeMcpServer {
    pub fn new(repo_root: PathBuf) -> Self {
        Self { repo_root }
    }

    #[tool(
        name = "qme_check",
        description = "Parse and statically check Core-QME `.qme` source, returning JSON diagnostics, QTT/mode bindings, verified semantic zoom edges/chains, and inferred Obs_0 debug zoom."
    )]
    fn qme_check(
        &self,
        Parameters(input): Parameters<QmeCheckInput>,
    ) -> Result<CallToolResult, ErrorData> {
        let out = execute_qme_check(&input);
        to_structured_result(&out)
    }

    #[tool(
        name = "qme_eval",
        description = "Evaluate zero-argument pure `.qme` function(s) before and after Grade-0 (Obs_0 & Prop_0) erasure and verify erasure equivalence."
    )]
    fn qme_eval(
        &self,
        Parameters(input): Parameters<QmeEvalInput>,
    ) -> Result<CallToolResult, ErrorData> {
        let out = execute_qme_eval(&input);
        to_structured_result(&out)
    }

    #[tool(
        name = "qme_viz_svg",
        description = "Generate deterministic Grade-0 (Obs_0) SVG mode/effect/zoom projections and optional standalone zero-JS HTML5 report from `.qme` source (ADR-015)."
    )]
    fn qme_viz_svg(
        &self,
        Parameters(input): Parameters<QmeVizInput>,
    ) -> Result<CallToolResult, ErrorData> {
        let out = execute_qme_viz_svg(&input);
        to_structured_result(&out)
    }

    #[tool(
        name = "qme_gate1",
        description = "Run Core-QME Gate 1 pure-Rust soundness property fuzzing (bolero/proptest + adversarial `.qme` suite) and return verbatim stdout/stderr receipt."
    )]
    async fn qme_gate1(
        &self,
        Parameters(input): Parameters<QmeGate1Input>,
    ) -> Result<CallToolResult, ErrorData> {
        let repo_root = self.repo_root.clone();
        let res = tokio::task::spawn_blocking(move || execute_qme_gate1(&repo_root, &input))
            .await
            .map_err(|e| ErrorData::internal_error(format!("gate1 task join error: {e}"), None))?;
        match res {
            Ok(receipt) => to_structured_result(&receipt),
            Err(err) => Ok(CallToolResult::structured_error(json!({
                "gate": "gate1",
                "passed": false,
                "error": err,
            }))),
        }
    }

    #[tool(
        name = "qme_gate2",
        description = "Run Core-QME Gate 2 Lean 4 build, axiom closure audit, leanexport, comparator, and SHA-256-pinned doppio check, returning verbatim stdout/stderr receipt."
    )]
    async fn qme_gate2(
        &self,
        Parameters(_input): Parameters<QmeGate2Input>,
    ) -> Result<CallToolResult, ErrorData> {
        let repo_root = self.repo_root.clone();
        let res = tokio::task::spawn_blocking(move || execute_qme_gate2(&repo_root))
            .await
            .map_err(|e| ErrorData::internal_error(format!("gate2 task join error: {e}"), None))?;
        match res {
            Ok(receipt) => to_structured_result(&receipt),
            Err(err) => Ok(CallToolResult::structured_error(json!({
                "gate": "gate2",
                "passed": false,
                "error": err,
            }))),
        }
    }
}

#[tool_handler]
impl ServerHandler for QmeMcpServer {
    fn get_info(&self) -> ServerConfig {
        ServerConfig::new(ServerCapabilities::builder().enable_tools().build())
            .with_server_info(Implementation::new(
                "qme-harness",
                env!("CARGO_PKG_VERSION"),
            ))
            .with_instructions(
                "Core-QME Pure-Rust MCP server exposing qme_check, qme_eval, qme_viz_svg, qme_gate1, and qme_gate2.",
            )
    }
}

/// Serves the `QmeMcpServer` over any async reader/writer transport (used for in-process duplex tests).
pub async fn serve_mcp_on_io<R, W>(
    repo_root: PathBuf,
    reader: R,
    writer: W,
) -> Result<(), String>
where
    R: AsyncRead + Unpin + Send + 'static,
    W: AsyncWrite + Unpin + Send + 'static,
{
    let server = QmeMcpServer::new(repo_root);
    let running = serve_server(server, (reader, writer))
        .await
        .map_err(|e| format!("MCP server initialize/handshake failed: {e}"))?;
    let _quit = running
        .waiting()
        .await
        .map_err(|e| format!("MCP server runtime error: {e}"))?;
    Ok(())
}

/// Runs the standalone MCP JSON-RPC 2.0 stdio server (`qme-harness mcp` / `qme-harness mcp-serve`).
pub fn run_mcp_stdio_server(repo_root: PathBuf) -> Result<(), String> {
    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|e| format!("failed to build tokio runtime for MCP server: {e}"))?;
    rt.block_on(async move {
        let server = QmeMcpServer::new(repo_root);
        let running = serve_server(server, rmcp::transport::stdio())
            .await
            .map_err(|e| format!("MCP stdio server failed to start: {e}"))?;
        let _quit = running
            .waiting()
            .await
            .map_err(|e| format!("MCP stdio server terminated with error: {e}"))?;
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mcp_check_and_eval_and_viz_helpers_work() {
        let valid = r#"
fn answer() -> Int {
    let a = 19;
    let b = 23;
    obs { #probe(a); }
    return a + b;
}
"#;
        let chk = execute_qme_check(&QmeCheckInput {
            source: valid.to_string(),
        });
        assert!(chk.ok);
        assert_eq!(chk.diagnostic_count, 0);
        assert_eq!(chk.report.functions.len(), 1);
        assert_eq!(chk.report.debug_zooms.len(), 1);

        let ev = execute_qme_eval(&QmeEvalInput {
            source: valid.to_string(),
            fn_name: Some("answer".to_string()),
        });
        assert!(ev.ok);
        assert_eq!(ev.results.len(), 1);
        assert_eq!(ev.results[0].original_value.as_deref(), Some("42"));
        assert_eq!(ev.results[0].erased_value.as_deref(), Some("42"));
        assert!(ev.results[0].erasure_equivalent);

        let vz = execute_qme_viz_svg(&QmeVizInput {
            source: valid.to_string(),
            title: Some("answer.qme".to_string()),
            collapse_trivial_shared: true,
            include_html: true,
        });
        assert!(vz.ok);
        assert!(vz.mode_graph_svg.starts_with("<svg "));
        assert_eq!(vz.collapsed_shared_count, 2);
        assert!(vz.report_html.as_deref().unwrap().starts_with("<!DOCTYPE html>"));
    }

    #[test]
    fn mcp_check_reports_diagnostics_on_invalid_qme() {
        let invalid = r#"
fn bad(tx: 1 once unique Int) -> Int {
    let a = tx;
    let b = tx;
    return a + b;
}
"#;
        let chk = execute_qme_check(&QmeCheckInput {
            source: invalid.to_string(),
        });
        assert!(!chk.ok);
        assert!(chk.diagnostic_count >= 1);
    }
}
