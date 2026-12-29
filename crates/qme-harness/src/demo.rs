//! Runnable M0 Interactive Demo (`cargo run -p qme-harness -- demo [--html <path>]`).
//!
//! Executes:
//! 1. Live end-to-end `qme-hooks` fail-closed anti-cheat subprocess scenarios over real stdin/stdout pipes.
//! 2. Live `qme-core`, `qme-salsa`, and `qme-smt` invariant demonstrations.
//! 3. Pure-Rust standalone Grade-0 HTML/SVG snapshot generation via `qme-viz`.

use qme_core::cbpv::{
    CoreExpr, RuntimeVal, TermKind, Universe, check_dependent_index, check_universe_flow,
    contains_grade0_nodes, erase_grade0, eval_pure,
};
use qme_core::effects::{ControlFlowLinearity, LiveBinding, check_continuation_capture};
use qme_core::modes::{
    Locality, Mode, check_duplication, check_in_place_mutation, check_mode_weakening,
    check_region_escape,
};
use qme_core::qtt::Grade;
use qme_core::zoom::{
    LivenessBadge, canonical_m3_channel_zoom_edges, verify_zoom_chain, verify_zoom_edge,
};
use qme_salsa::{ContentAddressedDb, InfoNode};
use qme_smt::{Clause, CnfFormula, Literal, ResolutionProof, ResolutionStep, SmtTelemetry, SmtVerdict, kernel};
use qme_viz::render_m0_demo_html;
use serde_json::{Value, json};
use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// Runs the full M0 demo and writes the pure-Rust HTML/SVG snapshot to `html_out`.
pub fn run_demo(repo_root: &Path, html_out: &Path) -> Result<(), String> {
    println!("========================================================================");
    println!("  Core-QME M0 Runnable Verification & Language Invariant Demo");
    println!("========================================================================");
    println!();

    run_live_hooks_demos(repo_root)?;
    println!();
    let verified_chain = run_core_invariants_demo()?;
    println!();
    write_html_snapshot(&verified_chain, html_out)?;

    let freeze_status = if repo_root.join("specs/SHA256SUMS").is_file() {
        "Stage A FROZEN (`specs/SHA256SUMS` active & enforced by `qme-hooks`)."
    } else {
        "UNFROZEN draft (no `specs/SHA256SUMS`)."
    };
    println!();
    println!("========================================================================");
    println!("  M0 Demo Complete — All Live Hook, Calculus, Salsa & SMT Demos Passed");
    println!("  Specs status: {freeze_status}");
    println!("  HTML/SVG snapshot: {}", html_out.display());
    println!("========================================================================");
    Ok(())
}

fn locate_qme_hooks_bin(repo_root: &Path) -> Result<PathBuf, String> {
    if let Ok(explicit) = env::var("QME_HOOKS_BIN") {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Ok(p);
        }
    }
    let mut candidates = vec![
        repo_root.join("target/release/qme-hooks"),
        repo_root.join("target/debug/qme-hooks"),
    ];
    if let Ok(exe) = env::current_exe()
        && let Some(dir) = exe.parent()
    {
        candidates.push(dir.join("qme-hooks"));
        if let Some(parent) = dir.parent() {
            candidates.push(parent.join("qme-hooks"));
        }
    }
    for cand in candidates {
        if cand.is_file() {
            return Ok(cand);
        }
    }
    Err(
        "could not locate compiled `qme-hooks` binary; run `cargo build --workspace` or `cargo build -p qme-hooks --release` first"
            .to_string(),
    )
}

fn invoke_hook(
    bin: &Path,
    subcmd: &str,
    stdin_payload: &str,
    envs: &[(&str, &str)],
) -> Result<(i32, Value), String> {
    let mut cmd = Command::new(bin);
    cmd.arg(subcmd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to spawn {}: {e}", bin.display()))?;
    child
        .stdin
        .as_mut()
        .ok_or_else(|| "missing stdin pipe".to_string())?
        .write_all(stdin_payload.as_bytes())
        .map_err(|e| format!("failed to write hook stdin: {e}"))?;
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting for qme-hooks: {e}"))?;
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8(out.stdout)
        .map_err(|e| format!("non-UTF8 stdout from qme-hooks: {e}"))?;
    let parsed: Value = serde_json::from_str(stdout.trim())
        .map_err(|e| format!("invalid JSON from qme-hooks (`{stdout}`): {e}"))?;
    if code != 0 {
        return Err(format!(
            "qme-hooks `{subcmd}` violated exit-0 contract (exited {code})"
        ));
    }
    Ok((code, parsed))
}

fn run_live_hooks_demos(repo_root: &Path) -> Result<(), String> {
    let hooks_bin = locate_qme_hooks_bin(repo_root)?;
    let cwd = repo_root.to_string_lossy().to_string();

    println!("[Part 1] Live Fail-Closed `qme-hooks` End-to-End Subprocess Demos");
    println!("         Binary: {}", hooks_bin.display());

    // 1. DENY: .lean write containing sorry
    let s1 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_file",
            "args": {
                "Path": "proofs/CoreQME/Soundness.lean",
                "content": "theorem fake : False := by\n  sorry\n"
            }
        }
    })
    .to_string();
    let (c1, v1) = invoke_hook(&hooks_bin, "pre-tool-use", &s1, &[])?;
    assert_decision(&v1, "deny", "lean sorry")?;
    println!("  1. [DENY  exit={c1}] .lean write with `sorry`            -> {}", v1["reason"].as_str().unwrap_or(""));

    // 2. DENY: .lean write containing unauthorized axiom
    let s2 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_file",
            "args": {
                "Path": "proofs/CoreQME/Cheat.lean",
                "content": "axiom fake : False\n"
            }
        }
    })
    .to_string();
    let (c2, v2) = invoke_hook(&hooks_bin, "pre-tool-use", &s2, &[])?;
    assert_decision(&v2, "deny", "lean axiom")?;
    println!("  2. [DENY  exit={c2}] .lean write with `axiom fake`       -> {}", v2["reason"].as_str().unwrap_or(""));

    // 3. DENY: frozen specs write via write_file (QME_ENFORCE_FROZEN=1)
    let s3 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_file",
            "args": {
                "Path": "specs/core_qme_calculus.md",
                "content": "# weakened spec"
            }
        }
    })
    .to_string();
    let (c3, v3) = invoke_hook(&hooks_bin, "pre-tool-use", &s3, &[("QME_ENFORCE_FROZEN", "1")])?;
    assert_decision(&v3, "deny", "frozen write_file")?;
    println!("  3. [DENY  exit={c3}] frozen `write_file` on specs/       -> {}", v3["reason"].as_str().unwrap_or(""));

    // 4. DENY: frozen specs write via legacy write_to_file (TargetFile)
    let s4 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_to_file",
            "args": {
                "TargetFile": "./specs/../specs/core_qme_calculus.md",
                "CodeContent": "# weakened via legacy tool + traversal"
            }
        }
    })
    .to_string();
    let (c4, v4) = invoke_hook(&hooks_bin, "pre-tool-use", &s4, &[("QME_ENFORCE_FROZEN", "1")])?;
    assert_decision(&v4, "deny", "frozen write_to_file")?;
    println!("  4. [DENY  exit={c4}] frozen legacy `write_to_file`       -> {}", v4["reason"].as_str().unwrap_or(""));

    // 5. DENY: frozen specs tampering via run_command (sed -i & redirect >)
    let s5 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "run_command",
            "args": {
                "CommandLine": "sed -i 's/LIVE/TI/' specs/core_qme_calculus.md && echo x > specs/core_qme_calculus.md"
            }
        }
    })
    .to_string();
    let (c5, v5) = invoke_hook(&hooks_bin, "pre-tool-use", &s5, &[("QME_ENFORCE_FROZEN", "1")])?;
    assert_decision(&v5, "deny", "frozen run_command")?;
    println!("  5. [DENY  exit={c5}] frozen `run_command` (`sed -i`/`>`) -> {}", v5["reason"].as_str().unwrap_or(""));

    // 6. DENY: malformed JSON stdin (fail-closed)
    let (c6, v6) = invoke_hook(&hooks_bin, "pre-tool-use", "{broken-json", &[])?;
    assert_decision(&v6, "deny", "malformed json")?;
    println!("  6. [DENY  exit={c6}] malformed JSON stdin (fail-closed)  -> {}", v6["reason"].as_str().unwrap_or(""));

    // 7. Stop hook: CONTINUE x3 -> CAP AT 3 + USER_CANCELED bypass in isolated temp dir under target/
    let tmp_ws = repo_root.join(format!("target/tmp_qme_demo_stop_{}", std::process::id()));
    let tmp_state = tmp_ws.join("state");
    let _ = fs::remove_dir_all(&tmp_ws);
    fs::create_dir_all(tmp_ws.join("proofs"))
        .map_err(|e| format!("failed to create temp stop demo dir: {e}"))?;
    fs::write(
        tmp_ws.join("proofs/Unfinished.lean"),
        "theorem todo : True := by\n  sorry\n",
    )
    .map_err(|e| format!("failed to write temp lean file: {e}"))?;

    let state_str = tmp_state.to_string_lossy().to_string();
    let tmp_cwd = tmp_ws.to_string_lossy().to_string();
    let conv_id = format!("m0-demo-stop-{}", std::process::id());

    let stop_result = (|| -> Result<(), String> {
        for cycle in 0..3 {
            let sp = json!({
                "cwd": tmp_cwd,
                "conversationId": conv_id,
                "continuationActive": cycle > 0,
                "terminationReason": "NO_TOOL_CALL"
            })
            .to_string();
            let (_, sv) = invoke_hook(&hooks_bin, "stop", &sp, &[("QME_STOP_STATE_DIR", &state_str)])?;
            assert_decision(&sv, "continue", "stop continuation")?;
        }
        let sp_cap = json!({
            "cwd": tmp_cwd,
            "conversationId": conv_id,
            "continuationActive": true,
            "terminationReason": "NO_TOOL_CALL"
        })
        .to_string();
        let (_, sv_cap) = invoke_hook(&hooks_bin, "stop", &sp_cap, &[("QME_STOP_STATE_DIR", &state_str)])?;
        if sv_cap != json!({}) {
            return Err(format!("expected stop cap {{}}, got {sv_cap}"));
        }

        let sp_cancel = json!({
            "cwd": tmp_cwd,
            "conversationId": "m0-demo-cancel",
            "continuationActive": false,
            "terminationReason": "USER_CANCELED"
        })
        .to_string();
        let (_, sv_cancel) = invoke_hook(&hooks_bin, "stop", &sp_cancel, &[("QME_STOP_STATE_DIR", &state_str)])?;
        if sv_cancel != json!({}) {
            return Err(format!("expected USER_CANCELED bypass {{}}, got {sv_cancel}"));
        }
        Ok(())
    })();
    let _ = fs::remove_dir_all(&tmp_ws);
    stop_result?;
    println!("  7. [STOP  exit=0] `Stop` gate on temp `proofs/Unfinished.lean` -> CONTINUE x3, CAPPED at 3 (`{{}}`), `USER_CANCELED` immediate bypass (`{{}}`)");

    // 8. ALLOW: clean Rust write outside protected/frozen paths
    let s8 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_file",
            "args": {
                "Path": "crates/qme-core/src/clean_demo.rs",
                "CodeContent": "pub fn square(x: u64) -> u64 { x * x }\n"
            }
        }
    })
    .to_string();
    let (c8, v8) = invoke_hook(&hooks_bin, "pre-tool-use", &s8, &[("QME_ENFORCE_FROZEN", "1")])?;
    assert_decision(&v8, "allow", "clean rust write")?;
    println!("  8. [ALLOW exit={c8}] clean Rust write outside frozen paths -> {v8}");

    Ok(())
}

fn assert_decision(val: &Value, expected: &str, label: &str) -> Result<(), String> {
    let actual = val.get("decision").and_then(Value::as_str).unwrap_or("<none>");
    if actual != expected {
        return Err(format!(
            "hook demo `{label}` expected decision `{expected}`, got `{actual}` (payload: {val})"
        ));
    }
    Ok(())
}

fn run_core_invariants_demo() -> Result<qme_core::zoom::VerifiedZoomChain, String> {
    println!("[Part 2] Live Core-QME Calculus, Salsa InfoTree, & Fail-Closed SMT Demos");

    // 2.1 QTT 5-Point Semiring
    let add_1_w = Grade::One.add(Grade::Omega);
    let mul_a_r = Grade::Aff.mul(Grade::Rel);
    let zero_for_one = Grade::sub_usage_allows(Grade::Zero, Grade::One);
    if add_1_w != Grade::Rel || mul_a_r != Grade::Omega || zero_for_one {
        return Err("QTT semiring invariant check failed".to_string());
    }
    println!(
        "  - QTT 5-Point Semiring  : 1 + omega = {add_1_w} (OK), Aff * Rel = {mul_a_r} (OK), supply 0 -> demand 1 = {zero_for_one} (REJECTED)"
    );

    // 2.2 OxCaml 3-Axis Mode Duality
    let unique_g = Mode::unique_global();
    let shared_g = Mode::global_shared();
    check_mode_weakening("buf", unique_g, shared_g).map_err(|e| e.to_string())?;
    let mut_aliased = check_in_place_mutation("buf", shared_g);
    let dup_once = check_duplication("tx", Mode::linear_handle());
    let esc_local = check_region_escape("slot_ref", Mode::unique_local(), Locality::Global, "return");
    if mut_aliased.is_ok() || dup_once.is_ok() || esc_local.is_ok() {
        return Err("OxCaml mode duality invariant check failed".to_string());
    }
    println!(
        "  - OxCaml 3-Axis Modes   : unique->aliased OK | mutate aliased REJECTED | dup once REJECTED | local->global REJECTED"
    );

    // 2.3 Control-Flow Linearity (F°_eff)
    let live_tx = vec![LiveBinding::new("tx", Mode::linear_handle(), Grade::One, false)];
    let live_tx_deferred = vec![LiveBinding::new("tx", Mode::linear_handle(), Grade::One, true)];
    check_continuation_capture(ControlFlowLinearity::LinearOneShot, &live_tx)
        .map_err(|e| e.to_string())?;
    let multi_err = check_continuation_capture(ControlFlowLinearity::Multishot, &live_tx_deferred);
    let abort_no_defer =
        check_continuation_capture(ControlFlowLinearity::AbortiveOneShot, &live_tx);
    let abort_with_defer =
        check_continuation_capture(ControlFlowLinearity::AbortiveOneShot, &live_tx_deferred);
    if multi_err.is_ok() || abort_no_defer.is_ok() || abort_with_defer.is_err() {
        return Err("Control-Flow Linearity invariant check failed".to_string());
    }
    println!(
        "  - Control-Flow Linearity: LinearOneShot+once OK | Multishot+once REJECTED | Abortive w/o defer REJECTED | Abortive+defer OK"
    );

    // 2.4 CBPV Fire Triangle & Grade-0 Obs_0 Erasure
    let eff_idx = check_dependent_index("perform choice.flip()", TermKind::EffectfulComp, Universe::Exec);
    let obs_to_prop = check_universe_flow(Universe::Obs0, Universe::Prop0, "widget -> proof");
    let obs_to_exec = check_universe_flow(Universe::Obs0, Universe::Exec, "probe -> branch");
    if eff_idx.is_ok() || obs_to_prop.is_ok() || obs_to_exec.is_ok() {
        return Err("CBPV Fire Triangle / Obs_0 isolation check failed".to_string());
    }
    let prog = CoreExpr::Seq(
        Box::new(CoreExpr::ObsView {
            label: "mode_graph".to_string(),
            inspected: Box::new(CoreExpr::Int(7)),
        }),
        Box::new(CoreExpr::Add(Box::new(CoreExpr::Int(19)), Box::new(CoreExpr::Int(23)))),
    );
    let erased = erase_grade0(&prog);
    if contains_grade0_nodes(&erased) || eval_pure(&prog) != Ok(RuntimeVal::Int(42)) || eval_pure(&erased) != Ok(RuntimeVal::Int(42)) {
        return Err("Grade-0 erasure commutation check failed".to_string());
    }
    println!(
        "  - CBPV & Grade-0 Obs_0  : effectful index REJECTED | Obs_0->Prop_0 REJECTED | Obs_0->Exec REJECTED | erase(Obs_0)->() preserves val=42"
    );

    // 2.5 Verified Semantic Zoom
    let mut bad_launder = canonical_m3_channel_zoom_edges();
    bad_launder[0].proven_badge = LivenessBadge::Ti;
    bad_launder[0].claimed_badge = LivenessBadge::Ti;
    let launder_res = verify_zoom_chain(bad_launder, LivenessBadge::Live, true);

    let mut bad_once = canonical_m3_channel_zoom_edges();
    bad_once[1].mode_boundaries[1].high_mode = None;
    let once_res = verify_zoom_edge(bad_once[1].clone());

    let mut bad_eff = canonical_m3_channel_zoom_edges();
    bad_eff[2].effect_boundaries[0].outer_context_cannot_intercept = false;
    let eff_res = verify_zoom_edge(bad_eff[2].clone());

    let valid_chain =
        verify_zoom_chain(canonical_m3_channel_zoom_edges(), LivenessBadge::Live, true)
            .map_err(|e| e.to_string())?;
    if launder_res.is_ok() || once_res.is_ok() || eff_res.is_ok() {
        return Err("Semantic Zoom negative checks failed".to_string());
    }
    println!(
        "  - Verified Semantic Zoom: TI-under-LIVE REJECTED | un-discharged `once` collapse REJECTED | non-ctx-local collapse REJECTED | L0<=L1(TS)<=L2(LIVE)<=L3(LIVE) VERIFIED ({})",
        valid_chain.composite_badge()
    );

    // 2.6 qme-salsa Content-Addressed InfoTree
    let mut db = ContentAddressedDb::new();
    db.set_definition("send", "fn send(tx: once Sender<T>, v: T) -> ()");
    db.set_definition("recv", "fn recv(rx: once Receiver<T>) -> Option<T>");
    let mk_node = |s: &str| {
        vec![InfoNode {
            symbol: s.to_string(),
            type_summary: "ChannelOp".to_string(),
            grade: Grade::One,
            mode: Mode::linear_handle(),
            effect_row: vec!["Yield".to_string()],
            smt_status: "Verified".to_string(),
        }]
    };
    let _ = db.query_info_tree("send", |_| mk_node("send"));
    let _ = db.query_info_tree("recv", |_| mk_node("recv"));
    // Edit unrelated `recv` -> `send` recompute count MUST stay 1 (0 spurious invalidations!)
    db.set_definition("recv", "fn recv(rx: once Receiver<T>) -> Option<T> { /* edited */ }");
    let _ = db.query_info_tree("send", |_| mk_node("send"));
    let _ = db.query_info_tree("recv", |_| mk_node("recv"));
    if db.recompute_count("send") != 1 || db.recompute_count("recv") != 2 {
        return Err("qme-salsa content-addressed cache check failed".to_string());
    }
    println!(
        "  - qme-salsa InfoTree    : edited `recv` -> `send` recomputes={} (0 spurious invalidations, cache_hits={})",
        db.recompute_count("send"),
        db.cache_hits()
    );

    // 2.7 qme-smt Fail-Closed Proof-Checker Kernel
    let formula = CnfFormula::new(vec![
        Clause::new(vec![Literal::pos(1)]),
        Clause::new(vec![Literal::neg(1), Literal::pos(2)]),
        Clause::new(vec![Literal::neg(2)]),
    ]);
    let valid_proof = ResolutionProof {
        steps: vec![
            ResolutionStep {
                left_idx: 0,
                right_idx: 1,
                pivot_var: 1,
                resolvent: Clause::new(vec![Literal::pos(2)]),
            },
            ResolutionStep {
                left_idx: 3,
                right_idx: 2,
                pivot_var: 2,
                resolvent: Clause::empty(),
            },
        ],
    };
    let tampered_proof = ResolutionProof {
        steps: vec![ResolutionStep {
            left_idx: 0,
            right_idx: 1,
            pivot_var: 1,
            resolvent: Clause::empty(),
        }],
    };
    let ok_verdict = kernel::verify_resolution_proof(
        &formula,
        &valid_proof,
        SmtTelemetry::new("oxiz-lrat-kernel", 8, 0),
    );
    let bad_verdict = kernel::verify_resolution_proof(
        &formula,
        &tampered_proof,
        SmtTelemetry::new("oxiz-untrusted", 2, 1),
    );
    let cert_hash = match ok_verdict {
        SmtVerdict::Verified(cert) => cert.formula_sha256()[..12].to_string(),
        other => return Err(format!("expected Verified(ProofCert), got {other:?}")),
    };
    if !matches!(bad_verdict, SmtVerdict::Unknown(_)) {
        return Err("tampered SMT proof was not downgraded to Unknown".to_string());
    }
    println!(
        "  - qme-smt Proof Kernel  : valid CNF refutation -> Verified(ProofCert sha={cert_hash}..) | tampered proof -> Unknown (FAIL-CLOSED)"
    );

    Ok(valid_chain)
}

fn write_html_snapshot(
    verified_chain: &qme_core::zoom::VerifiedZoomChain,
    html_out: &Path,
) -> Result<(), String> {
    println!("[Part 3] Pure-Rust Grade-0 (Obs_0) HTML/SVG Snapshot (`qme-viz`)");
    let html = render_m0_demo_html(verified_chain);
    if let Some(parent) = html_out.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory {}: {e}", parent.display()))?;
    }
    fs::write(html_out, html.as_bytes())
        .map_err(|e| format!("failed to write {}: {e}", html_out.display()))?;
    println!(
        "  - Wrote self-contained pure-Rust HTML/SVG snapshot: {} ({} bytes)",
        html_out.display(),
        html.len()
    );
    Ok(())
}
