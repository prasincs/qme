//! End-to-end integration tests for the Pure-Rust `rmcp` MCP Server (`qme-harness mcp-serve`)
//! and the Pure-Rust `agent-client-protocol` ACP Bridge (`qme-harness acp-bridge`).

#![forbid(unsafe_code)]

use qme_harness::acp::{AcpBridge, AcpSubprocessClient};
use qme_harness::mcp::serve_mcp_on_io;
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader as TokioBufReader};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn harness_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_qme-harness"))
}

const VALID_QME_SRC: &str = r#"
fn compute() -> Int {
    let a = 19;
    let b = 23;
    obs { #probe(a); }
    return a + b;
}
"#;

const INVALID_QME_SRC: &str = r#"
fn double_use(tx: 1 once unique Int) -> Int {
    let a = tx;
    let b = tx;
    return a + b;
}
"#;

/// Full in-process `rmcp` protocol test over async duplex pipes verifying:
/// `initialize` -> `notifications/initialized` -> `tools/list` (all 5 Core-QME tools) ->
/// `tools/call` (`qme_check` on valid & invalid `.qme`, `qme_eval`, and `qme_viz_svg`).
#[tokio::test]
async fn mcp_in_process_initialize_list_and_call_tools_end_to_end() {
    let (client_io, server_io) = tokio::io::duplex(256 * 1024);
    let (server_read, server_write) = tokio::io::split(server_io);
    let (client_read, mut client_write) = tokio::io::split(client_io);

    let root = repo_root();
    let server_task = tokio::spawn(async move { serve_mcp_on_io(root, server_read, server_write).await });

    let mut reader = TokioBufReader::new(client_read);

    async fn send_and_recv(
        writer: &mut tokio::io::WriteHalf<tokio::io::DuplexStream>,
        reader: &mut TokioBufReader<tokio::io::ReadHalf<tokio::io::DuplexStream>>,
        msg: Value,
    ) -> Value {
        let line = format!("{msg}\n");
        writer.write_all(line.as_bytes()).await.expect("write msg");
        writer.flush().await.expect("flush msg");

        let mut resp_line = String::new();
        loop {
            resp_line.clear();
            let n = reader.read_line(&mut resp_line).await.expect("read line");
            assert!(n > 0, "unexpected EOF waiting for MCP response");
            let val: Value = serde_json::from_str(resp_line.trim()).expect("parse MCP JSON");
            if val.get("id").is_some() {
                return val;
            }
        }
    }

    // 1. initialize
    let init_resp = send_and_recv(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2025-03-26",
                "capabilities": {},
                "clientInfo": { "name": "qme-test-client", "version": "0.1.0" }
            }
        }),
    )
    .await;
    assert!(
        init_resp.get("error").is_none(),
        "initialize failed: {init_resp}"
    );
    assert_eq!(init_resp["result"]["serverInfo"]["name"], "qme-harness");
    assert!(init_resp["result"]["capabilities"]["tools"].is_object());

    // 2. notifications/initialized
    let notif = format!(
        "{}\n",
        json!({
            "jsonrpc": "2.0",
            "method": "notifications/initialized"
        })
    );
    client_write
        .write_all(notif.as_bytes())
        .await
        .expect("write initialized notif");
    client_write.flush().await.expect("flush initialized notif");

    // 3. tools/list — must expose all 5 Core-QME tools
    let list_resp = send_and_recv(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "tools/list",
            "params": {}
        }),
    )
    .await;
    assert!(
        list_resp.get("error").is_none(),
        "tools/list failed: {list_resp}"
    );
    let tools = list_resp["result"]["tools"]
        .as_array()
        .expect("tools array");
    let names: Vec<&str> = tools
        .iter()
        .filter_map(|t| t["name"].as_str())
        .collect();
    for expected in [
        "qme_check",
        "qme_eval",
        "qme_viz_svg",
        "qme_gate1",
        "qme_gate2",
    ] {
        assert!(
            names.contains(&expected),
            "missing MCP tool `{expected}` in {names:?}"
        );
    }

    // 4. tools/call -> qme_check (valid .qme)
    let chk_valid_resp = send_and_recv(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "qme_check",
                "arguments": { "source": VALID_QME_SRC }
            }
        }),
    )
    .await;
    assert!(chk_valid_resp.get("error").is_none());
    let chk_valid_text = chk_valid_resp["result"]["content"][0]["text"]
        .as_str()
        .expect("qme_check text content");
    let chk_valid_json: Value = serde_json::from_str(chk_valid_text).expect("qme_check json");
    assert_eq!(chk_valid_json["ok"], true);
    assert_eq!(chk_valid_json["diagnostic_count"], 0);
    assert_eq!(chk_valid_json["report"]["functions"].as_array().unwrap().len(), 1);
    assert_eq!(chk_valid_json["report"]["debug_zooms"].as_array().unwrap().len(), 1);

    // 5. tools/call -> qme_check (invalid .qme with once double-use)
    let chk_invalid_resp = send_and_recv(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "qme_check",
                "arguments": { "source": INVALID_QME_SRC }
            }
        }),
    )
    .await;
    assert!(chk_invalid_resp.get("error").is_none());
    let chk_invalid_text = chk_invalid_resp["result"]["content"][0]["text"]
        .as_str()
        .expect("qme_check invalid text");
    let chk_invalid_json: Value = serde_json::from_str(chk_invalid_text).expect("invalid json");
    assert_eq!(chk_invalid_json["ok"], false);
    assert!(
        chk_invalid_json["diagnostic_count"]
            .as_u64()
            .unwrap_or(0)
            >= 1
    );

    // 6. tools/call -> qme_eval (verifies Grade-0 Obs_0 erasure equivalence)
    let eval_resp = send_and_recv(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "qme_eval",
                "arguments": { "source": VALID_QME_SRC, "fn_name": "compute" }
            }
        }),
    )
    .await;
    assert!(eval_resp.get("error").is_none());
    let eval_json: Value = serde_json::from_str(
        eval_resp["result"]["content"][0]["text"]
            .as_str()
            .expect("eval text"),
    )
    .expect("eval json");
    assert_eq!(eval_json["ok"], true);
    assert_eq!(eval_json["results"][0]["original_value"], "42");
    assert_eq!(eval_json["results"][0]["erased_value"], "42");
    assert_eq!(eval_json["results"][0]["erasure_equivalent"], true);

    // 7. tools/call -> qme_viz_svg (verifies ADR-015 SHARED collapsing & deterministic SVG/HTML)
    let viz_resp = send_and_recv(
        &mut client_write,
        &mut reader,
        json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": {
                "name": "qme_viz_svg",
                "arguments": {
                    "source": VALID_QME_SRC,
                    "title": "compute.qme",
                    "collapse_trivial_shared": true,
                    "include_html": true
                }
            }
        }),
    )
    .await;
    assert!(viz_resp.get("error").is_none());
    let viz_json: Value = serde_json::from_str(
        viz_resp["result"]["content"][0]["text"]
            .as_str()
            .expect("viz text"),
    )
    .expect("viz json");
    assert_eq!(viz_json["ok"], true);
    assert_eq!(viz_json["collapsed_shared_count"], 2);
    assert!(
        viz_json["mode_graph_svg"]
            .as_str()
            .unwrap()
            .starts_with("<svg ")
    );
    assert!(
        viz_json["report_html"]
            .as_str()
            .unwrap()
            .starts_with("<!DOCTYPE html>")
    );

    drop(client_write);
    drop(reader);
    let server_res = server_task.await.expect("join mcp server task");
    assert!(server_res.is_ok(), "MCP server returned error: {server_res:?}");
}

/// Real OS-pipe stdio test spawning `qme-harness mcp-serve` and verifying JSON-RPC framing.
#[test]
fn mcp_serve_subprocess_stdio_round_trip() {
    let mut child = Command::new(harness_bin())
        .arg("mcp-serve")
        .current_dir(repo_root())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn qme-harness mcp-serve");

    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let mut reader = BufReader::new(stdout);

    let init = json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "initialize",
        "params": {
            "protocolVersion": "2025-03-26",
            "capabilities": {},
            "clientInfo": { "name": "stdio-test", "version": "0.1.0" }
        }
    });
    writeln!(stdin, "{init}").expect("write init");
    stdin.flush().expect("flush init");

    let mut line = String::new();
    reader.read_line(&mut line).expect("read init resp");
    let init_val: Value = serde_json::from_str(line.trim()).expect("parse init resp");
    assert_eq!(init_val["id"], 10);
    assert_eq!(init_val["result"]["serverInfo"]["name"], "qme-harness");

    writeln!(
        stdin,
        "{}",
        json!({ "jsonrpc": "2.0", "method": "notifications/initialized" })
    )
    .expect("write initialized");
    writeln!(
        stdin,
        "{}",
        json!({ "jsonrpc": "2.0", "id": 11, "method": "tools/list", "params": {} })
    )
    .expect("write tools/list");
    stdin.flush().expect("flush");

    line.clear();
    reader.read_line(&mut line).expect("read tools/list resp");
    let list_val: Value = serde_json::from_str(line.trim()).expect("parse tools/list resp");
    assert_eq!(list_val["id"], 11);
    assert_eq!(list_val["result"]["tools"].as_array().unwrap().len(), 5);

    drop(stdin);
    let status = child.wait().expect("wait mcp-serve");
    assert!(
        status.success(),
        "qme-harness mcp-serve exited with non-zero status: {status}"
    );
}

/// Tests standalone `AcpBridge` stream handling over in-memory buffers including
/// `initialize`, `session/new`, `session/prompt` (JSON directive + slash commands), `session/cancel`,
/// and error handling.
#[test]
fn acp_in_memory_stream_round_trip() {
    let input = [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": 1}}).to_string(),
        json!({"jsonrpc": "2.0", "id": 2, "method": "session/new", "params": {"cwd": ".", "mcpServers": []}}).to_string(),
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "session/prompt",
            "params": {
                "sessionId": "qme-acp-session-1",
                "prompt": [{
                    "type": "text",
                    "text": json!({"tool": "qme_eval", "args": {"source": VALID_QME_SRC, "fn_name": "compute"}}).to_string()
                }]
            }
        })
        .to_string(),
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "session/prompt",
            "params": {
                "sessionId": "qme-acp-session-1",
                "prompt": [{
                    "type": "text",
                    "text": format!("/viz {VALID_QME_SRC}")
                }]
            }
        })
        .to_string(),
        json!({
            "jsonrpc": "2.0",
            "method": "session/cancel",
            "params": { "sessionId": "qme-acp-session-1" }
        })
        .to_string(),
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "session/prompt",
            "params": {
                "sessionId": "qme-acp-session-1",
                "prompt": [{ "type": "text", "text": "/check fn a() -> Int { return 1; }" }]
            }
        })
        .to_string(),
        json!({"jsonrpc": "2.0", "id": 6, "method": "unknown/method", "params": {}}).to_string(),
    ]
    .join("\n")
        + "\n";

    let mut out_bytes = Vec::new();
    let mut bridge = AcpBridge::new(repo_root());
    bridge
        .serve_stream(input.as_bytes(), &mut out_bytes)
        .expect("serve ACP stream");

    let out_str = String::from_utf8(out_bytes).expect("valid utf8");
    let msgs: Vec<Value> = out_str
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid JSON line"))
        .collect();

    // Expected: init resp, session/new resp, eval update + resp, viz update + resp, cancelled resp, method-not-found resp = 8 msgs
    assert_eq!(msgs.len(), 8, "unexpected ACP message count: {msgs:#?}");
    assert_eq!(msgs[0]["result"]["protocolVersion"], 1);
    assert_eq!(msgs[1]["result"]["sessionId"], "qme-acp-session-1");

    // Eval notification payload
    assert_eq!(msgs[2]["method"], "session/update");
    let eval_chunk_text = msgs[2]["params"]["update"]["content"]["text"]
        .as_str()
        .expect("eval chunk text");
    let eval_chunk: Value = serde_json::from_str(eval_chunk_text).expect("eval chunk json");
    assert_eq!(eval_chunk["tool"], "qme_eval");
    assert_eq!(eval_chunk["ok"], true);
    assert_eq!(eval_chunk["result"]["results"][0]["erased_value"], "42");
    assert_eq!(msgs[3]["result"]["stopReason"], "end_turn");

    // Viz notification payload
    assert_eq!(msgs[4]["method"], "session/update");
    let viz_chunk_text = msgs[4]["params"]["update"]["content"]["text"]
        .as_str()
        .expect("viz chunk text");
    let viz_chunk: Value = serde_json::from_str(viz_chunk_text).expect("viz chunk json");
    assert_eq!(viz_chunk["tool"], "qme_viz_svg");
    assert!(
        viz_chunk["result"]["mode_graph_svg"]
            .as_str()
            .unwrap()
            .starts_with("<svg ")
    );
    assert_eq!(msgs[5]["result"]["stopReason"], "end_turn");

    // Cancelled turn
    assert_eq!(msgs[6]["id"], 5);
    assert_eq!(msgs[6]["result"]["stopReason"], "cancelled");

    // Unknown method
    assert_eq!(msgs[7]["id"], 6);
    assert_eq!(msgs[7]["error"]["code"], -32601);
}

/// Real OS-pipe subprocess test using `AcpSubprocessClient` against `qme-harness acp-bridge`.
#[test]
fn acp_subprocess_client_talks_to_acp_bridge_over_real_stdio() {
    let bin = harness_bin();
    let mut client = AcpSubprocessClient::spawn(
        bin.to_str().expect("bin utf8"),
        &["acp-bridge".to_string()],
        &repo_root(),
    )
    .expect("spawn acp-bridge subprocess");

    let (_, init_resp) = client
        .call("initialize", json!({ "protocolVersion": 1 }))
        .expect("initialize");
    assert!(init_resp.error.is_none());
    assert_eq!(
        init_resp.result.as_ref().unwrap()["agentInfo"]["name"],
        "qme-harness-acp"
    );

    let (_, new_resp) = client
        .call("session/new", json!({ "cwd": ".", "mcpServers": [] }))
        .expect("session/new");
    let sid = new_resp.result.as_ref().unwrap()["sessionId"]
        .as_str()
        .expect("sessionId")
        .to_string();

    let (notifs, prompt_resp) = client
        .call(
            "session/prompt",
            json!({
                "sessionId": sid,
                "prompt": [{
                    "type": "text",
                    "text": format!("/check {INVALID_QME_SRC}")
                }]
            }),
        )
        .expect("session/prompt");
    assert_eq!(notifs.len(), 1);
    assert_eq!(notifs[0]["method"], "session/update");
    let payload: Value = serde_json::from_str(
        notifs[0]["params"]["update"]["content"]["text"]
            .as_str()
            .expect("update text"),
    )
    .expect("update json");
    assert_eq!(payload["tool"], "qme_check");
    assert_eq!(payload["result"]["ok"], false);
    assert_eq!(
        prompt_resp.result.as_ref().unwrap()["stopReason"],
        "end_turn"
    );

    client
        .notify("session/cancel", json!({ "sessionId": sid }))
        .expect("cancel notification");

    let (_, cancel_resp) = client
        .call(
            "session/prompt",
            json!({
                "sessionId": sid,
                "prompt": [{ "type": "text", "text": "/check fn x() -> Int { return 1; }" }]
            }),
        )
        .expect("cancelled prompt");
    assert_eq!(
        cancel_resp.result.as_ref().unwrap()["stopReason"],
        "cancelled"
    );

    let exit_code = client.shutdown().expect("shutdown acp-bridge");
    assert_eq!(exit_code, Some(0));
}
