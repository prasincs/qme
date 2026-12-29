//! Pure-Rust Agent Client Protocol (ACP) JSON-RPC 2.0 Stdio Bridge (`qme-harness acp-bridge`).
//!
//! Uses official `agent-client-protocol 5.10.0` (`default-features = false`) v1 schema types
//! (`InitializeRequest`, `InitializeResponse`, `NewSessionRequest`, `NewSessionResponse`,
//! `PromptRequest`, `PromptResponse`, `CancelNotification`, `SessionNotification`, `SessionUpdate`,
//! `ContentBlock`, `StopReason`) with zero Antigravity lock-in.
//!
//! Supports two modes:
//! 1. **Standalone ACP Agent Server (`qme-harness acp-bridge`)**: speaks newline-delimited
//!    JSON-RPC 2.0 over stdin/stdout implementing `initialize`, `session/new`, `session/prompt`,
//!    and `session/cancel`, dispatching prompts to Core-QME tools (`qme_check`, `qme_eval`,
//!    `qme_viz_svg`, `qme_gate1`, `qme_gate2`) and streaming `session/update` chunks.
//! 2. **Generic ACP Subprocess Client (`qme-harness acp-bridge --client <cmd> [args...]`)**:
//!    spawns any ACP-compliant agent subprocess (e.g. `agy acp` or another local ACP agent) over
//!    stdio pipes with zero vendor lock-in.

use crate::mcp::dispatch_tool_json;
use agent_client_protocol::schema::ProtocolVersion;
use agent_client_protocol::v1::schema::{
    AgentCapabilities, CancelNotification, ContentBlock, ContentChunk, Implementation,
    InitializeRequest, InitializeResponse, NewSessionRequest, NewSessionResponse, PromptRequest,
    PromptResponse, SessionId, SessionNotification, SessionUpdate, StopReason, TextContent,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

/// JSON-RPC 2.0 request/notification envelope.
#[derive(Debug, Clone, Deserialize)]
struct JsonRpcIncoming {
    #[serde(default)]
    jsonrpc: Option<String>,
    #[serde(default)]
    id: Option<Value>,
    method: String,
    #[serde(default)]
    params: Value,
}

/// JSON-RPC 2.0 response envelope.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JsonRpcResponse {
    pub jsonrpc: String,
    pub id: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<JsonRpcError>,
}

/// JSON-RPC 2.0 error object.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JsonRpcError {
    pub code: i32,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
}

/// JSON-RPC 2.0 notification envelope (no `id`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JsonRpcNotification {
    pub jsonrpc: String,
    pub method: String,
    pub params: Value,
}

/// Tracked ACP session state.
#[derive(Debug, Clone)]
pub struct AcpSessionState {
    pub session_id: String,
    pub cwd: PathBuf,
    pub cancelled: bool,
    pub prompt_count: u64,
}

/// Structured tool invocation parsed from an ACP prompt text block.
#[derive(Debug, Clone, Deserialize)]
struct PromptToolDirective {
    tool: String,
    #[serde(default)]
    args: Value,
}

/// Stateful pure-Rust ACP JSON-RPC 2.0 bridge handling `initialize`, `session/new`,
/// `session/prompt`, and `session/cancel`.
pub struct AcpBridge {
    repo_root: PathBuf,
    next_session_seq: u64,
    sessions: BTreeMap<String, AcpSessionState>,
}

impl AcpBridge {
    pub fn new(repo_root: PathBuf) -> Self {
        Self {
            repo_root,
            next_session_seq: 0,
            sessions: BTreeMap::new(),
        }
    }

    /// Returns a snapshot of tracked sessions (for inspection and testing).
    pub fn sessions(&self) -> &BTreeMap<String, AcpSessionState> {
        &self.sessions
    }

    /// Processes a single JSON-RPC 2.0 line and returns zero or more outbound JSON-RPC messages
    /// (e.g. `session/update` notifications followed by the response for requests).
    pub fn handle_line(&mut self, line: &str) -> Vec<Value> {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            return Vec::new();
        }

        let incoming: JsonRpcIncoming = match serde_json::from_str(trimmed) {
            Ok(req) => req,
            Err(err) => {
                return vec![error_response(
                    Value::Null,
                    -32700,
                    format!("Parse error: {err}"),
                )];
            }
        };

        if let Some(ver) = incoming.jsonrpc.as_deref()
            && ver != "2.0"
        {
            return incoming
                .id
                .map(|id| {
                    vec![error_response(
                        id,
                        -32600,
                        format!("Unsupported jsonrpc version `{ver}` (expected `2.0`)"),
                    )]
                })
                .unwrap_or_default();
        }

        match incoming.method.as_str() {
            "initialize" => self.handle_initialize(incoming.id, incoming.params),
            "session/new" => self.handle_session_new(incoming.id, incoming.params),
            "session/prompt" => self.handle_session_prompt(incoming.id, incoming.params),
            "session/cancel" => self.handle_session_cancel(incoming.id, incoming.params),
            "notifications/initialized" => Vec::new(),
            other => incoming
                .id
                .map(|id| {
                    vec![error_response(
                        id,
                        -32601,
                        format!("Method not found: `{other}`"),
                    )]
                })
                .unwrap_or_default(),
        }
    }

    fn handle_initialize(&mut self, id: Option<Value>, params: Value) -> Vec<Value> {
        let Some(req_id) = id else {
            return Vec::new();
        };
        let _req: InitializeRequest = match serde_json::from_value(params) {
            Ok(r) => r,
            Err(err) => {
                return vec![error_response(
                    req_id,
                    -32602,
                    format!("Invalid `initialize` params: {err}"),
                )];
            }
        };

        let resp = InitializeResponse::new(ProtocolVersion::V1)
            .agent_capabilities(AgentCapabilities::default())
            .agent_info(
                Implementation::new("qme-harness-acp", env!("CARGO_PKG_VERSION"))
                    .title("Core-QME Pure-Rust ACP Bridge"),
            );

        match serde_json::to_value(&resp) {
            Ok(val) => vec![ok_response(req_id, val)],
            Err(err) => vec![error_response(
                req_id,
                -32603,
                format!("Failed to serialize InitializeResponse: {err}"),
            )],
        }
    }

    fn handle_session_new(&mut self, id: Option<Value>, params: Value) -> Vec<Value> {
        let Some(req_id) = id else {
            return Vec::new();
        };
        let req: NewSessionRequest = match serde_json::from_value(params) {
            Ok(r) => r,
            Err(err) => {
                return vec![error_response(
                    req_id,
                    -32602,
                    format!("Invalid `session/new` params: {err}"),
                )];
            }
        };

        self.next_session_seq += 1;
        let sid_str = format!("qme-acp-session-{}", self.next_session_seq);
        let cwd = if req.cwd.as_os_str().is_empty() {
            self.repo_root.clone()
        } else {
            req.cwd
        };
        self.sessions.insert(
            sid_str.clone(),
            AcpSessionState {
                session_id: sid_str.clone(),
                cwd,
                cancelled: false,
                prompt_count: 0,
            },
        );

        let resp = NewSessionResponse::new(SessionId::new(sid_str));
        match serde_json::to_value(&resp) {
            Ok(val) => vec![ok_response(req_id, val)],
            Err(err) => vec![error_response(
                req_id,
                -32603,
                format!("Failed to serialize NewSessionResponse: {err}"),
            )],
        }
    }

    fn handle_session_cancel(&mut self, id: Option<Value>, params: Value) -> Vec<Value> {
        let notif: CancelNotification = match serde_json::from_value(params) {
            Ok(n) => n,
            Err(err) => {
                return id
                    .map(|req_id| {
                        vec![error_response(
                            req_id,
                            -32602,
                            format!("Invalid `session/cancel` params: {err}"),
                        )]
                    })
                    .unwrap_or_default();
            }
        };

        let sid = notif.session_id.0.as_ref();
        if let Some(session) = self.sessions.get_mut(sid) {
            session.cancelled = true;
            if let Some(req_id) = id {
                return vec![ok_response(
                    req_id,
                    json!({ "cancelled": true, "sessionId": sid }),
                )];
            }
            return Vec::new();
        }

        id.map(|req_id| {
            vec![error_response(
                req_id,
                -32602,
                format!("Unknown ACP sessionId `{sid}`"),
            )]
        })
        .unwrap_or_default()
    }

    fn handle_session_prompt(&mut self, id: Option<Value>, params: Value) -> Vec<Value> {
        let Some(req_id) = id else {
            return Vec::new();
        };
        let req: PromptRequest = match serde_json::from_value(params) {
            Ok(r) => r,
            Err(err) => {
                return vec![error_response(
                    req_id,
                    -32602,
                    format!("Invalid `session/prompt` params: {err}"),
                )];
            }
        };

        let sid = req.session_id.0.as_ref().to_string();
        let Some(session) = self.sessions.get_mut(&sid) else {
            return vec![error_response(
                req_id,
                -32602,
                format!("Unknown ACP sessionId `{sid}`"),
            )];
        };

        if session.cancelled {
            session.cancelled = false;
            let resp = PromptResponse::new(StopReason::Cancelled);
            return match serde_json::to_value(&resp) {
                Ok(val) => vec![ok_response(req_id, val)],
                Err(err) => vec![error_response(
                    req_id,
                    -32603,
                    format!("Failed to serialize cancelled PromptResponse: {err}"),
                )],
            };
        }

        session.prompt_count += 1;

        let prompt_text = extract_prompt_text(&req.prompt);
        let (tool_name, tool_args) = parse_prompt_dispatch(&prompt_text);
        let outcome = dispatch_tool_json(&self.repo_root, &tool_name, tool_args);

        let chunk_payload = match outcome {
            Ok(result_val) => json!({
                "tool": tool_name,
                "ok": true,
                "result": result_val,
            }),
            Err(err_msg) => json!({
                "tool": tool_name,
                "ok": false,
                "error": err_msg,
            }),
        };

        let update_notif = SessionNotification::new(
            SessionId::new(sid),
            SessionUpdate::AgentMessageChunk(ContentChunk::new(ContentBlock::Text(
                TextContent::new(chunk_payload.to_string()),
            ))),
        );

        let mut outbound = Vec::with_capacity(2);
        if let Ok(notif_params) = serde_json::to_value(&update_notif) {
            outbound.push(json!({
                "jsonrpc": "2.0",
                "method": "session/update",
                "params": notif_params,
            }));
        }

        let resp = PromptResponse::new(StopReason::EndTurn);
        match serde_json::to_value(&resp) {
            Ok(val) => outbound.push(ok_response(req_id, val)),
            Err(err) => outbound.push(error_response(
                req_id,
                -32603,
                format!("Failed to serialize PromptResponse: {err}"),
            )),
        }
        outbound
    }

    /// Runs the ACP JSON-RPC 2.0 loop over arbitrary line-oriented reader & writer streams.
    pub fn serve_stream<R: BufRead, W: Write>(
        &mut self,
        mut reader: R,
        mut writer: W,
    ) -> Result<(), String> {
        let mut line = String::new();
        loop {
            line.clear();
            let bytes = reader
                .read_line(&mut line)
                .map_err(|e| format!("ACP stream read error: {e}"))?;
            if bytes == 0 {
                break;
            }
            for msg in self.handle_line(&line) {
                let encoded = serde_json::to_string(&msg)
                    .map_err(|e| format!("ACP JSON encode error: {e}"))?;
                writeln!(writer, "{encoded}")
                    .map_err(|e| format!("ACP stream write error: {e}"))?;
            }
            writer
                .flush()
                .map_err(|e| format!("ACP stream flush error: {e}"))?;
        }
        Ok(())
    }
}

fn extract_prompt_text(blocks: &[ContentBlock]) -> String {
    let mut parts = Vec::new();
    for block in blocks {
        if let ContentBlock::Text(t) = block {
            parts.push(t.text.as_str());
        }
    }
    parts.join("\n")
}

/// Parses an ACP prompt into `(tool_name, tool_args)`.
///
/// Accepts:
/// 1. Explicit JSON tool call directive: `{"tool": "qme_check", "args": {"source": "..."}}`
/// 2. Slash-command shorthand: `/check <src>`, `/eval <src>`, `/viz <src>`, `/gate1`, `/gate2`
/// 3. Raw `.qme` source code (defaults to `qme_check`)
pub fn parse_prompt_dispatch(prompt_text: &str) -> (String, Value) {
    let trimmed = prompt_text.trim();
    if trimmed.starts_with('{')
        && let Ok(directive) = serde_json::from_str::<PromptToolDirective>(trimmed)
    {
        return (directive.tool, directive.args);
    }

    if let Some(rest) = trimmed.strip_prefix("/check") {
        return ("qme_check".to_string(), json!({ "source": rest.trim() }));
    }
    if let Some(rest) = trimmed.strip_prefix("/eval") {
        return ("qme_eval".to_string(), json!({ "source": rest.trim() }));
    }
    if let Some(rest) = trimmed.strip_prefix("/viz") {
        return (
            "qme_viz_svg".to_string(),
            json!({ "source": rest.trim(), "collapse_trivial_shared": true, "include_html": true }),
        );
    }
    if trimmed == "/gate1" || trimmed.starts_with("/gate1 ") {
        let rest = trimmed.trim_start_matches("/gate1").trim();
        let cases = rest.parse::<u32>().ok();
        return (
            "qme_gate1".to_string(),
            json!({ "proptest_cases": cases }),
        );
    }
    if trimmed == "/gate2" || trimmed.starts_with("/gate2 ") {
        return ("qme_gate2".to_string(), json!({}));
    }

    ("qme_check".to_string(), json!({ "source": trimmed }))
}

fn ok_response(id: Value, result: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result,
    })
}

fn error_response(id: Value, code: i32, message: String) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": message,
        }
    })
}

/// Runs the standalone ACP JSON-RPC 2.0 stdio bridge on process stdin/stdout.
pub fn run_acp_stdio_bridge(repo_root: PathBuf) -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut bridge = AcpBridge::new(repo_root);
    bridge.serve_stream(stdin.lock(), stdout.lock())
}

/// Optional generic ACP subprocess client (e.g. spawning `agy acp` or any ACP-compliant agent
/// binary over stdin/stdout pipes with zero vendor lock-in).
pub struct AcpSubprocessClient {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: u64,
}

impl AcpSubprocessClient {
    /// Spawns an ACP agent subprocess with piped stdin/stdout.
    pub fn spawn(program: &str, args: &[String], cwd: &Path) -> Result<Self, String> {
        let mut child = Command::new(program)
            .args(args)
            .current_dir(cwd)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("failed to spawn ACP subprocess `{program}`: {e}"))?;

        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "ACP subprocess missing stdin pipe".to_string())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "ACP subprocess missing stdout pipe".to_string())?;

        Ok(Self {
            child,
            stdin,
            stdout: BufReader::new(stdout),
            next_id: 0,
        })
    }

    /// Sends a JSON-RPC 2.0 request and collects any interleaved notifications until the matching
    /// response arrives.
    pub fn call(
        &mut self,
        method: &str,
        params: Value,
    ) -> Result<(Vec<Value>, JsonRpcResponse), String> {
        self.next_id += 1;
        let id = self.next_id;
        let payload = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        let encoded = serde_json::to_string(&payload).map_err(|e| e.to_string())?;
        writeln!(self.stdin, "{encoded}").map_err(|e| format!("ACP write error: {e}"))?;
        self.stdin
            .flush()
            .map_err(|e| format!("ACP flush error: {e}"))?;

        let mut notifications = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            let n = self
                .stdout
                .read_line(&mut line)
                .map_err(|e| format!("ACP read error: {e}"))?;
            if n == 0 {
                return Err(format!(
                    "ACP subprocess closed stdout before responding to `{method}` (id={id})"
                ));
            }
            let val: Value = serde_json::from_str(line.trim())
                .map_err(|e| format!("invalid JSON from ACP subprocess: {e}"))?;
            if val.get("id").is_some() {
                let resp: JsonRpcResponse = serde_json::from_value(val)
                    .map_err(|e| format!("malformed ACP JSON-RPC response: {e}"))?;
                return Ok((notifications, resp));
            }
            notifications.push(val);
        }
    }

    /// Sends a JSON-RPC 2.0 notification (no `id`, no response expected).
    pub fn notify(&mut self, method: &str, params: Value) -> Result<(), String> {
        let payload = json!({
            "jsonrpc": "2.0",
            "method": method,
            "params": params,
        });
        let encoded = serde_json::to_string(&payload).map_err(|e| e.to_string())?;
        writeln!(self.stdin, "{encoded}").map_err(|e| format!("ACP notify write error: {e}"))?;
        self.stdin
            .flush()
            .map_err(|e| format!("ACP notify flush error: {e}"))?;
        Ok(())
    }

    /// Cleanly closes the subprocess stdin pipe and waits for exit.
    pub fn shutdown(mut self) -> Result<Option<i32>, String> {
        drop(self.stdin);
        let status = self
            .child
            .wait()
            .map_err(|e| format!("failed waiting for ACP subprocess: {e}"))?;
        Ok(status.code())
    }
}

/// Runs a single prompt turn against a spawned ACP agent subprocess (e.g. `agy acp`) and prints
/// the negotiated `initialize`, `session/new`, `session/update`, and `session/prompt` JSON receipt.
pub fn run_acp_subprocess_probe(
    program: &str,
    args: &[String],
    cwd: &Path,
    prompt_text: Option<&str>,
) -> Result<(), String> {
    let mut client = AcpSubprocessClient::spawn(program, args, cwd)?;

    let init_req = InitializeRequest::new(ProtocolVersion::V1).client_info(
        Implementation::new("qme-harness-acp-client", env!("CARGO_PKG_VERSION")),
    );
    let (_, init_resp) = client.call(
        "initialize",
        serde_json::to_value(&init_req).map_err(|e| e.to_string())?,
    )?;
    if let Some(err) = init_resp.error {
        let _ = client.shutdown();
        return Err(format!("ACP initialize error {}: {}", err.code, err.message));
    }

    let new_req = NewSessionRequest::new(cwd.to_path_buf());
    let (_, new_resp) = client.call(
        "session/new",
        serde_json::to_value(&new_req).map_err(|e| e.to_string())?,
    )?;
    let new_result = new_resp
        .result
        .ok_or_else(|| "ACP session/new returned no result".to_string())?;
    let new_parsed: NewSessionResponse = serde_json::from_value(new_result)
        .map_err(|e| format!("invalid NewSessionResponse: {e}"))?;

    let mut updates = Vec::new();
    let mut prompt_result = Value::Null;
    if let Some(text) = prompt_text {
        let prompt_req = PromptRequest::new(
            new_parsed.session_id.clone(),
            vec![ContentBlock::Text(TextContent::new(text))],
        );
        let (notifs, resp) = client.call(
            "session/prompt",
            serde_json::to_value(&prompt_req).map_err(|e| e.to_string())?,
        )?;
        updates = notifs;
        prompt_result = resp.result.unwrap_or(Value::Null);
    }

    let exit_code = client.shutdown()?;
    let summary = json!({
        "agent": program,
        "initialize": init_resp.result,
        "sessionId": new_parsed.session_id.0.as_ref(),
        "updates": updates,
        "prompt": prompt_result,
        "exitCode": exit_code,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn acp_bridge_initialize_new_prompt_and_cancel_round_trip() {
        let mut bridge = AcpBridge::new(PathBuf::from("."));

        let init_line = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": 1 }
        })
        .to_string();
        let init_out = bridge.handle_line(&init_line);
        assert_eq!(init_out.len(), 1);
        assert_eq!(init_out[0]["result"]["protocolVersion"], 1);
        assert_eq!(
            init_out[0]["result"]["agentInfo"]["name"],
            "qme-harness-acp"
        );

        let new_line = json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "session/new",
            "params": { "cwd": ".", "mcpServers": [] }
        })
        .to_string();
        let new_out = bridge.handle_line(&new_line);
        assert_eq!(new_out.len(), 1);
        let sid = new_out[0]["result"]["sessionId"]
            .as_str()
            .expect("sessionId")
            .to_string();

        let prompt_line = json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "session/prompt",
            "params": {
                "sessionId": sid,
                "prompt": [{
                    "type": "text",
                    "text": "/check fn ok(x: Int) -> Int { return x; }"
                }]
            }
        })
        .to_string();
        let prompt_out = bridge.handle_line(&prompt_line);
        assert_eq!(prompt_out.len(), 2);
        assert_eq!(prompt_out[0]["method"], "session/update");
        assert_eq!(prompt_out[1]["result"]["stopReason"], "end_turn");

        let cancel_line = json!({
            "jsonrpc": "2.0",
            "method": "session/cancel",
            "params": { "sessionId": sid }
        })
        .to_string();
        let cancel_out = bridge.handle_line(&cancel_line);
        assert!(cancel_out.is_empty(), "notification produces no response");

        let cancelled_prompt = json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "session/prompt",
            "params": {
                "sessionId": sid,
                "prompt": [{ "type": "text", "text": "/check fn a() -> Int { return 1; }" }]
            }
        })
        .to_string();
        let cancelled_out = bridge.handle_line(&cancelled_prompt);
        assert_eq!(cancelled_out.len(), 1);
        assert_eq!(cancelled_out[0]["result"]["stopReason"], "cancelled");
    }
}
