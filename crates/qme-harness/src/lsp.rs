//! Pure-Rust Incremental Language Server Protocol (LSP 3.17) server for Core-QME (`qme lsp`).
//!
//! Powered directly by [`qme_salsa::QmeSalsaDb`] for incremental Salsa-backed parsing,
//! checking, cross-module `// use` diagnostics, and `InfoTree` inspection, and by
//! [`qme_core::lang::lexer::lex`] for exact semantic token highlighting.
//!
//! Strictly `#![forbid(unsafe_code)]` with zero external LSP framework dependencies.

#![forbid(unsafe_code)]

use crate::diagnostics::help_for_code;
use qme_core::lang::ast::{
    Block, EffectDecl, EnumDecl, ExternFnDecl, FnDecl, Item, Param, Program, Span, SpecDecl, Stmt,
    StructDecl, TypeExpr, TypeKind, ZoomChainDecl, ZoomDecl,
};
use qme_core::lang::lexer::{TokenKind, lex};
use qme_core::lang::{Diagnostic, check_source, parse_program};
use qme_salsa::{DefInfoTree, ModuleInfoTree, QmeSalsaDb};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::io::{self, BufRead, Write};

/// Ordered semantic token types advertised in `initialize.capabilities.semanticTokensProvider.legend`.
pub const SEMANTIC_TOKEN_TYPES: &[&str] = &[
    "keyword",  // 0
    "type",     // 1
    "function", // 2
    "variable", // 3
    "number",   // 4
    "string",   // 5
    "comment",  // 6
    "operator", // 7
    "modifier", // 8
    "macro",    // 9
];

/// Ordered semantic token modifiers advertised in `initialize.capabilities.semanticTokensProvider.legend`.
pub const SEMANTIC_TOKEN_MODIFIERS: &[&str] = &[
    "declaration", // bit 0 (1)
    "readonly",    // bit 1 (2)
    "static",      // bit 2 (4)
    "deprecated",  // bit 3 (8)
];

const TOK_KEYWORD: u32 = 0;
const TOK_TYPE: u32 = 1;
const TOK_FUNCTION: u32 = 2;
const TOK_VARIABLE: u32 = 3;
const TOK_NUMBER: u32 = 4;
const TOK_STRING: u32 = 5;
const TOK_COMMENT: u32 = 6;
const TOK_OPERATOR: u32 = 7;
const TOK_MODIFIER: u32 = 8;
const TOK_MACRO: u32 = 9;

const MOD_DECLARATION: u32 = 1 << 0;

/// Hard cap on incoming LSP `Content-Length` frames (16 MiB) to prevent OOM DoS.
pub const MAX_LSP_CONTENT_LENGTH: usize = 16 * 1024 * 1024;

#[derive(Debug)]
enum ReadFrame {
    Eof,
    Message(Value),
    /// Valid `Content-Length` frame consumed, but JSON body failed to parse (JSON-RPC `-32700`).
    JsonParseError(String),
    /// Oversized `Content-Length` rejected before allocation (JSON-RPC `-32600`).
    OversizedContentLength(usize),
}

/// Runs the Core-QME LSP server over standard input and standard output (`qme lsp`).
pub fn run_stdio_lsp() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    run_lsp_over_io(stdin.lock(), stdout.lock())
}

/// Runs the Core-QME LSP server over arbitrary `BufRead`/`Write` streams (used by stdio & tests).
/// Returns `Err` when the client sends `exit` without first requesting `shutdown`.
pub fn run_lsp_over_io<R: BufRead, W: Write>(mut reader: R, mut writer: W) -> Result<(), String> {
    let mut server = LspServer::new();
    while !server.should_exit() {
        match read_lsp_frame(&mut reader)? {
            ReadFrame::Eof => break,
            ReadFrame::Message(msg) => {
                let outgoing = server.handle_message(&msg);
                for out in outgoing {
                    write_lsp_message(&mut writer, &out)?;
                }
            }
            ReadFrame::JsonParseError(err_msg) => {
                let err_resp = json_rpc_error(
                    Value::Null,
                    -32700,
                    format!("Parse error: {err_msg}"),
                );
                write_lsp_message(&mut writer, &err_resp)?;
            }
            ReadFrame::OversizedContentLength(len) => {
                let err_resp = json_rpc_error(
                    Value::Null,
                    -32600,
                    format!(
                        "Invalid Request: Content-Length {len} exceeds maximum {MAX_LSP_CONTENT_LENGTH} bytes"
                    ),
                );
                write_lsp_message(&mut writer, &err_resp)?;
                break;
            }
        }
    }
    // LSP: `exit` without a preceding `shutdown` is an abnormal termination (exit code 1).
    if server.lifecycle == (Lifecycle::Exited { after_shutdown: false }) {
        return Err("`exit` received without a prior `shutdown` request".to_string());
    }
    Ok(())
}

fn read_lsp_frame<R: BufRead>(reader: &mut R) -> Result<ReadFrame, String> {
    let mut content_length: Option<usize> = None;
    let mut saw_any_header = false;
    let mut line = String::new();

    loop {
        line.clear();
        let bytes_read = reader
            .read_line(&mut line)
            .map_err(|e| format!("failed reading LSP header: {e}"))?;
        if bytes_read == 0 {
            if !saw_any_header {
                return Ok(ReadFrame::Eof);
            }
            return Err("unexpected EOF while reading LSP headers".to_string());
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            if saw_any_header {
                break;
            }
            continue;
        }
        saw_any_header = true;
        if let Some((name, val)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("content-length")
        {
            let parsed = val
                .trim()
                .parse::<usize>()
                .map_err(|e| format!("invalid Content-Length header `{val}`: {e}"))?;
            content_length = Some(parsed);
        }
    }

    let len = content_length.ok_or_else(|| "missing Content-Length header".to_string())?;
    if len > MAX_LSP_CONTENT_LENGTH {
        return Ok(ReadFrame::OversizedContentLength(len));
    }
    let mut body = vec![0u8; len];
    reader
        .read_exact(&mut body)
        .map_err(|e| format!("failed reading LSP body ({len} bytes): {e}"))?;
    match serde_json::from_slice::<Value>(&body) {
        Ok(msg) => Ok(ReadFrame::Message(msg)),
        Err(e) => Ok(ReadFrame::JsonParseError(e.to_string())),
    }
}

/// Reads a single `Content-Length: N\r\n\r\n<json>` LSP message from `reader`.
///
/// Returns `Ok(None)` on clean EOF before any header bytes are read.
pub fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    match read_lsp_frame(reader)? {
        ReadFrame::Eof => Ok(None),
        ReadFrame::Message(msg) => Ok(Some(msg)),
        ReadFrame::JsonParseError(e) => Err(format!("invalid JSON-RPC payload: {e}")),
        ReadFrame::OversizedContentLength(len) => Err(format!(
            "Content-Length {len} exceeds maximum {MAX_LSP_CONTENT_LENGTH} bytes"
        )),
    }
}

/// Serializes and writes a single LSP JSON-RPC 2.0 message with `Content-Length` framing.
pub fn write_lsp_message<W: Write>(writer: &mut W, payload: &Value) -> Result<(), String> {
    let bytes =
        serde_json::to_vec(payload).map_err(|e| format!("failed serializing LSP JSON: {e}"))?;
    write!(writer, "Content-Length: {}\r\n\r\n", bytes.len())
        .map_err(|e| format!("failed writing LSP header: {e}"))?;
    writer
        .write_all(&bytes)
        .map_err(|e| format!("failed writing LSP body: {e}"))?;
    writer
        .flush()
        .map_err(|e| format!("failed flushing LSP writer: {e}"))?;
    Ok(())
}

#[derive(Debug, Clone)]
struct DocumentState {
    uri: String,
    module_path: String,
    version: i64,
    text: String,
}

/// LSP server lifecycle (LSP 3.17 "Server lifecycle"). Only `initialize` leaves
/// `Uninitialized`, only `shutdown` leaves `Running`, and `exit` is honoured in every state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lifecycle {
    /// No `initialize` request yet.
    Uninitialized,
    /// `initialize` has been answered; requests are served.
    Running,
    /// `shutdown` received; waiting for `exit`.
    ShutDown,
    /// `exit` received; `after_shutdown` records whether `shutdown` preceded it.
    Exited { after_shutdown: bool },
}

/// Deterministic in-memory Core-QME LSP server backed by [`QmeSalsaDb`].
pub struct LspServer {
    db: QmeSalsaDb,
    open_docs: BTreeMap<String, DocumentState>,
    module_to_uri: BTreeMap<String, String>,
    root_path: Option<String>,
    lifecycle: Lifecycle,
}

impl Default for LspServer {
    fn default() -> Self {
        Self::new()
    }
}

impl LspServer {
    /// Creates a fresh incremental LSP server instance.
    pub fn new() -> Self {
        Self {
            db: QmeSalsaDb::new(),
            open_docs: BTreeMap::new(),
            module_to_uri: BTreeMap::new(),
            root_path: None,
            lifecycle: Lifecycle::Uninitialized,
        }
    }

    /// Returns `true` once the client has sent an `exit` notification.
    pub fn should_exit(&self) -> bool {
        matches!(self.lifecycle, Lifecycle::Exited { .. })
    }

    /// Returns `true` if `shutdown` was requested.
    pub fn is_shutdown(&self) -> bool {
        matches!(
            self.lifecycle,
            Lifecycle::ShutDown
                | Lifecycle::Exited {
                    after_shutdown: true
                }
        )
    }

    /// Exposes the underlying [`QmeSalsaDb`] for incremental cache/telemetry inspection.
    pub fn salsa_db(&self) -> &QmeSalsaDb {
        &self.db
    }

    /// Handles a single incoming JSON-RPC 2.0 message and returns all outgoing messages
    /// (response and/or server-initiated notifications such as `textDocument/publishDiagnostics`).
    ///
    /// The LSP lifecycle is enforced first: before `initialize`, other requests fail with
    /// `-32002`; after `shutdown`, every request fails with `-32600`. Notifications other than
    /// `exit` are dropped in both cases.
    pub fn handle_message(&mut self, msg: &Value) -> Vec<Value> {
        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id = msg.get("id").cloned();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);

        if method != "exit" {
            let rejection = match self.lifecycle {
                Lifecycle::Uninitialized if method == "initialize" && id.is_some() => None,
                Lifecycle::Uninitialized => Some((-32002, "server not initialized")),
                Lifecycle::Running => None,
                Lifecycle::ShutDown | Lifecycle::Exited { .. } => {
                    Some((-32600, "invalid request: server is shut down"))
                }
            };
            if let Some((code, reason)) = rejection {
                return id.map_or_else(Vec::new, |req_id| {
                    vec![json_rpc_error(req_id, code, reason.to_string())]
                });
            }
        }

        match method {
            "initialize" => {
                self.lifecycle = Lifecycle::Running;
                self.extract_root_path(&params);
                let result = self.initialize_result();
                id.map_or_else(Vec::new, |req_id| vec![json_rpc_result(req_id, result)])
            }
            "initialized" => Vec::new(),
            "shutdown" => {
                self.lifecycle = Lifecycle::ShutDown;
                id.map_or_else(Vec::new, |req_id| {
                    vec![json_rpc_result(req_id, Value::Null)]
                })
            }
            "exit" => {
                self.lifecycle = Lifecycle::Exited {
                    after_shutdown: self.is_shutdown(),
                };
                Vec::new()
            }
            "textDocument/didOpen" => self.handle_did_open(&params),
            "textDocument/didChange" => self.handle_did_change(&params),
            "textDocument/didClose" => self.handle_did_close(&params),
            "textDocument/didSave" => {
                if let Some(text) = params.get("text").and_then(Value::as_str)
                    && let Some(uri) = params
                        .pointer("/textDocument/uri")
                        .and_then(Value::as_str)
                {
                    let version = self
                        .open_docs
                        .get(uri)
                        .map_or(0, |d| d.version.saturating_add(1));
                    return self.update_document(uri, version, text.to_string());
                }
                Vec::new()
            }
            "textDocument/semanticTokens/full" => {
                let result = self.handle_semantic_tokens_full(&params);
                id.map_or_else(Vec::new, |req_id| vec![json_rpc_result(req_id, result)])
            }
            "textDocument/hover" => {
                let result = self.handle_hover(&params);
                id.map_or_else(Vec::new, |req_id| vec![json_rpc_result(req_id, result)])
            }
            "textDocument/documentSymbol" => {
                let result = self.handle_document_symbol(&params);
                id.map_or_else(Vec::new, |req_id| vec![json_rpc_result(req_id, result)])
            }
            "textDocument/definition" => {
                let result = self.handle_definition(&params);
                id.map_or_else(Vec::new, |req_id| vec![json_rpc_result(req_id, result)])
            }
            "textDocument/completion" => {
                let result = self.handle_completion(&params);
                id.map_or_else(Vec::new, |req_id| vec![json_rpc_result(req_id, result)])
            }
            "$/cancelRequest" | "$/setTrace" => Vec::new(),
            _ => {
                if let Some(req_id) = id {
                    vec![json_rpc_error(
                        req_id,
                        -32601,
                        format!("method not found: `{method}`"),
                    )]
                } else {
                    Vec::new()
                }
            }
        }
    }

    fn extract_root_path(&mut self, params: &Value) {
        if let Some(uri) = params.get("rootUri").and_then(Value::as_str)
            && !uri.is_empty()
        {
            self.root_path = Some(strip_file_scheme(uri));
            return;
        }
        if let Some(path) = params.get("rootPath").and_then(Value::as_str)
            && !path.is_empty()
        {
            self.root_path = Some(path.trim_end_matches('/').to_string());
            return;
        }
        if let Some(uri) = params
            .pointer("/workspaceFolders/0/uri")
            .and_then(Value::as_str)
            && !uri.is_empty()
        {
            self.root_path = Some(strip_file_scheme(uri));
        }
    }

    fn initialize_result(&self) -> Value {
        json!({
            "serverInfo": {
                "name": "qme-lsp",
                "version": env!("CARGO_PKG_VERSION"),
            },
            "capabilities": {
                "textDocumentSync": {
                    "openClose": true,
                    "change": 1,
                    "save": { "includeText": true }
                },
                "hoverProvider": true,
                "definitionProvider": true,
                "documentSymbolProvider": true,
                "completionProvider": {
                    "triggerCharacters": [".", ":", "#"]
                },
                "semanticTokensProvider": {
                    "legend": {
                        "tokenTypes": SEMANTIC_TOKEN_TYPES,
                        "tokenModifiers": SEMANTIC_TOKEN_MODIFIERS,
                    },
                    "full": true
                }
            }
        })
    }

    fn uri_to_module_path(&self, uri: &str) -> String {
        if let Some(existing) = self.open_docs.get(uri) {
            return existing.module_path.clone();
        }
        let cleaned = strip_file_scheme(uri);
        if let Some(root) = &self.root_path {
            let prefix = format!("{}/", root.trim_end_matches('/'));
            if let Some(rel) = cleaned.strip_prefix(&prefix)
                && !rel.is_empty()
            {
                return rel.to_string();
            }
        }
        // Without a rootUri, prefer the file basename when it does not collide with an
        // existing open document so `// use lib` / `// use lib.qme` resolves naturally.
        if let Some(basename) = cleaned.rsplit('/').next()
            && !basename.is_empty()
            && !self.module_to_uri.contains_key(basename)
        {
            return basename.to_string();
        }
        cleaned
    }

    fn handle_did_open(&mut self, params: &Value) -> Vec<Value> {
        let Some(td) = params.get("textDocument") else {
            return Vec::new();
        };
        let Some(uri) = td.get("uri").and_then(Value::as_str) else {
            return Vec::new();
        };
        let version = td.get("version").and_then(Value::as_i64).unwrap_or(0);
        let text = td
            .get("text")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        self.update_document(uri, version, text)
    }

    fn handle_did_change(&mut self, params: &Value) -> Vec<Value> {
        let Some(uri) = params
            .pointer("/textDocument/uri")
            .and_then(Value::as_str)
        else {
            return Vec::new();
        };
        let version = params
            .pointer("/textDocument/version")
            .and_then(Value::as_i64)
            .unwrap_or(0);
        let Some(changes) = params.get("contentChanges").and_then(Value::as_array) else {
            return Vec::new();
        };

        let mut text = self
            .open_docs
            .get(uri)
            .map(|d| d.text.clone())
            .unwrap_or_default();

        for change in changes {
            let Some(new_text) = change.get("text").and_then(Value::as_str) else {
                continue;
            };
            if let Some(range) = change.get("range") {
                apply_incremental_change(&mut text, range, new_text);
            } else {
                text = new_text.to_string();
            }
        }

        self.update_document(uri, version, text)
    }

    fn handle_did_close(&mut self, params: &Value) -> Vec<Value> {
        let Some(uri) = params
            .pointer("/textDocument/uri")
            .and_then(Value::as_str)
        else {
            return Vec::new();
        };
        if let Some(doc) = self.open_docs.remove(uri) {
            self.module_to_uri.remove(&doc.module_path);
        }
        vec![publish_diagnostics_notification(uri, None, &[])]
    }

    fn update_document(&mut self, uri: &str, version: i64, text: String) -> Vec<Value> {
        let module_path = self.uri_to_module_path(uri);
        self.db.set_module_source(module_path.clone(), text.clone());
        self.module_to_uri
            .insert(module_path.clone(), uri.to_string());
        self.open_docs.insert(
            uri.to_string(),
            DocumentState {
                uri: uri.to_string(),
                module_path: module_path.clone(),
                version,
                text,
            },
        );

        let mut notifications = Vec::new();
        notifications.push(self.diagnostics_notification_for_uri(uri));

        // Re-publish diagnostics for any open downstream importers whose diagnostics
        // depend on this module's public signature table via `QmeSalsaDb`.
        let importers = self.db.module_importers(&module_path);
        for importer_mod in importers {
            if let Some(importer_uri) = self.module_to_uri.get(&importer_mod).cloned()
                && importer_uri != uri
            {
                notifications.push(self.diagnostics_notification_for_uri(&importer_uri));
            }
        }
        notifications
    }

    fn diagnostics_notification_for_uri(&self, uri: &str) -> Value {
        let Some(doc) = self.open_docs.get(uri) else {
            return publish_diagnostics_notification(uri, None, &[]);
        };
        let Some(report) = self.db.check_module_arc(&doc.module_path) else {
            return publish_diagnostics_notification(uri, Some(doc.version), &[]);
        };
        if report.diagnostics.is_empty() {
            return publish_diagnostics_notification(uri, Some(doc.version), &[]);
        }

        let needs_span_hydration = report.diagnostics.iter().any(|d| d.span.line == 0);
        let mut live_diags = if needs_span_hydration {
            check_source(&doc.text).diagnostics
        } else {
            Vec::new()
        };
        let info_tree = if needs_span_hydration {
            self.db.module_info_tree_arc(&doc.module_path)
        } else {
            None
        };

        let lsp_diags: Vec<Value> = report
            .diagnostics
            .iter()
            .map(|d| {
                let mut hydrated = d.clone();
                if hydrated.span.line == 0 {
                    if let Some(pos) = live_diags
                        .iter()
                        .position(|ld| ld.code == hydrated.code && ld.message == hydrated.message)
                    {
                        hydrated.span = live_diags.remove(pos).span;
                    } else if let Some(ref mt) = info_tree {
                        for (def_name, def_tree) in &mt.definitions {
                            if def_tree.span.line > 0
                                && hydrated.message.contains(&format!("`{def_name}`"))
                            {
                                hydrated.span = def_tree.span;
                                break;
                            }
                        }
                    }
                }
                diagnostic_to_lsp(&hydrated, &doc.text)
            })
            .collect();
        publish_diagnostics_notification(uri, Some(doc.version), &lsp_diags)
    }

    fn handle_semantic_tokens_full(&self, params: &Value) -> Value {
        let Some(uri) = params
            .pointer("/textDocument/uri")
            .and_then(Value::as_str)
        else {
            return json!({ "data": [] });
        };
        let Some(doc) = self.open_docs.get(uri) else {
            return json!({ "data": [] });
        };
        let data = compute_semantic_tokens(&doc.text);
        json!({ "data": data })
    }

    fn handle_hover(&self, params: &Value) -> Value {
        let Some(uri) = params
            .pointer("/textDocument/uri")
            .and_then(Value::as_str)
        else {
            return Value::Null;
        };
        let Some(doc) = self.open_docs.get(uri) else {
            return Value::Null;
        };
        let line = params
            .pointer("/position/line")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let character = params
            .pointer("/position/character")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let Some((ident, ident_range)) = word_at_position(&doc.text, line, character) else {
            return Value::Null;
        };

        let info_tree = self.db.module_info_tree_arc(&doc.module_path);
        let program = parse_program(&doc.text).ok();

        if let Some(markdown) = self.build_hover_markdown(
            doc,
            &ident,
            line + 1,
            info_tree.as_deref(),
            program.as_ref(),
        ) {
            return json!({
                "contents": {
                    "kind": "markdown",
                    "value": markdown,
                },
                "range": ident_range,
            });
        }

        Value::Null
    }

    fn build_hover_markdown(
        &self,
        doc: &DocumentState,
        ident: &str,
        cursor_line_1based: usize,
        info_tree: Option<&ModuleInfoTree>,
        program: Option<&Program>,
    ) -> Option<String> {
        // 1. Check top-level items in current document.
        if let Some(prog) = program {
            for item in &prog.items {
                if item_name_str(item) == ident {
                    let def_tree = info_tree.and_then(|mt| mt.definitions.get(ident));
                    let smt_count = self
                        .db
                        .check_definition(&doc.module_path, ident)
                        .map_or(0, |s| s.smt_discharged);
                    return Some(format_item_hover(item, def_tree, smt_count));
                }
            }

            // 2. Check enclosing function parameters and local bindings.
            if let Some(enclosing_fn) = find_enclosing_fn(prog, cursor_line_1based) {
                let def_tree = info_tree.and_then(|mt| mt.definitions.get(&enclosing_fn.name));
                if let Some(param) = enclosing_fn.params.iter().find(|p| p.name == ident) {
                    return Some(format_param_hover(&enclosing_fn.name, param));
                }
                if let Some(tree) = def_tree
                    && let Some(binding) = tree.binding_modes.iter().find(|b| b.name == ident)
                {
                    let kind = if binding.is_param {
                        "parameter"
                    } else {
                        "local binding"
                    };
                    return Some(format!(
                        "```qme\n{}: {} {}\n```\n\n- **Kind:** {} in `fn {}`\n- **QTT Grade:** `{}`\n- **OxCaml Mode:** `{}`",
                        binding.name,
                        binding.grade,
                        binding.mode,
                        kind,
                        enclosing_fn.name,
                        binding.grade,
                        binding.mode
                    ));
                }
            }
        }

        // 3. Fallback to `ModuleInfoTree` when current buffer has a transient parse error.
        if let Some(mt) = info_tree
            && let Some(def) = mt.definitions.get(ident)
        {
            let smt_count = self
                .db
                .check_definition(&doc.module_path, ident)
                .map_or(0, |s| s.smt_discharged);
            return Some(format_def_info_tree_hover(def, smt_count));
        }

        // 4. Check imported modules registered in `QmeSalsaDb`.
        for raw_imp in self.db.module_imports(&doc.module_path) {
            for candidate in import_candidates(&raw_imp) {
                if let Some(iface) = self.db.module_interface(&candidate)
                    && let Some(exported) = iface.items.get(ident)
                {
                    let mut md = format_item_hover(&exported.interface_item, None, 0);
                    let _ = write!(md, "\n- **Imported from:** `{}`", iface.module_path);
                    return Some(md);
                }
            }
        }

        // 5. Built-in Core-QME keywords, modes, grades, types, and verification constructs.
        builtin_hover_doc(ident).map(str::to_string)
    }

    fn handle_document_symbol(&self, params: &Value) -> Value {
        let Some(uri) = params
            .pointer("/textDocument/uri")
            .and_then(Value::as_str)
        else {
            return json!([]);
        };
        let Some(doc) = self.open_docs.get(uri) else {
            return json!([]);
        };

        let lines: Vec<&str> = doc.text.lines().collect();
        if let Ok(program) = parse_program(&doc.text) {
            let symbols: Vec<Value> = program
                .items
                .iter()
                .enumerate()
                .map(|(idx, item)| {
                    let next_line = program
                        .items
                        .get(idx + 1)
                        .map(|next| item_span_of(next).line);
                    item_to_document_symbol(item, &lines, next_line)
                })
                .collect();
            return Value::Array(symbols);
        }

        // Fallback to cached `ModuleInfoTree` when current edit has a syntax error.
        if let Some(mt) = self.db.module_info_tree_arc(&doc.module_path) {
            let symbols: Vec<Value> = mt
                .definition_order
                .iter()
                .filter_map(|name| mt.definitions.get(name))
                .map(|def| {
                    let range = span_to_lsp_range(def.span, &lines);
                    json!({
                        "name": def.def_name,
                        "detail": def.def_kind.as_str(),
                        "kind": def_kind_to_symbol_kind(def.def_kind),
                        "range": range,
                        "selectionRange": range,
                    })
                })
                .collect();
            return Value::Array(symbols);
        }

        json!([])
    }

    fn handle_definition(&self, params: &Value) -> Value {
        let Some(uri) = params
            .pointer("/textDocument/uri")
            .and_then(Value::as_str)
        else {
            return Value::Null;
        };
        let Some(doc) = self.open_docs.get(uri) else {
            return Value::Null;
        };
        let line = params
            .pointer("/position/line")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let character = params
            .pointer("/position/character")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let Some((ident, _)) = word_at_position(&doc.text, line, character) else {
            return Value::Null;
        };

        // 1. Search current document (top-level items, enum variants, effect ops, and local bindings).
        if let Some(loc) = find_definition_in_doc(doc, &ident, line + 1) {
            return loc;
        }

        // 2. Search imported open documents via `// use`.
        for raw_imp in self.db.module_imports(&doc.module_path) {
            for candidate in import_candidates(&raw_imp) {
                if let Some(target_uri) = self.module_to_uri.get(&candidate)
                    && let Some(target_doc) = self.open_docs.get(target_uri)
                    && let Some(loc) = find_definition_in_doc(target_doc, &ident, 0)
                {
                    return loc;
                }
            }
        }

        Value::Null
    }

    fn handle_completion(&self, params: &Value) -> Value {
        let Some(uri) = params
            .pointer("/textDocument/uri")
            .and_then(Value::as_str)
        else {
            return json!([]);
        };
        let Some(doc) = self.open_docs.get(uri) else {
            return json!([]);
        };
        let line = params
            .pointer("/position/line")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let character = params
            .pointer("/position/character")
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let prefix = completion_prefix(&doc.text, line, character);
        let mut items = Vec::new();
        let mut seen = BTreeSet::new();

        // 1. In-document symbols first (highest relevance).
        if let Ok(program) = parse_program(&doc.text) {
            for item in &program.items {
                let name = item_name_str(item).to_string();
                let (kind, detail) = match item {
                    Item::Fn(f) => (3u32, format_fn_signature(f)),
                    Item::ExternFn(ef) => (3u32, format_extern_fn_signature(ef)),
                    Item::Struct(s) => (22u32, format!("struct {} ({} fields)", s.name, s.fields.len())),
                    Item::Enum(e) => (13u32, format!("enum {} ({} variants)", e.name, e.variants.len())),
                    Item::Effect(e) => (8u32, format!("effect {} : {}", e.name, e.cfl)),
                    Item::Spec(s) => (9u32, format!("spec {}", s.name)),
                    Item::Zoom(z) => (
                        23u32,
                        format!("zoom {} : {} <=[{}] {}", z.name, z.source_layer, z.claimed_badge, z.target_layer),
                    ),
                    Item::ZoomChain(zc) => (
                        23u32,
                        format!("zoom_chain {} <=[{}]", zc.name, zc.claimed_badge),
                    ),
                };
                push_completion(&mut items, &mut seen, &prefix, &name, kind, &detail);

                // Also suggest enum variants (`Enum::Variant`) and struct/param bindings.
                if let Item::Enum(en) = item {
                    for v in &en.variants {
                        let qualified = format!("{}::{}", en.name, v.name);
                        push_completion(
                            &mut items,
                            &mut seen,
                            &prefix,
                            &qualified,
                            20,
                            &format!("variant of `{}`", en.name),
                        );
                    }
                }
            }

            if let Some(enclosing_fn) = find_enclosing_fn(&program, line + 1) {
                for p in &enclosing_fn.params {
                    push_completion(
                        &mut items,
                        &mut seen,
                        &prefix,
                        &p.name,
                        6,
                        &format!("param: {} {} {}", p.grade, p.mode, format_type_expr(&p.ty)),
                    );
                }
                let mut locals = Vec::new();
                collect_let_names(&enclosing_fn.body, &mut locals);
                for local in locals {
                    push_completion(
                        &mut items,
                        &mut seen,
                        &prefix,
                        &local,
                        6,
                        &format!("local in `{}`", enclosing_fn.name),
                    );
                }
            }
        }

        // 2. Imported module symbols.
        for raw_imp in self.db.module_imports(&doc.module_path) {
            for candidate in import_candidates(&raw_imp) {
                if let Some(iface) = self.db.module_interface(&candidate) {
                    for (sym_name, exp) in &iface.items {
                        let kind = match exp.def_kind {
                            qme_salsa::DefKind::Fn | qme_salsa::DefKind::ExternFn => 3,
                            qme_salsa::DefKind::Struct => 22,
                            qme_salsa::DefKind::Enum => 13,
                            qme_salsa::DefKind::Effect => 8,
                            _ => 9,
                        };
                        push_completion(
                            &mut items,
                            &mut seen,
                            &prefix,
                            sym_name,
                            kind,
                            &format!("imported {} from `{}`", exp.def_kind, iface.module_path),
                        );
                    }
                }
            }
        }

        // 3. Core-QME keywords, OxCaml modes, QTT grades, types, and builtins.
        for &(kw, detail) in COMPLETION_KEYWORDS {
            push_completion(&mut items, &mut seen, &prefix, kw, 14, detail);
        }
        for &(mode, detail) in COMPLETION_MODES_AND_GRADES {
            push_completion(&mut items, &mut seen, &prefix, mode, 14, detail);
        }
        for &(ty, detail) in COMPLETION_TYPES {
            push_completion(&mut items, &mut seen, &prefix, ty, 7, detail);
        }
        for &(builtin, detail) in COMPLETION_BUILTINS {
            push_completion(&mut items, &mut seen, &prefix, builtin, 3, detail);
        }

        Value::Array(items)
    }
}

fn push_completion(
    items: &mut Vec<Value>,
    seen: &mut BTreeSet<String>,
    prefix: &str,
    label: &str,
    kind: u32,
    detail: &str,
) {
    if !prefix.is_empty() && !label.starts_with(prefix) {
        return;
    }
    if seen.insert(label.to_string()) {
        items.push(json!({
            "label": label,
            "kind": kind,
            "detail": detail,
        }));
    }
}

fn json_rpc_result(id: Value, result: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result,
    })
}

fn json_rpc_error(id: Value, code: i32, message: String) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": message,
        }
    })
}

fn publish_diagnostics_notification(
    uri: &str,
    version: Option<i64>,
    diagnostics: &[Value],
) -> Value {
    let mut params = json!({
        "uri": uri,
        "diagnostics": diagnostics,
    });
    if let Some(v) = version
        && let Some(obj) = params.as_object_mut()
    {
        obj.insert("version".to_string(), json!(v));
    }
    json!({
        "jsonrpc": "2.0",
        "method": "textDocument/publishDiagnostics",
        "params": params,
    })
}

fn strip_file_scheme(uri: &str) -> String {
    let stripped = uri.strip_prefix("file://").unwrap_or(uri);
    stripped.replace("%20", " ")
}

fn import_candidates(raw: &str) -> Vec<String> {
    let mut out = vec![raw.to_string()];
    if let Some(stripped) = raw.strip_suffix(".qme") {
        if !stripped.is_empty() {
            out.push(stripped.to_string());
        }
    } else {
        out.push(format!("{raw}.qme"));
    }
    out
}

fn apply_incremental_change(text: &mut String, range: &Value, new_text: &str) {
    let start_line = range
        .pointer("/start/line")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let start_char = range
        .pointer("/start/character")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let end_line = range
        .pointer("/end/line")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;
    let end_char = range
        .pointer("/end/character")
        .and_then(Value::as_u64)
        .unwrap_or(0) as usize;

    let start_byte = utf16_pos_to_byte_offset(text, start_line, start_char);
    let end_byte = utf16_pos_to_byte_offset(text, end_line, end_char).max(start_byte);
    text.replace_range(start_byte..end_byte, new_text);
}

fn utf16_pos_to_byte_offset(text: &str, target_line: usize, target_utf16_col: usize) -> usize {
    let mut line = 0usize;
    let mut line_start = 0usize;
    for (idx, ch) in text.char_indices() {
        if line == target_line {
            line_start = idx;
            break;
        }
        if ch == '\n' {
            line += 1;
            line_start = idx + 1;
        }
    }
    if line < target_line {
        return text.len();
    }
    let rest = &text[line_start..];
    let mut utf16_col = 0usize;
    for (rel_idx, ch) in rest.char_indices() {
        if ch == '\n' || utf16_col >= target_utf16_col {
            return line_start + rel_idx;
        }
        utf16_col += ch.len_utf16();
    }
    text.len()
}

fn diagnostic_to_lsp(diag: &Diagnostic, source: &str) -> Value {
    let lines: Vec<&str> = source.lines().collect();
    let range = span_to_lsp_range(diag.span, &lines);
    let message = match help_for_code(&diag.code) {
        Some(hint) => format!("{}\nhelp: {hint}", diag.message),
        None => diag.message.clone(),
    };
    json!({
        "range": range,
        "severity": 1,
        "code": diag.code,
        "source": "qme",
        "message": message,
    })
}

fn span_to_lsp_range(span: Span, lines: &[&str]) -> Value {
    if span.line == 0 || lines.is_empty() {
        return json!({
            "start": { "line": 0, "character": 0 },
            "end": { "line": 0, "character": 1 },
        });
    }
    let line_idx = (span.line - 1).min(lines.len().saturating_sub(1));
    let line_str = lines[line_idx].trim_end_matches('\r');
    let chars: Vec<char> = line_str.chars().collect();
    let char_idx = if span.col == 0 {
        chars.iter().position(|c| !c.is_whitespace()).unwrap_or(0)
    } else {
        (span.col - 1).min(chars.len())
    };
    let width = token_char_width(&chars, char_idx);
    let start_utf16: usize = chars.iter().take(char_idx).map(|c| c.len_utf16()).sum();
    let len_utf16: usize = chars
        .iter()
        .skip(char_idx)
        .take(width)
        .map(|c| c.len_utf16())
        .sum();
    let end_utf16 = start_utf16 + len_utf16.max(1);
    json!({
        "start": { "line": line_idx, "character": start_utf16 },
        "end": { "line": line_idx, "character": end_utf16 },
    })
}

fn token_char_width(chars: &[char], start: usize) -> usize {
    let Some(&first) = chars.get(start) else {
        return 1;
    };
    if first.is_alphanumeric() || first == '_' {
        let mut len = 1;
        while let Some(&c) = chars.get(start + len) {
            if c.is_alphanumeric() || c == '_' || c == '\'' {
                len += 1;
            } else {
                break;
            }
        }
        return len;
    }
    if first == '"' {
        let mut len = 1;
        let mut escaped = false;
        while let Some(&c) = chars.get(start + len) {
            len += 1;
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                break;
            }
        }
        return len;
    }
    if let Some(&second) = chars.get(start + 1) {
        if first == '.' && second == '.' && chars.get(start + 2) == Some(&'=') {
            return 3;
        }
        if matches!(
            (first, second),
            ('=', '=')
                | ('!', '=')
                | ('<', '=')
                | ('>', '=')
                | ('&', '&')
                | ('|', '|')
                | ('|', '>')
                | ('-', '>')
                | ('=', '>')
                | (':', ':')
                | (':', '=')
                | ('.', '.')
                | ('<', '<')
                | ('>', '>')
        ) {
            return 2;
        }
    }
    1
}

// ============================================================================
// Semantic Tokens (powered directly by `qme_core::lang::lexer::lex`)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct RawSemanticToken {
    line: u32,
    start: u32,
    length: u32,
    token_type: u32,
    modifiers: u32,
}

/// Computes delta-encoded LSP semantic token data (`[deltaLine, deltaStart, len, type, mods, ...]`)
/// directly from [`qme_core::lang::lexer::lex`] plus comment spans.
pub fn compute_semantic_tokens(source: &str) -> Vec<u32> {
    let lines: Vec<&str> = source.lines().collect();
    let mut raw_tokens = collect_comment_tokens(source);

    // Collect declared type/function names if the buffer parses cleanly.
    let mut declared_types = BTreeSet::new();
    let mut declared_fns = BTreeSet::new();
    if let Ok(program) = parse_program(source) {
        for item in &program.items {
            match item {
                Item::Struct(s) => {
                    declared_types.insert(s.name.clone());
                }
                Item::Enum(e) => {
                    declared_types.insert(e.name.clone());
                }
                Item::Effect(e) => {
                    declared_types.insert(e.name.clone());
                }
                Item::Spec(s) => {
                    declared_types.insert(s.name.clone());
                }
                Item::Fn(f) => {
                    declared_fns.insert(f.name.clone());
                }
                Item::ExternFn(ef) => {
                    declared_fns.insert(ef.name.clone());
                }
                Item::Zoom(_) | Item::ZoomChain(_) => {}
            }
        }
    }

    if let Ok(lexed) = lex(source) {
        let tokens = &lexed.tokens;
        for (idx, tok) in tokens.iter().enumerate() {
            if matches!(tok.kind, TokenKind::Eof) {
                continue;
            }
            if tok.span.line == 0 || tok.span.col == 0 {
                continue;
            }
            let line_idx = tok.span.line - 1;
            let Some(&line_str) = lines.get(line_idx) else {
                continue;
            };
            let chars: Vec<char> = line_str.trim_end_matches('\r').chars().collect();
            let col_idx = (tok.span.col - 1).min(chars.len());
            let prev = idx.checked_sub(1).and_then(|p| tokens.get(p));
            let next = tokens.get(idx + 1);

            let Some((tok_type, tok_mods, len_chars)) = classify_lex_token(
                &tok.kind,
                prev.map(|t| &t.kind),
                next.map(|t| &t.kind),
                &chars,
                col_idx,
                &declared_types,
                &declared_fns,
            ) else {
                continue;
            };

            let start_utf16: usize = chars.iter().take(col_idx).map(|c| c.len_utf16()).sum();
            let len_utf16: usize = chars
                .iter()
                .skip(col_idx)
                .take(len_chars)
                .map(|c| c.len_utf16())
                .sum();
            if len_utf16 == 0 {
                continue;
            }

            raw_tokens.push(RawSemanticToken {
                line: line_idx as u32,
                start: start_utf16 as u32,
                length: len_utf16 as u32,
                token_type: tok_type,
                modifiers: tok_mods,
            });
        }
    }

    raw_tokens.sort_by_key(|t| (t.line, t.start));
    raw_tokens.dedup_by(|a, b| a.line == b.line && a.start == b.start);

    let mut encoded = Vec::with_capacity(raw_tokens.len() * 5);
    let mut prev_line = 0u32;
    let mut prev_start = 0u32;
    for tok in raw_tokens {
        let delta_line = tok.line.saturating_sub(prev_line);
        let delta_start = if delta_line == 0 {
            tok.start.saturating_sub(prev_start)
        } else {
            tok.start
        };
        encoded.push(delta_line);
        encoded.push(delta_start);
        encoded.push(tok.length);
        encoded.push(tok.token_type);
        encoded.push(tok.modifiers);
        prev_line = tok.line;
        prev_start = tok.start;
    }
    encoded
}

fn classify_lex_token(
    kind: &TokenKind,
    prev: Option<&TokenKind>,
    next: Option<&TokenKind>,
    line_chars: &[char],
    col_idx: usize,
    declared_types: &BTreeSet<String>,
    declared_fns: &BTreeSet<String>,
) -> Option<(u32, u32, usize)> {
    match kind {
        TokenKind::Ident(s) => {
            let len = s.chars().count();
            if matches!(prev, Some(TokenKind::Hash)) {
                return Some((TOK_MACRO, 0, len));
            }
            if is_mode_or_grade_keyword(s) {
                return Some((TOK_MODIFIER, 0, len));
            }
            if is_core_keyword(s) {
                return Some((TOK_KEYWORD, 0, len));
            }
            if is_builtin_type(s) || declared_types.contains(s) {
                let mods = if matches!(
                    prev,
                    Some(TokenKind::Ident(p)) if matches!(p.as_str(), "struct" | "enum" | "effect" | "spec")
                ) {
                    MOD_DECLARATION
                } else {
                    0
                };
                return Some((TOK_TYPE, mods, len));
            }
            if matches!(
                prev,
                Some(TokenKind::Ident(p)) if matches!(p.as_str(), "fn" | "op" | "predicate")
            ) {
                return Some((TOK_FUNCTION, MOD_DECLARATION, len));
            }
            if matches!(next, Some(TokenKind::LParen))
                || declared_fns.contains(s)
                || is_builtin_fn(s)
            {
                return Some((TOK_FUNCTION, 0, len));
            }
            if s.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                return Some((TOK_TYPE, 0, len));
            }
            Some((TOK_VARIABLE, 0, len))
        }
        TokenKind::Int(n) => {
            let len = measure_number_len(line_chars, col_idx);
            // Highlight QTT grades `0` and `1` as `modifier` when in qualifier position
            // (e.g. `x: 1 once Sender`, `p: 0 Int`).
            let is_grade_pos = (*n == 0 || *n == 1)
                && matches!(
                    prev,
                    Some(TokenKind::Colon | TokenKind::Comma | TokenKind::LParen)
                )
                && matches!(
                    next,
                    Some(TokenKind::Ident(nxt))
                        if is_mode_or_grade_keyword(nxt)
                            || is_builtin_type(nxt)
                            || declared_types.contains(nxt)
                            || nxt.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                );
            if is_grade_pos {
                Some((TOK_MODIFIER, 0, len))
            } else {
                Some((TOK_NUMBER, 0, len))
            }
        }
        TokenKind::FloatLit(_) => Some((TOK_NUMBER, 0, measure_number_len(line_chars, col_idx))),
        TokenKind::StrLit(_) => Some((TOK_STRING, 0, token_char_width(line_chars, col_idx))),
        TokenKind::Hash => Some((TOK_MACRO, 0, 1)),
        TokenKind::DotDotEq => Some((TOK_OPERATOR, 0, 3)),
        TokenKind::DotDot
        | TokenKind::ColonColon
        | TokenKind::ColonEq
        | TokenKind::Shl
        | TokenKind::Shr
        | TokenKind::Le
        | TokenKind::Ge
        | TokenKind::EqEq
        | TokenKind::BangEq
        | TokenKind::AndAnd
        | TokenKind::OrOr
        | TokenKind::PipeGt
        | TokenKind::Arrow
        | TokenKind::FatArrow => Some((TOK_OPERATOR, 0, 2)),
        TokenKind::Pipe
        | TokenKind::Caret
        | TokenKind::Bang
        | TokenKind::Plus
        | TokenKind::Minus
        | TokenKind::Star
        | TokenKind::Slash
        | TokenKind::Percent
        | TokenKind::Amp
        | TokenKind::Lt
        | TokenKind::Gt
        | TokenKind::Eq => Some((TOK_OPERATOR, 0, 1)),
        TokenKind::LParen
        | TokenKind::RParen
        | TokenKind::LBrace
        | TokenKind::RBrace
        | TokenKind::LBracket
        | TokenKind::RBracket
        | TokenKind::Comma
        | TokenKind::Semi
        | TokenKind::Colon
        | TokenKind::Dot
        | TokenKind::Eof => None,
    }
}

fn measure_number_len(chars: &[char], start: usize) -> usize {
    let mut i = start;
    if chars.get(i) == Some(&'0')
        && matches!(chars.get(i + 1), Some(&'x' | &'X'))
    {
        i += 2;
        while let Some(&c) = chars.get(i) {
            if c.is_ascii_hexdigit() || c == '_' {
                i += 1;
            } else {
                break;
            }
        }
        return (i - start).max(1);
    }
    while let Some(&c) = chars.get(i) {
        if c.is_ascii_digit() || c == '_' {
            i += 1;
        } else {
            break;
        }
    }
    if chars.get(i) == Some(&'.') && chars.get(i + 1).is_some_and(char::is_ascii_digit) {
        i += 1;
        while let Some(&c) = chars.get(i) {
            if c.is_ascii_digit() || c == '_' {
                i += 1;
            } else {
                break;
            }
        }
    }
    if matches!(chars.get(i), Some(&'e' | &'E')) {
        let mut exp = i + 1;
        if matches!(chars.get(exp), Some(&'+' | &'-')) {
            exp += 1;
        }
        if chars.get(exp).is_some_and(char::is_ascii_digit) {
            i = exp;
            while let Some(&c) = chars.get(i) {
                if c.is_ascii_digit() || c == '_' {
                    i += 1;
                } else {
                    break;
                }
            }
        }
    }
    (i - start).max(1)
}

fn collect_comment_tokens(source: &str) -> Vec<RawSemanticToken> {
    let mut out = Vec::new();
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 0u32;
    let mut utf16_col = 0u32;
    let mut in_string = false;

    while i < len {
        let ch = source[i..].chars().next().expect("valid UTF-8");
        let ch_len = ch.len_utf8();

        if in_string {
            if ch == '\\' && i + ch_len < len {
                let next_ch = source[i + ch_len..].chars().next().expect("valid UTF-8");
                i += ch_len + next_ch.len_utf8();
                utf16_col += (ch.len_utf16() + next_ch.len_utf16()) as u32;
                continue;
            }
            if ch == '"' {
                in_string = false;
            } else if ch == '\n' {
                in_string = false;
                line += 1;
                utf16_col = 0;
                i += ch_len;
                continue;
            }
            i += ch_len;
            utf16_col += ch.len_utf16() as u32;
            continue;
        }

        if ch == '"' {
            in_string = true;
            i += ch_len;
            utf16_col += ch.len_utf16() as u32;
            continue;
        }

        if ch == '\n' {
            line += 1;
            utf16_col = 0;
            i += ch_len;
            continue;
        }

        // `//` line comment or `; expect-error:` comment
        if (ch == '/' && i + 1 < len && bytes[i + 1] == b'/')
            || (ch == ';' && source[i + 1..].trim_start().starts_with("expect-error:"))
        {
            let start_col = utf16_col;
            let mut comment_utf16 = 0u32;
            while i < len && bytes[i] != b'\n' {
                let c = source[i..].chars().next().expect("valid UTF-8");
                if c != '\r' {
                    comment_utf16 += c.len_utf16() as u32;
                }
                i += c.len_utf8();
            }
            if comment_utf16 > 0 {
                out.push(RawSemanticToken {
                    line,
                    start: start_col,
                    length: comment_utf16,
                    token_type: TOK_COMMENT,
                    modifiers: 0,
                });
            }
            continue;
        }

        // Nested `/* ... */` block comment (split across lines for LSP compliance)
        if ch == '/' && i + 1 < len && bytes[i + 1] == b'*' {
            let mut depth = 1usize;
            let mut seg_start = utf16_col;
            let mut seg_len = 2u32;
            i += 2;
            utf16_col += 2;
            while i < len && depth > 0 {
                if bytes[i] == b'\n' {
                    if seg_len > 0 {
                        out.push(RawSemanticToken {
                            line,
                            start: seg_start,
                            length: seg_len,
                            token_type: TOK_COMMENT,
                            modifiers: 0,
                        });
                    }
                    line += 1;
                    utf16_col = 0;
                    seg_start = 0;
                    seg_len = 0;
                    i += 1;
                } else if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                    utf16_col += 2;
                    seg_len += 2;
                } else if i + 1 < len && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                    utf16_col += 2;
                    seg_len += 2;
                } else {
                    let c = source[i..].chars().next().expect("valid UTF-8");
                    let u16_len = c.len_utf16() as u32;
                    if c != '\r' {
                        seg_len += u16_len;
                    }
                    utf16_col += u16_len;
                    i += c.len_utf8();
                }
            }
            if seg_len > 0 {
                out.push(RawSemanticToken {
                    line,
                    start: seg_start,
                    length: seg_len,
                    token_type: TOK_COMMENT,
                    modifiers: 0,
                });
            }
            continue;
        }

        i += ch_len;
        utf16_col += ch.len_utf16() as u32;
    }

    out
}

fn is_mode_or_grade_keyword(s: &str) -> bool {
    matches!(
        s,
        "unique"
            | "aliased"
            | "once"
            | "many"
            | "local"
            | "global"
            | "secret"
            | "Aff"
            | "Rel"
            | "omega"
            | "mut"
            | "comptime"
            | "pure"
    )
}

fn is_core_keyword(s: &str) -> bool {
    matches!(
        s,
        "fn" | "extern"
            | "struct"
            | "enum"
            | "let"
            | "if"
            | "else"
            | "for"
            | "in"
            | "while"
            | "loop"
            | "break"
            | "continue"
            | "return"
            | "match"
            | "where"
            | "effect"
            | "op"
            | "provide"
            | "with"
            | "perform"
            | "defer"
            | "resume"
            | "region"
            | "lazy"
            | "thunk"
            | "force"
            | "spec"
            | "predicate"
            | "invariant"
            | "ensures"
            | "proof"
            | "decreases"
            | "assert"
            | "defeq"
            | "forall"
            | "exists"
            | "zoom"
            | "zoom_chain"
            | "proven"
            | "claim"
            | "witness"
            | "collapse"
            | "preserve"
            | "mode"
            | "via"
            | "edges"
            | "allow_ts_lift"
            | "sequential_bounded"
            | "obs"
            | "true"
            | "false"
            | "context_local"
    )
}

fn is_builtin_type(s: &str) -> bool {
    matches!(
        s,
        "Int"
            | "Nat"
            | "Float"
            | "U8"
            | "U32"
            | "U64"
            | "I64"
            | "Usize"
            | "Bool"
            | "String"
            | "Unit"
            | "Array"
            | "Cap"
            | "Lazy"
            | "Stream"
            | "View"
            | "Seq"
            | "Vec"
            | "Option"
            | "Result"
            | "IO"
            | "LinearOneShot"
            | "AbortiveOneShot"
            | "Multishot"
            | "TI"
            | "TS"
            | "LIVE"
    )
}

fn is_builtin_fn(s: &str) -> bool {
    matches!(
        s,
        "declassify_ct"
            | "ct_eq"
            | "print_int"
            | "print_str"
            | "print_float"
            | "read_file"
            | "write_file"
            | "old"
            | "range"
            | "filter"
            | "map"
            | "take"
            | "fold"
            | "sum"
    )
}

// ============================================================================
// Hover, DocumentSymbol, Definition, & Completion Helpers
// ============================================================================

fn word_at_position(source: &str, line_0: usize, utf16_col: usize) -> Option<(String, Value)> {
    let line_str = source.lines().nth(line_0)?.trim_end_matches('\r');
    let chars: Vec<char> = line_str.chars().collect();
    if chars.is_empty() {
        return None;
    }

    // Convert UTF-16 character column to Rust char index.
    let mut col = 0usize;
    let mut acc_u16 = 0usize;
    for (idx, &ch) in chars.iter().enumerate() {
        if acc_u16 >= utf16_col {
            col = idx;
            break;
        }
        acc_u16 += ch.len_utf16();
        col = idx + 1;
    }
    if col >= chars.len() {
        col = chars.len().saturating_sub(1);
    }

    let is_ident_char = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    if !is_ident_char(chars[col]) {
        if col > 0 && is_ident_char(chars[col - 1]) {
            col -= 1;
        } else {
            return None;
        }
    }

    let mut start = col;
    while start > 0 && is_ident_char(chars[start - 1]) {
        start -= 1;
    }
    let mut end = col + 1;
    while end < chars.len() && is_ident_char(chars[end]) {
        end += 1;
    }

    let word: String = chars[start..end].iter().collect();
    let start_u16: usize = chars.iter().take(start).map(|c| c.len_utf16()).sum();
    let end_u16: usize = chars.iter().take(end).map(|c| c.len_utf16()).sum();
    let range = json!({
        "start": { "line": line_0, "character": start_u16 },
        "end": { "line": line_0, "character": end_u16 },
    });
    Some((word, range))
}

fn completion_prefix(source: &str, line_0: usize, utf16_col: usize) -> String {
    let Some(line_str) = source.lines().nth(line_0) else {
        return String::new();
    };
    let chars: Vec<char> = line_str.trim_end_matches('\r').chars().collect();
    let mut col = 0usize;
    let mut acc_u16 = 0usize;
    for (idx, &ch) in chars.iter().enumerate() {
        if acc_u16 >= utf16_col {
            col = idx;
            break;
        }
        acc_u16 += ch.len_utf16();
        col = idx + 1;
    }
    let mut start = col;
    while start > 0 {
        let c = chars[start - 1];
        if c.is_alphanumeric() || c == '_' || c == '#' || c == ':' {
            start -= 1;
        } else {
            break;
        }
    }
    chars[start..col].iter().collect()
}

fn item_name_str(item: &Item) -> &str {
    match item {
        Item::Effect(e) => &e.name,
        Item::Spec(s) => &s.name,
        Item::Struct(s) => &s.name,
        Item::Enum(e) => &e.name,
        Item::ExternFn(ef) => &ef.name,
        Item::Fn(f) => &f.name,
        Item::Zoom(z) => &z.name,
        Item::ZoomChain(zc) => &zc.name,
    }
}

fn item_span_of(item: &Item) -> Span {
    match item {
        Item::Effect(e) => e.span,
        Item::Spec(s) => s.span,
        Item::Struct(s) => s.span,
        Item::Enum(e) => e.span,
        Item::ExternFn(ef) => ef.span,
        Item::Fn(f) => f.span,
        Item::Zoom(z) => z.span,
        Item::ZoomChain(zc) => zc.span,
    }
}

fn find_enclosing_fn(program: &Program, cursor_line_1based: usize) -> Option<&FnDecl> {
    let mut best: Option<&FnDecl> = None;
    for item in &program.items {
        if let Item::Fn(f) = item
            && f.span.line <= cursor_line_1based
        {
            best = Some(f);
        }
    }
    best
}

fn find_definition_in_doc(
    doc: &DocumentState,
    ident: &str,
    cursor_line_1based: usize,
) -> Option<Value> {
    let lines: Vec<&str> = doc.text.lines().collect();
    if let Ok(program) = parse_program(&doc.text) {
        for item in &program.items {
            if item_name_str(item) == ident {
                let range = ident_range_on_line(item_span_of(item).line, ident, &lines);
                return Some(json!({ "uri": doc.uri, "range": range }));
            }
            match item {
                Item::Enum(en) => {
                    if let Some(v) = en.variants.iter().find(|v| v.name == ident) {
                        let range = ident_range_on_line(v.span.line, ident, &lines);
                        return Some(json!({ "uri": doc.uri, "range": range }));
                    }
                }
                Item::Effect(eff) => {
                    if let Some(op) = eff.ops.iter().find(|o| o.name == ident) {
                        let range = ident_range_on_line(op.span.line, ident, &lines);
                        return Some(json!({ "uri": doc.uri, "range": range }));
                    }
                }
                Item::Spec(spec) => {
                    if let Some(p) = spec.predicates.iter().find(|p| p.name == ident) {
                        let range = ident_range_on_line(p.span.line, ident, &lines);
                        return Some(json!({ "uri": doc.uri, "range": range }));
                    }
                    if let Some(op) = spec.ops.iter().find(|o| o.name == ident) {
                        let range = ident_range_on_line(op.span.line, ident, &lines);
                        return Some(json!({ "uri": doc.uri, "range": range }));
                    }
                }
                _ => {}
            }
        }

        if cursor_line_1based > 0
            && let Some(enclosing_fn) = find_enclosing_fn(&program, cursor_line_1based)
        {
            if let Some(param) = enclosing_fn.params.iter().find(|p| p.name == ident) {
                let range = ident_range_on_line(param.span.line, ident, &lines);
                return Some(json!({ "uri": doc.uri, "range": range }));
            }
            if let Some(let_span) = find_let_span(&enclosing_fn.body, ident) {
                let range = ident_range_on_line(let_span.line, ident, &lines);
                return Some(json!({ "uri": doc.uri, "range": range }));
            }
        }
    }
    None
}

fn find_let_span(block: &Block, target: &str) -> Option<Span> {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { name, span, .. } if name == target => return Some(*span),
            Stmt::LetTuple { bindings, .. } => {
                if let Some(b) = bindings.iter().find(|b| b.name == target) {
                    return Some(b.span);
                }
            }
            Stmt::For { var, span, body, .. } => {
                if var == target {
                    return Some(*span);
                }
                if let Some(found) = find_let_span(body, target) {
                    return Some(found);
                }
            }
            Stmt::While { body, .. } | Stmt::Loop { body, .. } | Stmt::Defer { body, .. } => {
                if let Some(found) = find_let_span(body, target) {
                    return Some(found);
                }
            }
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                if let Some(found) = find_let_span(then_block, target) {
                    return Some(found);
                }
                if let Some(eb) = else_block
                    && let Some(found) = find_let_span(eb, target)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_let_names(block: &Block, out: &mut Vec<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { name, .. } => out.push(name.clone()),
            Stmt::LetTuple { bindings, .. } => {
                for b in bindings {
                    out.push(b.name.clone());
                }
            }
            Stmt::For { var, body, .. } => {
                out.push(var.clone());
                collect_let_names(body, out);
            }
            Stmt::While { body, .. } | Stmt::Loop { body, .. } | Stmt::Defer { body, .. } => {
                collect_let_names(body, out);
            }
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                collect_let_names(then_block, out);
                if let Some(eb) = else_block {
                    collect_let_names(eb, out);
                }
            }
            _ => {}
        }
    }
}

fn ident_range_on_line(line_1based: usize, ident: &str, lines: &[&str]) -> Value {
    if line_1based == 0 || lines.is_empty() {
        return json!({
            "start": { "line": 0, "character": 0 },
            "end": { "line": 0, "character": ident.encode_utf16().count().max(1) },
        });
    }
    let line_idx = (line_1based - 1).min(lines.len().saturating_sub(1));
    let line_str = lines[line_idx].trim_end_matches('\r');
    let ident_u16 = ident.encode_utf16().count();

    // Find whole-word occurrence of `ident` on `line_str`.
    let mut search_start = 0usize;
    while let Some(rel) = line_str[search_start..].find(ident) {
        let byte_start = search_start + rel;
        let byte_end = byte_start + ident.len();
        let before_ok = line_str[..byte_start]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        let after_ok = line_str[byte_end..]
            .chars()
            .next()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        if before_ok && after_ok {
            let start_u16 = line_str[..byte_start].encode_utf16().count();
            return json!({
                "start": { "line": line_idx, "character": start_u16 },
                "end": { "line": line_idx, "character": start_u16 + ident_u16 },
            });
        }
        search_start = byte_end;
    }

    json!({
        "start": { "line": line_idx, "character": 0 },
        "end": { "line": line_idx, "character": ident_u16.max(1) },
    })
}

fn item_to_document_symbol(item: &Item, lines: &[&str], next_item_line: Option<usize>) -> Value {
    let start_span = item_span_of(item);
    let name = item_name_str(item);
    let start_line_0 = start_span.line.saturating_sub(1).min(lines.len().saturating_sub(1));
    let end_line_0 = match next_item_line {
        Some(next_l) if next_l > start_span.line => (next_l - 2).min(lines.len().saturating_sub(1)),
        _ => lines.len().saturating_sub(1),
    }
    .max(start_line_0);
    let end_col = lines
        .get(end_line_0)
        .map_or(0, |l| l.trim_end_matches('\r').encode_utf16().count());

    let range = json!({
        "start": { "line": start_line_0, "character": 0 },
        "end": { "line": end_line_0, "character": end_col },
    });
    let selection_range = ident_range_on_line(start_span.line, name, lines);

    let (kind, detail, children) = match item {
        Item::Fn(f) => (
            12u32,
            format_fn_signature(f),
            Vec::<Value>::new(),
        ),
        Item::ExternFn(ef) => (
            12u32,
            format_extern_fn_signature(ef),
            Vec::<Value>::new(),
        ),
        Item::Struct(s) => {
            let kids = s
                .fields
                .iter()
                .map(|field| {
                    let fr = ident_range_on_line(field.span.line, &field.name, lines);
                    json!({
                        "name": field.name,
                        "detail": format_type_expr(&field.ty),
                        "kind": 8,
                        "range": fr,
                        "selectionRange": fr,
                    })
                })
                .collect();
            (23u32, format!("struct ({} fields)", s.fields.len()), kids)
        }
        Item::Enum(e) => {
            let kids = e
                .variants
                .iter()
                .map(|v| {
                    let vr = ident_range_on_line(v.span.line, &v.name, lines);
                    json!({
                        "name": v.name,
                        "detail": format!("{} payload(s)", v.fields.len()),
                        "kind": 22,
                        "range": vr,
                        "selectionRange": vr,
                    })
                })
                .collect();
            (10u32, format!("enum ({} variants)", e.variants.len()), kids)
        }
        Item::Effect(e) => {
            let kids = e
                .ops
                .iter()
                .map(|op| {
                    let opr = ident_range_on_line(op.span.line, &op.name, lines);
                    json!({
                        "name": op.name,
                        "detail": format!("op -> {}", format_type_expr(&op.ret_ty)),
                        "kind": 6,
                        "range": opr,
                        "selectionRange": opr,
                    })
                })
                .collect();
            (11u32, format!("effect : {}", e.cfl), kids)
        }
        Item::Spec(s) => {
            let mut kids = Vec::new();
            for p in &s.predicates {
                let pr = ident_range_on_line(p.span.line, &p.name, lines);
                kids.push(json!({
                    "name": p.name,
                    "detail": "predicate (Prop_0)",
                    "kind": 12,
                    "range": pr,
                    "selectionRange": pr,
                }));
            }
            for op in &s.ops {
                let opr = ident_range_on_line(op.span.line, &op.name, lines);
                kids.push(json!({
                    "name": op.name,
                    "detail": format!("spec op -> {}", format_type_expr(&op.ret_ty)),
                    "kind": 6,
                    "range": opr,
                    "selectionRange": opr,
                }));
            }
            (
                3u32,
                format!(
                    "spec (preds={}, invs={}, ops={})",
                    s.predicates.len(),
                    s.invariants.len(),
                    s.ops.len()
                ),
                kids,
            )
        }
        Item::Zoom(z) => (
            24u32,
            format!("{} <=[{}] {}", z.source_layer, z.claimed_badge, z.target_layer),
            Vec::<Value>::new(),
        ),
        Item::ZoomChain(zc) => (
            24u32,
            format!("<=[{}] ({} edges)", zc.claimed_badge, zc.edges.len()),
            Vec::<Value>::new(),
        ),
    };

    json!({
        "name": name,
        "detail": detail,
        "kind": kind,
        "range": range,
        "selectionRange": selection_range,
        "children": children,
    })
}

fn def_kind_to_symbol_kind(kind: qme_salsa::DefKind) -> u32 {
    match kind {
        qme_salsa::DefKind::Fn | qme_salsa::DefKind::ExternFn => 12,
        qme_salsa::DefKind::Struct => 23,
        qme_salsa::DefKind::Enum => 10,
        qme_salsa::DefKind::Effect => 11,
        qme_salsa::DefKind::Spec => 3,
        qme_salsa::DefKind::Zoom | qme_salsa::DefKind::ZoomChain => 24,
    }
}

fn format_param(p: &Param) -> String {
    let mut parts = Vec::new();
    parts.push(p.grade.to_string());
    parts.push(p.mode.to_string());
    if p.is_secret || p.ty.is_secret {
        parts.push("secret".to_string());
    }
    format!("{}: {} ({})", p.name, format_type_expr(&p.ty), parts.join(", "))
}

fn format_type_expr(ty: &TypeExpr) -> String {
    let base = match &ty.kind {
        TypeKind::Unit => "()".to_string(),
        TypeKind::Bool => "Bool".to_string(),
        TypeKind::Nat => "Nat".to_string(),
        TypeKind::Int => "Int".to_string(),
        TypeKind::Float => "Float".to_string(),
        TypeKind::U8 => "U8".to_string(),
        TypeKind::U32 => "U32".to_string(),
        TypeKind::U64 => "U64".to_string(),
        TypeKind::I64 => "I64".to_string(),
        TypeKind::Usize => "Usize".to_string(),
        TypeKind::String => "String".to_string(),
        TypeKind::View => "View".to_string(),
        TypeKind::Cap(eff) => format!("Cap<{eff}>"),
        TypeKind::Lazy(inner) => format!("Lazy<{}>", format_type_expr(inner)),
        TypeKind::Infer => "_".to_string(),
        TypeKind::Tuple(elems) => {
            let inner: Vec<String> = elems.iter().map(format_type_expr).collect();
            format!("({})", inner.join(", "))
        }
        TypeKind::Refined { var, base, pred } => {
            format!("{{ {var}: {} | {pred} }}", format_type_expr(base))
        }
        TypeKind::Named {
            name,
            type_args,
            value_indices,
        } => {
            if type_args.is_empty() && value_indices.is_empty() {
                name.clone()
            } else {
                let mut args: Vec<String> = type_args.iter().map(format_type_expr).collect();
                args.extend(value_indices.iter().map(ToString::to_string));
                format!("{name}<{}>", args.join(", "))
            }
        }
        TypeKind::Fn {
            params,
            ret,
            effects,
            ..
        } => {
            let ps: Vec<String> = params.iter().map(format_type_expr).collect();
            let eff = if effects.is_empty() {
                String::new()
            } else {
                format!(" ! ({})", effects.join(" + "))
            };
            format!("fn({}) -> {}{eff}", ps.join(", "), format_type_expr(ret))
        }
    };
    if ty.is_secret {
        format!("secret {base}")
    } else {
        base
    }
}

fn format_fn_signature(f: &FnDecl) -> String {
    let prefix = if f.is_comptime { "comptime fn" } else { "fn" };
    let tparams = if f.type_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", f.type_params.join(", "))
    };
    let params: Vec<String> = f.params.iter().map(format_param).collect();
    let eff = if f.effects.is_empty() {
        String::new()
    } else {
        format!(" ! ({})", f.effects.join(" + "))
    };
    format!(
        "{prefix} {}{tparams}({}) -> {}{eff}",
        f.name,
        params.join(", "),
        format_type_expr(&f.ret_ty)
    )
}

fn format_extern_fn_signature(ef: &ExternFnDecl) -> String {
    let params: Vec<String> = ef.params.iter().map(format_param).collect();
    let eff = if ef.effects.is_empty() {
        String::new()
    } else {
        format!(" ! ({})", ef.effects.join(" + "))
    };
    format!(
        "extern fn {}({}) -> {}{eff}",
        ef.name,
        params.join(", "),
        format_type_expr(&ef.ret_ty)
    )
}

fn format_param_hover(fn_name: &str, p: &Param) -> String {
    format!(
        "```qme\n{}: {}\n```\n\n- **Kind:** parameter of `fn {fn_name}`\n- **QTT Grade:** `{}`\n- **OxCaml Mode:** `{}`\n- **Constant-Time Secret:** `{}`",
        p.name,
        format_type_expr(&p.ty),
        p.grade,
        p.mode,
        p.is_secret || p.ty.is_secret,
    )
}

fn format_item_hover(item: &Item, def_tree: Option<&DefInfoTree>, smt_discharged: usize) -> String {
    let mut md = String::new();
    match item {
        Item::Fn(f) => {
            let _ = writeln!(md, "```qme\n{}\n```", format_fn_signature(f));
            if !f.effects.is_empty() {
                let _ = writeln!(md, "- **Effects:** `{}`", f.effects.join(" + "));
            } else {
                let _ = writeln!(md, "- **Effects:** pure (`∅`)");
            }
            if !f.params.is_empty() {
                let summary: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| format!("`{}`: `{}` `{}`", p.name, p.grade, p.mode))
                    .collect();
                let _ = writeln!(md, "- **Parameter Grades & Modes:** {}", summary.join(", "));
            }
            let _ = writeln!(md, "- **SMT Obligations Discharged:** `{smt_discharged}`");
        }
        Item::ExternFn(ef) => {
            let _ = writeln!(md, "```qme\n{}\n```", format_extern_fn_signature(ef));
            let _ = writeln!(
                md,
                "- **Effects:** {}",
                if ef.effects.is_empty() {
                    "pure (`∅`)".to_string()
                } else {
                    format!("`{}`", ef.effects.join(" + "))
                }
            );
        }
        Item::Struct(s) => {
            format_struct_hover(s, &mut md);
        }
        Item::Enum(e) => {
            format_enum_hover(e, &mut md);
        }
        Item::Effect(e) => {
            format_effect_hover(e, &mut md);
        }
        Item::Spec(s) => {
            format_spec_hover(s, &mut md);
        }
        Item::Zoom(z) => {
            format_zoom_hover(z, &mut md);
        }
        Item::ZoomChain(zc) => {
            format_zoom_chain_hover(zc, &mut md);
        }
    }

    if let Some(tree) = def_tree {
        if let Some(dz) = &tree.debug_zoom {
            let _ = writeln!(
                md,
                "- **Inferred Debug Zoom (`Obs_0`):** `{}` (stmts={}, loops={})",
                dz.badge_label, dz.l0.statement_count, dz.l0.loop_count
            );
        }
        if let Some(badge) = tree.verified_zoom_badge {
            let _ = writeln!(md, "- **Verified Semantic Zoom Badge:** `{badge}`");
        }
        let _ = writeln!(
            md,
            "- **Salsa Content Hash:** `{}`",
            tree.content_hash.short_hex()
        );
    }

    md.trim_end().to_string()
}

fn format_struct_hover(s: &StructDecl, md: &mut String) {
    let tparams = if s.type_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", s.type_params.join(", "))
    };
    let _ = writeln!(md, "```qme\nstruct {}{tparams} {{", s.name);
    for f in &s.fields {
        let _ = writeln!(md, "  {}: {},", f.name, format_type_expr(&f.ty));
    }
    let _ = writeln!(md, "}}\n```");
}

fn format_enum_hover(e: &EnumDecl, md: &mut String) {
    let tparams = if e.type_params.is_empty() {
        String::new()
    } else {
        format!("<{}>", e.type_params.join(", "))
    };
    let _ = writeln!(md, "```qme\nenum {}{tparams} {{", e.name);
    for v in &e.variants {
        if v.fields.is_empty() {
            let _ = writeln!(md, "  {},", v.name);
        } else {
            let fs: Vec<String> = v.fields.iter().map(format_type_expr).collect();
            let _ = writeln!(md, "  {}({}),", v.name, fs.join(", "));
        }
    }
    let _ = writeln!(md, "}}\n```");
}

fn format_effect_hover(e: &EffectDecl, md: &mut String) {
    let _ = writeln!(md, "```qme\neffect {} : {} {{", e.name, e.cfl);
    for op in &e.ops {
        let ps: Vec<String> = op.params.iter().map(format_param).collect();
        let _ = writeln!(
            md,
            "  op {}({}) -> {}",
            op.name,
            ps.join(", "),
            format_type_expr(&op.ret_ty)
        );
    }
    let _ = writeln!(md, "}}\n```");
    let _ = writeln!(md, "- **Control-Flow Linearity (`F°_eff`):** `{}`", e.cfl);
}

fn format_spec_hover(s: &SpecDecl, md: &mut String) {
    let _ = writeln!(
        md,
        "```qme\nspec {} // Prop_0 (Grade-0 erased before MIR)\n```",
        s.name
    );
    let _ = writeln!(
        md,
        "- **Predicates:** `{}` | **Invariants:** `{}` | **Ops:** `{}`",
        s.predicates.len(),
        s.invariants.len(),
        s.ops.len()
    );
}

fn format_zoom_hover(z: &ZoomDecl, md: &mut String) {
    let _ = writeln!(
        md,
        "```qme\nzoom {} : {} <=[{}] {}\n```",
        z.name, z.source_layer, z.claimed_badge, z.target_layer
    );
    let _ = writeln!(
        md,
        "- **Claimed Badge:** `{}` | **Witnesses:** `{}` | **Invariants:** `{}`",
        z.claimed_badge,
        z.witnesses.len(),
        z.invariants.len()
    );
}

fn format_zoom_chain_hover(zc: &ZoomChainDecl, md: &mut String) {
    let _ = writeln!(
        md,
        "```qme\nzoom_chain {} <=[{}] {{ edges: [{}]; }}\n```",
        zc.name,
        zc.claimed_badge,
        zc.edges.join(", ")
    );
}

fn format_def_info_tree_hover(def: &DefInfoTree, smt_discharged: usize) -> String {
    let mut md = format!("```qme\n{} {}\n```\n", def.def_kind, def.def_name);
    if !def.effect_row.is_empty() {
        let _ = writeln!(md, "- **Effects:** `{}`", def.effect_row.join(" + "));
    }
    if let Some(badge) = def.verified_zoom_badge {
        let _ = writeln!(md, "- **Verified Zoom Badge:** `{badge}`");
    }
    let _ = writeln!(md, "- **SMT Obligations Discharged:** `{smt_discharged}`");
    let _ = writeln!(md, "- **Salsa Content Hash:** `{}`", def.content_hash.short_hex());
    md.trim_end().to_string()
}

fn builtin_hover_doc(ident: &str) -> Option<&'static str> {
    match ident {
        "unique" => Some("**OxCaml Uniqueness Axis (`unique`)**: Guarantees no past aliases exist; permits zero-copy in-place mutation (`arr[i] = v`, `s.field = v`)."),
        "aliased" => Some("**OxCaml Uniqueness Axis (`aliased`)**: May share immutable references across multiple readers; forbids in-place mutation."),
        "once" => Some("**OxCaml Linearity Axis (`once`)**: Future-facing single-use obligation; statically rejected across multishot resumptions and abortive exits unless lexically discharged via `defer`."),
        "many" => Some("**OxCaml Linearity Axis (`many`)**: May be invoked or consumed arbitrarily many times; cannot capture `once` or `unique` bindings."),
        "local" => Some("**OxCaml Locality Axis (`local`)**: Stack/region-allocated value that cannot escape its enclosing `region` into `global` scope (replaces `'a` lifetimes)."),
        "global" => Some("**OxCaml Locality Axis (`global`)**: Unrestricted lifetime scope; may escape regions and be returned from functions."),
        "secret" => Some("**Constant-Time Security Qualifier (`secret`)**: Forbids secret-dependent branches (`if`/`while`/`match`), secret memory indexing, and variable-time `/` or `%`. Only `declassify_ct(...)` clears secrecy."),
        "Aff" => Some("**QTT Semiring Grade (`Aff`)**: Affine usage — consumed at most once (0 or 1 times)."),
        "Rel" => Some("**QTT Semiring Grade (`Rel`)**: Relevant usage — consumed at least once."),
        "omega" => Some("**QTT Semiring Grade (`omega`)**: Unrestricted usage (default for `Exec` values)."),
        "effect" => Some("**Algebraic Effect Declaration (`effect`)**: Declares a lexical capability with explicit Control-Flow Linearity (`LinearOneShot`, `AbortiveOneShot`, or `Multishot`)."),
        "provide" => Some("**Lexical Effect Handler (`provide`)**: Installs a lexically-scoped capability `Cap<Eff>` with user-defined operation clauses."),
        "perform" => Some("**Effect Invocation (`perform`)**: Invokes an operation on a lexically-scoped capability (`perform cap.op(args)`)."),
        "defer" => Some("**Lexical Resource Discharge (`defer`)**: Registers a pure cleanup action executed on abortive exits so `once` handles are safely discharged."),
        "resume" => Some("**Continuation Resumption (`resume`)**: Resumes the suspended computation inside a `provide` handler clause."),
        "lazy" | "Lazy" | "force" => Some("**CBPV Lazy Thunk (`lazy` / `Lazy<T>` / `force`)**: Explicit Call-By-Push-Value suspended computation (`once Lazy<T>` single-force or `many Lazy<T>` memoized)."),
        "Stream" => Some("**Fused Lazy Stream (`Stream<T>`)**: Zero-allocation pull-based lazy stream deforested into a single tight loop during codegen."),
        "range" => Some("**Lazy Range Source (`range(start, end)`)**: Produces a fused `Stream<Int>` over `[start, end)` with zero intermediate allocation."),
        "filter" => Some("**Lazy Stream Filter (`filter(stream, pred)`)**: Retains elements satisfying `pred` inside a fused pipeline (`|> filter(|x| ...)`)."),
        "map" => Some("**Lazy Stream Map (`map(stream, f)`)**: Transforms stream elements lazily inside a fused pipeline (`|> map(|x| ...)`)."),
        "take" => Some("**Lazy Stream Prefix (`take(stream, n)`)**: Stops pulling after `n` elements (`range(0, 1_000_000_000) |> ... |> take(10)`)."),
        "fold" => Some("**Lazy Stream Fold (`fold(stream, init, f)`)**: Consumes a fused `Stream<T>` into an accumulator with zero heap allocation."),
        "sum" => Some("**Lazy Stream Sum (`sum(stream)`)**: Sums all elements of a fused numeric stream (`|> sum`)."),
        "spec" | "proof" => Some("**Grade-0 Verification (`Prop_0`)**: Pure terminating specification/proof construct erased completely before MIR (CBPV Fire Triangle)."),
        "obs" => Some("**Grade-0 Observation (`Obs_0`)**: Strictly observational probe/diagram block (`#probe(...)`) erased to `()` before MIR."),
        "zoom" | "zoom_chain" => Some("**Verified Semantic Zoom (`L0 <= L1 <= L2 <= L3`)**: Machine-checked refinement edge/chain with explicit liveness badge (`TI < TS < LIVE`), Event-B witnesses, and Asymmetric Mode Collapse."),
        "declassify_ct" => Some("**Explicit Constant-Time Audit Boundary (`declassify_ct`)**: Clears the `secret` taint at an audited release point."),
        "ct_eq" => Some("**Constant-Time Equality (`ct_eq(a, b)`)**: Compares integers, `Bool`, `String`, and arrays and tuples of them without stopping early. Lengths are public; the result is `secret` if either side is."),
        "TI" => Some("**Liveness Badge (`TI`)**: Termination-Insensitive refinement (`TI < TS < LIVE`)."),
        "TS" => Some("**Liveness Badge (`TS`)**: Termination-Sensitive refinement (`TI < TS < LIVE`)."),
        "LIVE" => Some("**Liveness Badge (`LIVE`)**: Full progress/liveness preservation (`TI < TS < LIVE`)."),
        _ => None,
    }
}

const COMPLETION_KEYWORDS: &[(&str, &str)] = &[
    ("fn", "function declaration"),
    ("comptime", "compile-time pure function/binding"),
    ("extern", "external function declaration"),
    ("struct", "struct type declaration"),
    ("enum", "algebraic enum declaration"),
    ("let", "local variable binding"),
    ("mut", "mutable binding qualifier"),
    ("if", "conditional branch"),
    ("else", "else branch"),
    ("for", "bounded range loop (TS)"),
    ("in", "range/provide body delimiter"),
    ("while", "conditional loop"),
    ("loop", "unbounded loop"),
    ("break", "exit enclosing loop"),
    ("continue", "next loop iteration"),
    ("return", "return from function"),
    ("match", "exhaustive pattern match"),
    ("where", "per-variant Prop_0 refinement"),
    ("effect", "algebraic effect declaration"),
    ("op", "effect/spec operation"),
    ("provide", "lexical effect handler"),
    ("with", "handler clauses"),
    ("perform", "invoke lexical effect op"),
    ("defer", "lexical abortive cleanup discharge"),
    ("resume", "resume handler continuation"),
    ("region", "lexical local allocation region"),
    ("lazy", "CBPV suspended lazy thunk"),
    ("thunk", "CBPV thunk expression"),
    ("force", "force a Lazy<T> thunk"),
    ("spec", "Grade-0 Prop_0 specification"),
    ("predicate", "Prop_0 predicate"),
    ("invariant", "Prop_0 invariant"),
    ("ensures", "Prop_0 postcondition"),
    ("proof", "Grade-0 Prop_0 proof block"),
    ("decreases", "termination metric"),
    ("assert", "SMT proof assertion"),
    ("defeq", "definitional equality check"),
    ("forall", "universal quantifier (Prop_0)"),
    ("exists", "existential quantifier (Prop_0)"),
    ("zoom", "Verified Semantic Zoom refinement edge"),
    ("zoom_chain", "Verified Semantic Zoom vertical chain"),
    ("witness", "Event-B gluing witness"),
    ("collapse", "Semantic Zoom collapse rule"),
    ("preserve", "Semantic Zoom preservation rule"),
    ("obs", "Grade-0 Obs_0 observational block"),
    ("true", "boolean literal"),
    ("false", "boolean literal"),
];

const COMPLETION_MODES_AND_GRADES: &[(&str, &str)] = &[
    ("unique", "OxCaml uniqueness mode (no past aliases)"),
    ("aliased", "OxCaml uniqueness mode (shared immutable)"),
    ("once", "OxCaml linearity mode (single-use future)"),
    ("many", "OxCaml linearity mode (repeatable future)"),
    ("local", "OxCaml locality mode (region-bound)"),
    ("global", "OxCaml locality mode (unrestricted scope)"),
    ("secret", "constant-time secret qualifier"),
    ("Aff", "QTT affine grade (at most once)"),
    ("Rel", "QTT relevant grade (at least once)"),
    ("omega", "QTT unrestricted grade"),
];

const COMPLETION_TYPES: &[(&str, &str)] = &[
    ("Int", "signed integer type"),
    ("Nat", "natural number type (>= 0)"),
    ("Float", "IEEE-754 float64 type"),
    ("U8", "8-bit unsigned integer"),
    ("U32", "32-bit unsigned integer"),
    ("U64", "64-bit unsigned integer"),
    ("I64", "64-bit signed integer"),
    ("Usize", "pointer-sized unsigned integer"),
    ("Bool", "boolean type"),
    ("String", "UTF-8 string type"),
    ("Unit", "unit type ()"),
    ("Array", "fixed/indexed array type Array<T, N>"),
    ("Cap", "lexical effect capability Cap<Eff>"),
    ("Lazy", "CBPV suspended computation Lazy<T>"),
    ("Stream", "fused zero-allocation lazy stream Stream<T>"),
    ("View", "Grade-0 Obs_0 visualization view"),
    ("LinearOneShot", "CFL: resumed exactly once"),
    ("AbortiveOneShot", "CFL: resumed at most once (may abort)"),
    ("Multishot", "CFL: may resume 0, 1, or many times"),
    ("TI", "Termination-Insensitive zoom badge"),
    ("TS", "Termination-Sensitive zoom badge"),
    ("LIVE", "Full Liveness zoom badge"),
    ("IO", "built-in linear I/O effect"),
];

const COMPLETION_BUILTINS: &[(&str, &str)] = &[
    ("declassify_ct", "clear secret taint at explicit audit boundary"),
    ("ct_eq", "constant-time equality of strings, arrays and tuples"),
    ("print_int", "print integer (IO)"),
    ("print_str", "print string (IO)"),
    ("print_float", "print float (IO)"),
    ("read_file", "read UTF-8 file (IO)"),
    ("write_file", "write UTF-8 file (IO)"),
    ("old", "pre-state value inside ensures (Prop_0)"),
    ("range", "fused lazy range stream range(start, end)"),
    ("filter", "fused lazy stream filter(stream, pred)"),
    ("map", "fused lazy stream map(stream, f)"),
    ("take", "fused lazy stream take(stream, n)"),
    ("fold", "fused lazy stream fold(stream, init, f)"),
    ("sum", "fused lazy stream sum(stream)"),
    ("#probe", "Obs_0 live probe marker"),
    ("#diagram", "Obs_0 diagram marker"),
];
