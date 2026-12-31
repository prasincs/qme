//! End-to-end tests for the Pure-Rust Incremental LSP Server (`qme lsp`)
//! and Editor Syntax Highlighting (`editors/`).

#![forbid(unsafe_code)]

use qme_harness::lsp::{
    LspServer, MAX_LSP_CONTENT_LENGTH, SEMANTIC_TOKEN_TYPES, compute_semantic_tokens,
    read_lsp_message, run_lsp_over_io, write_lsp_message,
};
use serde_json::{Value, json};
use std::io::{BufReader, Cursor};
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn sample_rich_qme() -> &'static str {
    r#"// Core-QME LSP showcase module
effect Yield : LinearOneShot {
  op emit(x: Int) -> Int
}

spec ChannelSpec {
  predicate bounded(len: Nat, cap: Nat) := len <= cap;
  invariant cap > 0;
  op push_spec(val: Int) -> Bool
    ensures res == true;
}

struct RingBuf {
  head: Nat,
  len: Nat,
}

enum Status {
  Ready(Int),
  Empty,
}

extern fn host_tick(n: Int) -> Int ! Yield;

comptime fn default_cap() -> Int {
  return 8;
}

fn push_slot(buf: unique RingBuf, key: secret Int, cap: { c: Nat | c > 0 }) -> (unique RingBuf, Bool) {
  let idx: { i: Nat | i < cap } = (buf.head + buf.len) % cap;
  let masked: secret Int = key ^ 0xFF;
  let _ = declassify_ct(masked);
  obs { #probe(idx, buf); }
  return (buf, true);
}

fn run_demo(cap: Nat) -> Int {
  let base: Int = default_cap();
  let st: Status = Status::Ready(base);
  match st {
    Status::Ready(v) => v + cap,
    Status::Empty => 0,
  }
}

zoom E01 : push_slot <=[TS] ChannelSpec {
  sequential_bounded: true;
  invariant buf.head == buf.head && cap > 0;
  witness slot_idx := (buf.head + buf.len) % cap;
  preserve mode buf: unique -> unique;
}

zoom_chain FullChannel <=[TS] {
  edges: [E01];
  allow_ts_lift: false;
}
"#
}

#[test]
fn lsp_full_lifecycle_diagnostics_tokens_hover_symbols_definition_completion() {
    let mut server = LspServer::new();

    // 1. initialize -> verify all advertised capabilities & semantic token legend
    let init_resp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {
            "processId": null,
            "rootUri": "file:///workspace",
            "capabilities": {}
        }
    }));
    assert_eq!(init_resp.len(), 1);
    let caps = &init_resp[0]["result"]["capabilities"];
    assert_eq!(caps["textDocumentSync"]["change"], 1);
    assert_eq!(caps["hoverProvider"], true);
    assert_eq!(caps["definitionProvider"], true);
    assert_eq!(caps["documentSymbolProvider"], true);
    assert!(caps["completionProvider"].is_object());
    let legend_types = caps["semanticTokensProvider"]["legend"]["tokenTypes"]
        .as_array()
        .expect("tokenTypes array");
    let legend_strs: Vec<&str> = legend_types
        .iter()
        .map(|v| v.as_str().expect("str"))
        .collect();
    assert_eq!(legend_strs, SEMANTIC_TOKEN_TYPES);

    // initialized notification produces no response
    assert!(
        server
            .handle_message(&json!({
                "jsonrpc": "2.0",
                "method": "initialized",
                "params": {}
            }))
            .is_empty()
    );

    // 2. didOpen valid rich file -> empty diagnostics
    let rich_uri = "file:///workspace/showcase.qme";
    let open_ok = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": rich_uri,
                "languageId": "qme",
                "version": 1,
                "text": sample_rich_qme()
            }
        }
    }));
    assert_eq!(open_ok.len(), 1);
    assert_eq!(open_ok[0]["method"], "textDocument/publishDiagnostics");
    assert_eq!(open_ok[0]["params"]["uri"], rich_uri);
    assert!(
        open_ok[0]["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array")
            .is_empty(),
        "expected clean diagnostics for showcase.qme, got: {:?}",
        open_ok[0]["params"]["diagnostics"]
    );

    // 3. didOpen adversarial error file (secret branch violation `E-CT-SecretBranch`) -> exact diagnostic!
    let bad_uri = "file:///workspace/adversarial.qme";
    let bad_src = r#"fn leak_secret(s: secret Int) -> Int {
  if s == 0 {
    return 1;
  }
  return 0;
}
"#;
    let open_bad = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": bad_uri,
                "languageId": "qme",
                "version": 1,
                "text": bad_src
            }
        }
    }));
    assert_eq!(open_bad.len(), 1);
    assert_eq!(open_bad[0]["method"], "textDocument/publishDiagnostics");
    let bad_diags = open_bad[0]["params"]["diagnostics"]
        .as_array()
        .expect("diagnostics array");
    assert!(
        !bad_diags.is_empty(),
        "expected constant-time secret branch diagnostic"
    );
    let first_diag = &bad_diags[0];
    assert_eq!(first_diag["severity"], 1);
    assert_eq!(first_diag["source"], "qme");
    let code = first_diag["code"].as_str().expect("diagnostic code");
    assert!(
        code.starts_with("E-CT-"),
        "expected E-CT-* error code, got `{code}`"
    );
    // 1-based line 2 (`if s == 0`) -> 0-based LSP line 1
    assert_eq!(first_diag["range"]["start"]["line"], 1);

    // 4. didChange fixing the error -> empty diagnostics!
    let fixed_src = r#"fn leak_secret(s: secret Int) -> secret Int {
  return s ^ 1;
}
"#;
    let change_fix = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": bad_uri, "version": 2 },
            "contentChanges": [{ "text": fixed_src }]
        }
    }));
    assert_eq!(change_fix.len(), 1);
    assert_eq!(change_fix[0]["method"], "textDocument/publishDiagnostics");
    assert!(
        change_fix[0]["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array")
            .is_empty(),
        "expected empty diagnostics after fix, got: {:?}",
        change_fix[0]["params"]["diagnostics"]
    );

    // 5. semanticTokens/full -> non-empty valid 5-tuple delta array
    let sem_resp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "textDocument/semanticTokens/full",
        "params": {
            "textDocument": { "uri": rich_uri }
        }
    }));
    assert_eq!(sem_resp.len(), 1);
    let data = sem_resp[0]["result"]["data"]
        .as_array()
        .expect("semantic token data");
    assert!(!data.is_empty(), "semantic tokens must be non-empty");
    assert_eq!(data.len() % 5, 0, "semantic tokens must be 5-tuples");

    let mut saw_keyword = false;
    let mut saw_modifier = false;
    let mut saw_comment = false;
    let mut saw_macro = false;
    let mut saw_type = false;
    let mut saw_function = false;
    for chunk in data.as_chunks::<5>().0 {
        let len = chunk[2].as_u64().expect("length");
        let tok_type = chunk[3].as_u64().expect("tokenType");
        assert!(len > 0, "every semantic token must have positive length");
        assert!(
            (tok_type as usize) < SEMANTIC_TOKEN_TYPES.len(),
            "tokenType out of legend bounds"
        );
        match SEMANTIC_TOKEN_TYPES[tok_type as usize] {
            "keyword" => saw_keyword = true,
            "modifier" => saw_modifier = true,
            "comment" => saw_comment = true,
            "macro" => saw_macro = true,
            "type" => saw_type = true,
            "function" => saw_function = true,
            _ => {}
        }
    }
    assert!(saw_keyword, "expected keyword semantic token");
    assert!(saw_modifier, "expected modifier semantic token (unique/secret/comptime)");
    assert!(saw_comment, "expected comment semantic token");
    assert!(saw_macro, "expected macro semantic token (#probe)");
    assert!(saw_type, "expected type semantic token");
    assert!(saw_function, "expected function semantic token");

    // 6. hover -> returns Markdown signature, QTT grades, OxCaml modes, SMT count, Salsa hash
    let push_slot_line = sample_rich_qme()
        .lines()
        .position(|l| l.starts_with("fn push_slot("))
        .expect("push_slot line");
    let hover_resp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": rich_uri },
            "position": { "line": push_slot_line, "character": 5 }
        }
    }));
    assert_eq!(hover_resp.len(), 1);
    let hover_md = hover_resp[0]["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown");
    assert!(hover_md.contains("fn push_slot"), "hover: {hover_md}");
    assert!(hover_md.contains("unique"), "hover missing mode: {hover_md}");
    assert!(hover_md.contains("secret"), "hover missing secret: {hover_md}");
    assert!(
        hover_md.contains("SMT Obligations Discharged"),
        "hover missing SMT count: {hover_md}"
    );
    assert!(
        hover_md.contains("Salsa Content Hash"),
        "hover missing Salsa content hash: {hover_md}"
    );

    // Hover on `zoom` declaration `E01` returns verified badge
    let zoom_line = sample_rich_qme()
        .lines()
        .position(|l| l.starts_with("zoom E01"))
        .expect("zoom line");
    let zoom_hover = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "textDocument/hover",
        "params": {
            "textDocument": { "uri": rich_uri },
            "position": { "line": zoom_line, "character": 6 }
        }
    }));
    let zoom_md = zoom_hover[0]["result"]["contents"]["value"]
        .as_str()
        .expect("zoom hover markdown");
    assert!(zoom_md.contains("zoom E01"), "zoom hover: {zoom_md}");
    assert!(zoom_md.contains("TS"), "zoom hover missing badge: {zoom_md}");

    // 7. documentSymbol -> lists all top-level declarations with valid ranges
    let sym_resp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "textDocument/documentSymbol",
        "params": {
            "textDocument": { "uri": rich_uri }
        }
    }));
    let symbols = sym_resp[0]["result"]
        .as_array()
        .expect("documentSymbol array");
    let sym_names: Vec<&str> = symbols
        .iter()
        .map(|s| s["name"].as_str().expect("symbol name"))
        .collect();
    for expected in [
        "Yield",
        "ChannelSpec",
        "RingBuf",
        "Status",
        "host_tick",
        "default_cap",
        "push_slot",
        "run_demo",
        "E01",
        "FullChannel",
    ] {
        assert!(
            sym_names.contains(&expected),
            "missing documentSymbol `{expected}` in {sym_names:?}"
        );
    }
    for sym in symbols {
        let r_start = sym["range"]["start"]["line"].as_u64().unwrap();
        let r_end = sym["range"]["end"]["line"].as_u64().unwrap();
        let s_start = sym["selectionRange"]["start"]["line"].as_u64().unwrap();
        let s_end = sym["selectionRange"]["end"]["line"].as_u64().unwrap();
        assert!(r_start <= s_start && s_end <= r_end);
    }

    // 8. definition -> jumping from `default_cap()` call inside `run_demo` lands on `comptime fn default_cap`
    let call_line = sample_rich_qme()
        .lines()
        .position(|l| l.contains("let base: Int = default_cap();"))
        .expect("call line");
    let call_col = sample_rich_qme()
        .lines()
        .nth(call_line)
        .unwrap()
        .find("default_cap")
        .unwrap();
    let expected_def_line = sample_rich_qme()
        .lines()
        .position(|l| l.starts_with("comptime fn default_cap()"))
        .expect("def line");
    let def_resp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 6,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": rich_uri },
            "position": { "line": call_line, "character": call_col + 2 }
        }
    }));
    assert_eq!(def_resp[0]["result"]["uri"], rich_uri);
    assert_eq!(
        def_resp[0]["result"]["range"]["start"]["line"],
        expected_def_line
    );

    // 9. completion -> returns keywords, modes, builtins, and in-document symbols
    let comp_resp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 7,
        "method": "textDocument/completion",
        "params": {
            "textDocument": { "uri": rich_uri },
            "position": { "line": 0, "character": 0 }
        }
    }));
    let comp_items = comp_resp[0]["result"]
        .as_array()
        .expect("completion array");
    let labels: Vec<&str> = comp_items
        .iter()
        .map(|c| c["label"].as_str().expect("label"))
        .collect();
    for expected in [
        "push_slot",
        "RingBuf",
        "Yield",
        "unique",
        "once",
        "secret",
        "provide",
        "defer",
        "declassify_ct",
        "#probe",
    ] {
        assert!(
            labels.contains(&expected),
            "missing completion `{expected}`"
        );
    }

    // 10. didClose -> clears diagnostics
    let close_notifs = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didClose",
        "params": { "textDocument": { "uri": bad_uri } }
    }));
    assert_eq!(close_notifs.len(), 1);
    assert!(
        close_notifs[0]["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );

    // 11. shutdown & exit
    let shut_resp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 99,
        "method": "shutdown",
        "params": null
    }));
    assert_eq!(shut_resp.len(), 1);
    assert!(shut_resp[0]["result"].is_null());
    assert!(server.is_shutdown());

    assert!(
        server
            .handle_message(&json!({
                "jsonrpc": "2.0",
                "method": "exit"
            }))
            .is_empty()
    );
    assert!(server.should_exit());
}

#[test]
fn lsp_cross_module_salsa_incremental_diagnostics_and_early_cutoff() {
    let mut server = LspServer::new();
    server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": "file:///ws" }
    }));

    let lib_uri = "file:///ws/math_lib.qme";
    let app_uri = "file:///ws/app.qme";

    let lib_v1 = r#"effect Net : LinearOneShot { op ping() -> Int }
fn helper(x: Int) -> Int {
  return x + 1;
}
"#;
    let app_src = r#"// use math_lib
fn main_fn(a: Int) -> Int {
  return helper(a);
}
"#;

    let _ = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": lib_uri, "version": 1, "text": lib_v1 } }
    }));
    let app_open = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": app_uri, "version": 1, "text": app_src } }
    }));
    assert!(
        app_open[0]["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty(),
        "initial cross-module call should typecheck cleanly"
    );

    let checks_before_body_edit = server.salsa_db().check_recompute_count("app.qme", "main_fn");
    // Body-only edit in math_lib.qme -> Salsa 2-tier signature early cutoff keeps app.qme cached!
    let lib_v2_body_only = r#"effect Net : LinearOneShot { op ping() -> Int }
fn helper(x: Int) -> Int {
  return x + 42;
}
"#;
    let _ = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": lib_uri, "version": 2 },
            "contentChanges": [{ "text": lib_v2_body_only }]
        }
    }));
    assert_eq!(
        server.salsa_db().check_recompute_count("app.qme", "main_fn"),
        checks_before_body_edit,
        "body-only edit in math_lib must cause 0 recomputations in app.qme"
    );

    // Signature edit adding `! Net` to `helper` -> immediately pushes `E-CrossMod-SignatureMismatch` to `app.qme`!
    let lib_v3_sig_change = r#"effect Net : LinearOneShot { op ping() -> Int }
fn helper(x: Int) -> Int ! Net {
  return x + 42;
}
"#;
    let sig_notifs = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": lib_uri, "version": 3 },
            "contentChanges": [{ "text": lib_v3_sig_change }]
        }
    }));
    let app_notif = sig_notifs
        .iter()
        .find(|n| n["params"]["uri"] == app_uri)
        .expect("downstream app.qme diagnostics notification");
    let app_diags = app_notif["params"]["diagnostics"].as_array().unwrap();
    assert!(
        app_diags
            .iter()
            .any(|d| d["code"] == "E-CrossMod-SignatureMismatch"),
        "expected cross-module signature mismatch diagnostic, got: {app_diags:?}"
    );
}

#[test]
fn lsp_framed_io_stream_and_real_qme_lsp_stdio_process() {
    // 1. In-memory Content-Length framed stream via `run_lsp_over_io`
    let mut input_bytes = Vec::new();
    let messages = vec![
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "rootUri": "file:///stream" }
        }),
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": "file:///stream/ok.qme",
                    "version": 1,
                    "text": "fn add(a: Int, b: Int) -> Int { return a + b; }\n"
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/semanticTokens/full",
            "params": { "textDocument": { "uri": "file:///stream/ok.qme" } }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "shutdown",
            "params": null
        }),
        json!({
            "jsonrpc": "2.0",
            "method": "exit"
        }),
    ];
    for m in &messages {
        write_lsp_message(&mut input_bytes, m).expect("frame request");
    }

    let mut out_bytes = Vec::new();
    run_lsp_over_io(Cursor::new(&input_bytes), &mut out_bytes).expect("run_lsp_over_io");

    let mut reader = Cursor::new(out_bytes);
    let mut responses = Vec::new();
    while let Some(msg) = read_lsp_message(&mut reader).expect("read framed response") {
        responses.push(msg);
    }
    assert_eq!(responses.len(), 4, "init + publishDiagnostics + semanticTokens + shutdown");
    assert_eq!(responses[0]["id"], 1);
    assert_eq!(responses[1]["method"], "textDocument/publishDiagnostics");
    assert_eq!(responses[2]["id"], 2);
    assert!(!responses[2]["result"]["data"].as_array().unwrap().is_empty());
    assert_eq!(responses[3]["id"], 3);
    assert!(responses[3]["result"].is_null());

    // 2. Real child-process stdio smoke test of `qme lsp`
    let qme_bin = env!("CARGO_BIN_EXE_qme");
    let mut child = Command::new(qme_bin)
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn `qme lsp`");

    {
        let mut stdin = child.stdin.take().expect("child stdin");
        for m in &messages {
            write_lsp_message(&mut stdin, m).expect("write to child stdin");
        }
    }

    let mut stdout_reader = BufReader::new(child.stdout.take().expect("child stdout"));
    let mut child_msgs = Vec::new();
    while let Some(msg) = read_lsp_message(&mut stdout_reader).expect("read child stdout") {
        child_msgs.push(msg);
    }
    let status = child.wait().expect("wait on `qme lsp`");
    assert!(status.success(), "`qme lsp` exited with {status}");
    assert_eq!(child_msgs.len(), 4);
    assert_eq!(child_msgs[0]["result"]["serverInfo"]["name"], "qme-lsp");
}

#[test]
fn editor_syntax_grammars_and_configs_are_valid_and_pure_rust_compliant() {
    let root = workspace_root();
    let editors_dir = root.join("editors");

    // 1. TextMate grammar must parse as valid JSON with `scopeName == "source.qme"`
    let tm_path = editors_dir.join("textmate/qme.tmLanguage.json");
    let tm_raw = std::fs::read_to_string(&tm_path).expect("read qme.tmLanguage.json");
    let tm_json: Value = serde_json::from_str(&tm_raw).expect("valid JSON TextMate grammar");
    assert_eq!(tm_json["scopeName"], "source.qme");
    assert_eq!(tm_json["name"], "Core-QME");
    let repo = tm_json["repository"].as_object().expect("repository map");
    for key in [
        "comments",
        "strings",
        "numbers",
        "qtt_grades",
        "oxcaml_modes",
        "secret_modifier",
        "effects_keywords",
        "lazy_keywords",
        "verification_keywords",
        "declarations_and_control",
        "types",
    ] {
        assert!(repo.contains_key(key), "missing TextMate repository `{key}`");
    }

    // 2. Helix TOML must parse cleanly and point to `qme lsp`
    let helix_path = editors_dir.join("helix/languages.toml");
    let helix_raw = std::fs::read_to_string(&helix_path).expect("read helix/languages.toml");
    let helix_toml: toml::Value = toml::from_str(&helix_raw).expect("valid TOML");
    assert_eq!(
        helix_toml["language-server"]["qme-lsp"]["command"].as_str(),
        Some("qme")
    );

    // 3. Neovim files and README exist and are non-empty
    for rel in [
        "neovim/ftdetect/qme.vim",
        "neovim/syntax/qme.vim",
        "neovim/qme_lsp.lua",
        "README.md",
    ] {
        let content = std::fs::read_to_string(editors_dir.join(rel))
            .unwrap_or_else(|e| panic!("missing editors/{rel}: {e}"));
        assert!(!content.trim().is_empty(), "editors/{rel} must not be empty");
    }

    // 4. Pure-Rust workspace invariant: strictly NO package.json, .js, .ts, or .py under editors/
    fn assert_no_forbidden_files(dir: &std::path::Path) {
        for entry in std::fs::read_dir(dir).expect("read_dir") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                assert_no_forbidden_files(&path);
            } else {
                let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                assert_ne!(name, "package.json", "forbidden package.json in editors/");
                let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
                assert!(
                    !matches!(ext, "js" | "ts" | "mjs" | "cjs" | "py"),
                    "forbidden script file in editors/: {}",
                    path.display()
                );
            }
        }
    }
    assert_no_forbidden_files(&editors_dir);
}

#[test]
fn lsp_handles_real_repo_functional_lazy_and_bounded_channel_examples() {
    let root = workspace_root();
    let mut server = LspServer::new();
    server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": format!("file://{}", root.display()) }
    }));

    for rel in [
        "examples/functional_lazy_demo.qme",
        "examples/bounded_channel_zoom.qme",
    ] {
        let path = root.join(rel);
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed reading {rel}: {e}"));
        let uri = format!("file://{}", path.display());

        let open_notifs = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "qme",
                    "version": 1,
                    "text": text
                }
            }
        }));
        assert_eq!(open_notifs.len(), 1);
        let diags = open_notifs[0]["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics array");
        assert!(
            diags.is_empty(),
            "expected 0 diagnostics for {rel}, got: {diags:?}"
        );

        let tokens_resp = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/semanticTokens/full",
            "params": { "textDocument": { "uri": uri } }
        }));
        let data = tokens_resp[0]["result"]["data"].as_array().unwrap();
        assert!(!data.is_empty(), "expected semantic tokens for {rel}");
        assert_eq!(data.len() % 5, 0);

        let syms_resp = server.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/documentSymbol",
            "params": { "textDocument": { "uri": uri } }
        }));
        assert!(
            !syms_resp[0]["result"].as_array().unwrap().is_empty(),
            "expected documentSymbols for {rel}"
        );
    }
}

#[test]
fn lsp_survives_malformed_json_with_parse_error_32700_and_serves_initialize() {
    let mut input_bytes = Vec::new();
    // 1. Malformed JSON-RPC payload (`{bad}`) with exact Content-Length: 5
    input_bytes.extend_from_slice(b"Content-Length: 5\r\n\r\n{bad}");
    // 2. Followed immediately by valid `initialize` -> `shutdown` -> `exit`
    write_lsp_message(
        &mut input_bytes,
        &json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "rootUri": "file:///recover" }
        }),
    )
    .expect("frame initialize");
    write_lsp_message(
        &mut input_bytes,
        &json!({ "jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": null }),
    )
    .expect("frame shutdown");
    write_lsp_message(&mut input_bytes, &json!({ "jsonrpc": "2.0", "method": "exit" }))
        .expect("frame exit");

    // In-memory stream verification
    let mut out_bytes = Vec::new();
    run_lsp_over_io(Cursor::new(&input_bytes), &mut out_bytes)
        .expect("server must survive malformed JSON payload");
    let mut reader = Cursor::new(out_bytes);
    let mut responses = Vec::new();
    while let Some(msg) = read_lsp_message(&mut reader).expect("read response") {
        responses.push(msg);
    }
    assert_eq!(responses.len(), 3, "parse error + initialize + shutdown");
    assert_eq!(responses[0]["jsonrpc"], "2.0");
    assert!(responses[0]["id"].is_null());
    assert_eq!(responses[0]["error"]["code"], -32700);
    assert!(
        responses[0]["error"]["message"]
            .as_str()
            .unwrap()
            .starts_with("Parse error:")
    );
    assert_eq!(responses[1]["id"], 1);
    assert_eq!(responses[1]["result"]["serverInfo"]["name"], "qme-lsp");
    assert_eq!(responses[2]["id"], 2);
    assert!(responses[2]["result"].is_null());

    // Live child-process `qme lsp` verification (must exit 0, NOT crash with exit 1!)
    let qme_bin = env!("CARGO_BIN_EXE_qme");
    let mut child = Command::new(qme_bin)
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn `qme lsp`");
    {
        use std::io::Write as _;
        let mut stdin = child.stdin.take().expect("child stdin");
        stdin.write_all(&input_bytes).expect("write malformed + valid frames");
    }
    let mut stdout_reader = BufReader::new(child.stdout.take().expect("child stdout"));
    let mut child_resps = Vec::new();
    while let Some(msg) = read_lsp_message(&mut stdout_reader).expect("read child response") {
        child_resps.push(msg);
    }
    let status = child.wait().expect("wait child");
    assert!(status.success(), "`qme lsp` must recover and exit 0, got {status}");
    assert_eq!(child_resps.len(), 3);
    assert_eq!(child_resps[0]["error"]["code"], -32700);
    assert_eq!(child_resps[1]["result"]["serverInfo"]["name"], "qme-lsp");
}

#[test]
fn lsp_rejects_oversized_content_length_without_oom() {
    let huge = MAX_LSP_CONTENT_LENGTH + 1;
    let payload = format!("Content-Length: {huge}\r\n\r\n");

    // Direct `read_lsp_message` returns clean error without allocating `huge` bytes.
    let err = read_lsp_message(&mut Cursor::new(payload.as_bytes()))
        .expect_err("oversized Content-Length must be rejected");
    assert!(err.contains("exceeds maximum"), "unexpected error: {err}");

    // `run_lsp_over_io` writes standard JSON-RPC `-32600` Invalid Request and stops cleanly.
    let mut out = Vec::new();
    run_lsp_over_io(Cursor::new(payload.as_bytes()), &mut out)
        .expect("oversized Content-Length handled cleanly");
    let mut reader = Cursor::new(out);
    let resp = read_lsp_message(&mut reader)
        .expect("read error response")
        .expect("expected -32600 JSON-RPC error");
    assert_eq!(resp["error"]["code"], -32600);
    assert!(
        resp["error"]["message"]
            .as_str()
            .unwrap()
            .contains("exceeds maximum")
    );
}

#[test]
fn wave5_builtins_and_textmate_qtt_grade_precedence() {
    let root = workspace_root();

    // 1. TextMate grammar: `#qtt_grades` MUST appear BEFORE `#numbers`
    let tm_raw =
        std::fs::read_to_string(root.join("editors/textmate/qme.tmLanguage.json")).unwrap();
    let tm_json: Value = serde_json::from_str(&tm_raw).expect("valid TextMate JSON");
    let includes: Vec<&str> = tm_json["patterns"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|p| p["include"].as_str())
        .collect();
    let grade_idx = includes
        .iter()
        .position(|&s| s == "#qtt_grades")
        .expect("#qtt_grades in patterns");
    let num_idx = includes
        .iter()
        .position(|&s| s == "#numbers")
        .expect("#numbers in patterns");
    assert!(
        grade_idx < num_idx,
        "#qtt_grades ({grade_idx}) must precede #numbers ({num_idx}) so 0/1 grade rules are reachable"
    );

    let types_match = tm_json["repository"]["types"]["patterns"][0]["match"]
        .as_str()
        .unwrap();
    assert!(types_match.contains("Stream"), "TextMate types missing Stream");
    assert!(types_match.contains("Lazy"), "TextMate types missing Lazy");

    let builtins_match = tm_json["repository"]["builtins"]["patterns"][0]["match"]
        .as_str()
        .unwrap();
    for b in ["range", "filter", "map", "take", "fold", "sum"] {
        assert!(
            builtins_match.contains(b),
            "TextMate builtins missing `{b}`"
        );
    }

    // 2. Neovim syntax file includes Wave 5 Stream + lazy stream builtins
    let vim_raw = std::fs::read_to_string(root.join("editors/neovim/syntax/qme.vim")).unwrap();
    for kw in ["Stream", "range", "filter", "map", "take", "fold", "sum", "lazy", "force", "|>"] {
        assert!(vim_raw.contains(kw), "qme.vim missing `{kw}`");
    }

    // 3. LSP completions + hover cover Wave 5 Stream/lazy builtins
    let mut server = LspServer::new();
    let uri = "file:///ws/stream_test.qme";
    let src = "fn demo(n: Int) -> Int = range(0, n) |> filter(|x| x > 0) |> map(|x| x * 2) |> take(5) |> sum;\n";
    let _ = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "rootUri": "file:///ws" }
    }));
    let _ = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    }));
    let _ = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": { "textDocument": { "uri": uri, "version": 1, "text": src } }
    }));
    let comp = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/completion",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 0, "character": 0 } }
    }));
    let labels: Vec<&str> = comp[0]["result"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["label"].as_str().unwrap())
        .collect();
    for expected in ["Stream", "range", "filter", "map", "take", "fold", "sum", "lazy", "force"] {
        assert!(labels.contains(&expected), "LSP completion missing `{expected}`");
    }

    let range_col = src.find("range").unwrap();
    let hover = server.handle_message(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/hover",
        "params": { "textDocument": { "uri": uri }, "position": { "line": 0, "character": range_col + 1 } }
    }));
    let hover_val = hover[0]["result"]["contents"]["value"].as_str().unwrap();
    assert!(hover_val.contains("Stream<Int>"), "unexpected hover: {hover_val}");
}

#[test]
fn lsp_utf8_emoji_comment_semantic_tokens_column_alignment() {
    // Line 0: `fn f() -> Int {`
    // Line 1: `  /* 🔥🚀✨ */ let x: Int = 1;`
    // UTF-16 offset before `let`:
    //   "  /* " (5) + "🔥" (2) + "🚀" (2) + "✨" (1) + " */ " (4) = 14
    let src = "fn f() -> Int {\n  /* 🔥🚀✨ */ let x: Int = 1;\n  return x;\n}\n";
    let encoded = compute_semantic_tokens(src);
    assert_eq!(encoded.len() % 5, 0);

    let mut cur_line = 0u32;
    let mut cur_col = 0u32;
    let mut line1_tokens = Vec::new();
    for chunk in encoded.as_chunks::<5>().0 {
        let dl = chunk[0];
        let ds = chunk[1];
        let len = chunk[2];
        let ty = SEMANTIC_TOKEN_TYPES[chunk[3] as usize];
        cur_line += dl;
        if dl == 0 {
            cur_col += ds;
        } else {
            cur_col = ds;
        }
        if cur_line == 1 {
            line1_tokens.push((cur_col, len, ty));
        }
    }
    // Comment `/* 🔥🚀✨ */` starts at UTF-16 col 2, length = 2 + 1 + 2 + 2 + 1 + 1 + 2 = 11
    assert!(
        line1_tokens.contains(&(2, 11, "comment")),
        "expected exact UTF-16 comment token (2, 11, comment), got: {line1_tokens:?}"
    );
    // Keyword `let` starts at UTF-16 col 14, length 3
    assert!(
        line1_tokens.contains(&(14, 3, "keyword")),
        "expected exact UTF-16 keyword `let` at col 14 (requires char-based lexer col), got: {line1_tokens:?}"
    );
}

/// Sends one request (with `id`) or, when `id` is `None`, one notification.
fn send(server: &mut LspServer, id: Option<u64>, method: &str) -> Vec<Value> {
    let mut msg = json!({
        "jsonrpc": "2.0",
        "method": method,
        "params": { "textDocument": { "uri": "file:///ws/life.qme", "version": 1, "text": "" } }
    });
    if let Some(id) = id {
        msg["id"] = json!(id);
    }
    server.handle_message(&msg)
}

#[test]
fn lsp_request_before_initialize_is_server_not_initialized() {
    let mut server = LspServer::new();
    for method in ["textDocument/hover", "shutdown", "no/such/method"] {
        let resp = send(&mut server, Some(1), method);
        assert_eq!(resp.len(), 1, "{method}");
        assert_eq!(resp[0]["id"], 1);
        assert_eq!(resp[0]["error"]["code"], -32002, "{method}");
    }
    // Notifications are dropped, including `initialize`/`shutdown` sent without an id.
    for method in ["textDocument/didOpen", "initialized", "initialize", "shutdown"] {
        assert!(send(&mut server, None, method).is_empty(), "{method}");
    }
    assert!(!server.is_shutdown());
    assert!(!server.should_exit());

    // The server still initializes and serves normally afterwards.
    let init = send(&mut server, Some(2), "initialize");
    assert_eq!(init[0]["result"]["serverInfo"]["name"], "qme-lsp");
    let open = send(&mut server, None, "textDocument/didOpen");
    assert_eq!(open[0]["method"], "textDocument/publishDiagnostics");
}

#[test]
fn lsp_request_after_shutdown_is_invalid_and_exit_is_honoured() {
    let mut server = LspServer::new();
    send(&mut server, Some(1), "initialize");
    assert!(send(&mut server, Some(2), "shutdown")[0]["result"].is_null());

    for method in ["textDocument/hover", "initialize", "shutdown"] {
        let resp = send(&mut server, Some(3), method);
        assert_eq!(resp.len(), 1, "{method}");
        assert_eq!(resp[0]["error"]["code"], -32600, "{method}");
    }
    assert!(send(&mut server, None, "textDocument/didOpen").is_empty());
    assert!(server.is_shutdown());
    assert!(!server.should_exit());

    assert!(send(&mut server, None, "exit").is_empty());
    assert!(server.should_exit());
    assert!(server.is_shutdown());
}

#[test]
fn lsp_exit_without_shutdown_is_honoured_in_every_state() {
    let mut server = LspServer::new();
    assert!(send(&mut server, None, "exit").is_empty());
    assert!(server.should_exit());
    assert!(!server.is_shutdown());

    let mut server = LspServer::new();
    send(&mut server, Some(1), "initialize");
    assert!(send(&mut server, None, "exit").is_empty());
    assert!(server.should_exit());
    assert!(!server.is_shutdown());
}

/// LSP 3.17: the server exits with code 0 only if `shutdown` preceded `exit`, else with code 1.
#[test]
fn lsp_exit_status_reflects_whether_shutdown_preceded_exit() {
    let session = |with_shutdown: bool| {
        let mut input = Vec::new();
        let mut frame = |msg: Value| write_lsp_message(&mut input, &msg).expect("frame");
        frame(json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} }));
        if with_shutdown {
            frame(json!({ "jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": null }));
        }
        frame(json!({ "jsonrpc": "2.0", "method": "exit" }));
        run_lsp_over_io(Cursor::new(&input), &mut Vec::new())
    };
    assert_eq!(session(true), Ok(()));
    let err = session(false).expect_err("abrupt exit must be reported");
    assert!(err.contains("without a prior `shutdown`"), "{err}");

    // End of input without `exit` (client closed the pipe) is not that error.
    assert_eq!(run_lsp_over_io(Cursor::new(&[] as &[u8]), &mut Vec::new()), Ok(()));
}
