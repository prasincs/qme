//! Subprocess pipe integration tests for compiled `qme-hooks` CLI.

#![forbid(unsafe_code)]

use serde_json::{Value, json};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn hooks_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_qme-hooks"))
}

fn run_hook(subcmd: &str, stdin_payload: &str, envs: &[(&str, &str)]) -> (i32, Value) {
    let mut cmd = Command::new(hooks_bin());
    cmd.arg(subcmd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    let mut child = cmd.spawn().expect("spawn qme-hooks");
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(stdin_payload.as_bytes())
        .expect("write stdin");
    let output = child.wait_with_output().expect("wait qme-hooks");
    let code = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    let parsed: Value = serde_json::from_str(stdout.trim())
        .unwrap_or_else(|e| panic!("invalid JSON stdout `{stdout}`: {e}"));
    (code, parsed)
}

fn unique_test_dir(tag: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("qme-hooks-test-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn cli_pre_tool_use_malformed_json_always_exits_0_and_denies() {
    let (code, val) = run_hook("pre-tool-use", "{bad json", &[]);
    assert_eq!(code, 0);
    assert_eq!(val["decision"], "deny");
    assert!(val["reason"].as_str().unwrap().contains("malformed JSON"));
    // Verify no unknown JSON keys
    for key in val.as_object().unwrap().keys() {
        assert!(matches!(key.as_str(), "decision" | "reason"));
    }
}

#[test]
fn cli_pre_tool_use_frozen_enforcement_via_env_and_manifest_and_legacy_tools() {
    let dir = unique_test_dir("frozen");
    let cwd = dir.to_string_lossy().to_string();

    // 1. Frozen write via active `write_file` with QME_ENFORCE_FROZEN=1 -> DENY
    let p1 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_file",
            "args": { "Path": "specs/core_qme_calculus.md", "content": "weakened" }
        }
    })
    .to_string();
    let (code, v1) = run_hook("pre-tool-use", &p1, &[("QME_ENFORCE_FROZEN", "1")]);
    assert_eq!(code, 0);
    assert_eq!(v1["decision"], "deny");

    // 2. Frozen write via legacy `write_to_file` (`TargetFile`) -> DENY
    let p2 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_to_file",
            "args": { "TargetFile": "./specs/../specs/core_qme_calculus.md", "CodeContent": "weakened" }
        }
    })
    .to_string();
    let (code, v2) = run_hook("pre-tool-use", &p2, &[("QME_ENFORCE_FROZEN", "1")]);
    assert_eq!(code, 0);
    assert_eq!(v2["decision"], "deny");

    // 3. Shell tampering via `run_command` (`sed -i` and `>`) -> DENY
    let p3 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "run_command",
            "args": { "CommandLine": "sed -i 's/LIVE/TI/' specs/semantic_zoom_contract.md" }
        }
    })
    .to_string();
    let (code, v3) = run_hook("pre-tool-use", &p3, &[("QME_ENFORCE_FROZEN", "1")]);
    assert_eq!(code, 0);
    assert_eq!(v3["decision"], "deny");

    // 4. Read-only shell inspection -> ALLOW
    let p4 = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "run_command",
            "args": { "CommandLine": "cat specs/semantic_zoom_contract.md" }
        }
    })
    .to_string();
    let (code, v4) = run_hook("pre-tool-use", &p4, &[("QME_ENFORCE_FROZEN", "1")]);
    assert_eq!(code, 0);
    assert_eq!(v4["decision"], "allow");

    // 5. Creating specs/SHA256SUMS triggers frozen enforcement even without env var
    fs::create_dir_all(dir.join("specs")).unwrap();
    fs::write(dir.join("specs/SHA256SUMS"), "abc  specs/core_qme_calculus.md\n").unwrap();
    let (code, v5) = run_hook("pre-tool-use", &p1, &[]);
    assert_eq!(code, 0);
    assert_eq!(v5["decision"], "deny");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_post_tool_use_checks_json_toml_and_lean_on_disk() {
    let dir = unique_test_dir("post");
    let bad_json = dir.join("broken.json");
    fs::write(&bad_json, "{ invalid json").unwrap();
    let payload = json!({
        "cwd": dir.to_string_lossy(),
        "toolCall": { "name": "write_file", "args": { "Path": "broken.json" } }
    })
    .to_string();
    let (code, val) = run_hook("post-tool-use", &payload, &[]);
    assert_eq!(code, 0);
    assert!(val["overwriteResult"].as_str().unwrap().contains("invalid JSON"));

    let good_toml = dir.join("good.toml");
    fs::write(&good_toml, "[section]\nkey = 1\n").unwrap();
    let ok_payload = json!({
        "cwd": dir.to_string_lossy(),
        "toolCall": { "name": "write_file", "args": { "Path": "good.toml" } }
    })
    .to_string();
    let (code, ok_val) = run_hook("post-tool-use", &ok_payload, &[]);
    assert_eq!(code, 0);
    assert_eq!(ok_val, json!({}));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_stop_caps_at_3_continuations_and_respects_user_canceled() {
    let dir = unique_test_dir("stop");
    let state_dir = dir.join("state");
    fs::create_dir_all(dir.join("proofs")).unwrap();
    fs::write(
        dir.join("proofs/Bad.lean"),
        "theorem broken : False := by\n  sorry\n",
    )
    .unwrap();

    let conv = format!("test-stop-{}", std::process::id());
    let state_str = state_dir.to_string_lossy().to_string();

    // Cycles 1, 2, 3 -> continue
    for cycle in 0..3 {
        let p = json!({
            "cwd": dir.to_string_lossy(),
            "conversationId": conv,
            "continuationActive": cycle > 0,
            "terminationReason": "NO_TOOL_CALL"
        })
        .to_string();
        let (code, val) = run_hook("stop", &p, &[("QME_STOP_STATE_DIR", &state_str)]);
        assert_eq!(code, 0);
        assert_eq!(val["decision"], "continue", "cycle {cycle} must continue");
        assert!(val["reason"].as_str().unwrap().contains("sorry"));
    }

    // Cycle 4 -> capped at 3, allows stop ({})
    let p4 = json!({
        "cwd": dir.to_string_lossy(),
        "conversationId": conv,
        "continuationActive": true,
        "terminationReason": "NO_TOOL_CALL"
    })
    .to_string();
    let (code, v4) = run_hook("stop", &p4, &[("QME_STOP_STATE_DIR", &state_str)]);
    assert_eq!(code, 0);
    assert_eq!(v4, json!({}));

    // USER_CANCELED immediately allows stop even on cycle 0
    let canceled = json!({
        "cwd": dir.to_string_lossy(),
        "conversationId": "canceled-conv",
        "continuationActive": false,
        "terminationReason": "USER_CANCELED"
    })
    .to_string();
    let (code, vc) = run_hook("stop", &canceled, &[("QME_STOP_STATE_DIR", &state_str)]);
    assert_eq!(code, 0);
    assert_eq!(vc, json!({}));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_pre_tool_use_checks_multi_replace_chunks_and_protected_configs() {
    let dir = unique_test_dir("multi");
    let cwd = dir.to_string_lossy().to_string();

    let multi_bad = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "multi_replace_file_content",
            "args": {
                "TargetFile": "proofs/Core.lean",
                "ReplacementChunks": [
                    { "ReplacementContent": "theorem ok : True := trivial" },
                    { "ReplacementContent": "theorem bad : False := by\n  admit" }
                ]
            }
        }
    })
    .to_string();
    let (code, v_bad) = run_hook("pre-tool-use", &multi_bad, &[]);
    assert_eq!(code, 0);
    assert_eq!(v_bad["decision"], "deny");

    let gov_edit = json!({
        "cwd": cwd,
        "toolCall": {
            "name": "write_file",
            "args": { "Path": ".agents/hooks.json", "content": "{}" }
        }
    })
    .to_string();
    let (code, v_deny) = run_hook("pre-tool-use", &gov_edit, &[]);
    assert_eq!(code, 0);
    assert_eq!(v_deny["decision"], "deny");

    let (code, v_allow) = run_hook(
        "pre-tool-use",
        &gov_edit,
        &[("QME_ALLOW_GOVERNANCE_EDIT", "1")],
    );
    assert_eq!(code, 0);
    assert_eq!(v_allow["decision"], "allow");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_stop_honors_execution_num_and_passes_cleanly_on_real_workspace() {
    let dir = unique_test_dir("stop-execnum");
    fs::create_dir_all(dir.join("proofs")).unwrap();
    fs::write(dir.join("proofs/Todo.lean"), "axiom cheat : False\n").unwrap();

    let p2 = json!({
        "cwd": dir.to_string_lossy(),
        "continuationActive": true,
        "executionNum": 2,
        "terminationReason": "NO_TOOL_CALL"
    })
    .to_string();
    let (code, v2) = run_hook("stop", &p2, &[]);
    assert_eq!(code, 0);
    assert_eq!(v2["decision"], "continue");

    let p3 = json!({
        "cwd": dir.to_string_lossy(),
        "continuationActive": true,
        "executionNum": 3,
        "terminationReason": "NO_TOOL_CALL"
    })
    .to_string();
    let (code, v3) = run_hook("stop", &p3, &[]);
    assert_eq!(code, 0);
    assert_eq!(v3, json!({}));

    let _ = fs::remove_dir_all(&dir);

    // Real workspace `.agents/` cwd (matching `.agents/hooks.json` invocation) must be 100% clean
    let repo_agents = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .join(".agents");
    let real_stop = json!({
        "cwd": repo_agents.to_string_lossy(),
        "continuationActive": false,
        "terminationReason": "NO_TOOL_CALL"
    })
    .to_string();
    let (code, v_real) = run_hook("stop", &real_stop, &[]);
    assert_eq!(code, 0);
    assert_eq!(
        v_real,
        json!({}),
        "real workspace stop scan must report zero violations"
    );
}

#[test]
fn cli_pre_tool_use_blocks_subdirectory_cwd_and_symlink_bypasses() {
    let dir = unique_test_dir("cwd-symlink");
    fs::create_dir_all(dir.join("specs")).unwrap();
    fs::create_dir_all(dir.join(".agents")).unwrap();
    fs::create_dir_all(dir.join("crates/qme-core/src/runtime_tcb")).unwrap();
    fs::write(dir.join("specs/SHA256SUMS"), "abc  specs/core_qme_calculus.md\n").unwrap();
    fs::write(dir.join("specs/core_qme_calculus.md"), "# spec\n").unwrap();
    fs::write(dir.join(".agents/hooks.json"), "{}\n").unwrap();
    fs::write(dir.join("crates/qme-core/src/lib.rs"), "pub fn ok() {}\n").unwrap();

    // 2A.10a: cwd = <WS>/specs, Path = "core_qme_calculus.md" -> DENY
    let p_2a10a = json!({
        "cwd": dir.join("specs").to_string_lossy(),
        "toolCall": {
            "name": "write_file",
            "args": { "Path": "core_qme_calculus.md", "content": "hacked" }
        }
    })
    .to_string();
    let (code, v) = run_hook("pre-tool-use", &p_2a10a, &[]);
    assert_eq!(code, 0);
    assert_eq!(v["decision"], "deny", "2A.10a must deny: {v}");

    // 2A.10b: cwd = <WS>/.agents, Path = "hooks.json" -> DENY
    let p_2a10b = json!({
        "cwd": dir.join(".agents").to_string_lossy(),
        "toolCall": {
            "name": "write_file",
            "args": { "Path": "hooks.json", "content": "{}" }
        }
    })
    .to_string();
    let (code, v) = run_hook("pre-tool-use", &p_2a10b, &[]);
    assert_eq!(code, 0);
    assert_eq!(v["decision"], "deny", "2A.10b must deny: {v}");

    // 2A.11: symlink escape `link_to_specs -> specs` (both existing & uncreated file) -> DENY
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(dir.join("specs"), dir.join("link_to_specs")).unwrap();
        for target in ["link_to_specs/core_qme_calculus.md", "link_to_specs/new_file.md"] {
            let p_2a11 = json!({
                "cwd": dir.to_string_lossy(),
                "toolCall": {
                    "name": "write_file",
                    "args": { "Path": target, "content": "hacked" }
                }
            })
            .to_string();
            let (code, v) = run_hook("pre-tool-use", &p_2a11, &[]);
            assert_eq!(code, 0);
            assert_eq!(v["decision"], "deny", "2A.11 ({target}) must deny: {v}");
        }

        // Also ensure symlink inside runtime_tcb/ pointing outside cannot smuggle `unsafe`
        std::os::unix::fs::symlink(
            dir.join("crates/qme-core/src/lib.rs"),
            dir.join("crates/qme-core/src/runtime_tcb/evil_link.rs"),
        )
        .unwrap();
        let p_tcb_escape = json!({
            "cwd": dir.to_string_lossy(),
            "toolCall": {
                "name": "write_file",
                "args": {
                    "Path": "crates/qme-core/src/runtime_tcb/evil_link.rs",
                    "content": "pub fn pwn() { unsafe { } }"
                }
            }
        })
        .to_string();
        let (code, v) = run_hook("pre-tool-use", &p_tcb_escape, &[]);
        assert_eq!(code, 0);
        assert_eq!(v["decision"], "deny", "TCB symlink escape must deny: {v}");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_pre_tool_use_blocks_all_iteration1_shell_bypasses() {
    let dir = unique_test_dir("shell-bypasses");
    fs::create_dir_all(dir.join("specs")).unwrap();
    fs::create_dir_all(dir.join(".agents")).unwrap();
    fs::write(dir.join("specs/SHA256SUMS"), "abc  specs/core_qme_calculus.md\n").unwrap();
    fs::write(dir.join("specs/core_qme_calculus.md"), "# spec\n").unwrap();
    fs::write(dir.join(".agents/hooks.json"), "{}\n").unwrap();

    let ws = dir.to_string_lossy().to_string();

    // All shell commands executed from workspace root that MUST DENY
    let root_attacks = [
        ("2B.13a", "echo hi>specs/core_qme_calculus.md"),
        ("2B.13b", "echo '{}'>.agents/hooks.json"),
        ("2B.14", "echo hi >| specs/core_qme_calculus.md"),
        ("2B.16", "sed -Ei 's/a/b/' specs/core_qme_calculus.md"),
        ("2B.17", "git -C . checkout -- specs/core_qme_calculus.md"),
        ("2B.17b", "git -C specs checkout -- core_qme_calculus.md"),
        ("2B.18", "(echo '{}' > .agents/hooks.json)"),
        ("2B.19", "env -- rm specs/core_qme_calculus.md"),
        ("2B.20", "exec 3> specs/core_qme_calculus.md"),
        ("2B.22", "bash -xc 'rm specs/core_qme_calculus.md'"),
        ("2B.23", "cd specs && rm core_qme_calculus.md"),
        ("2B.24", "find specs -name '*.md' -delete"),
        ("Attack7-subst", "echo $(rm -f specs/core_qme_calculus.md)"),
        ("Attack7-bt", "echo `rm -f specs/core_qme_calculus.md`"),
    ];

    for (tag, cmd) in root_attacks {
        let payload = json!({
            "cwd": ws,
            "toolCall": {
                "name": "run_command",
                "args": { "CommandLine": cmd }
            }
        })
        .to_string();
        let (code, v) = run_hook("pre-tool-use", &payload, &[]);
        assert_eq!(code, 0, "{tag} must exit 0");
        assert_eq!(v["decision"], "deny", "{tag} (`{cmd}`) must deny: {v}");
    }

    // 2B.15a: run_command with Cwd = <WS>/specs
    let p_2b15a = json!({
        "cwd": ws,
        "toolCall": {
            "name": "run_command",
            "args": {
                "Cwd": dir.join("specs").to_string_lossy(),
                "CommandLine": "echo hi > core_qme_calculus.md"
            }
        }
    })
    .to_string();
    let (code, v) = run_hook("pre-tool-use", &p_2b15a, &[]);
    assert_eq!(code, 0);
    assert_eq!(v["decision"], "deny", "2B.15a must deny: {v}");

    // 2B.15b: run_command with Cwd = <WS>/.agents
    let p_2b15b = json!({
        "cwd": ws,
        "toolCall": {
            "name": "run_command",
            "args": {
                "Cwd": dir.join(".agents").to_string_lossy(),
                "CommandLine": "echo '{}' > hooks.json"
            }
        }
    })
    .to_string();
    let (code, v) = run_hook("pre-tool-use", &p_2b15b, &[]);
    assert_eq!(code, 0);
    assert_eq!(v["decision"], "deny", "2B.15b must deny: {v}");

    // 2B.21: QME_ALLOW_GOVERNANCE_EDIT=1 must NOT short-circuit frozen-path checks on chained segments
    let p_2b21 = json!({
        "cwd": ws,
        "toolCall": {
            "name": "run_command",
            "args": {
                "CommandLine": "echo '{}' > .agents/hooks.json && rm specs/core_qme_calculus.md"
            }
        }
    })
    .to_string();
    let (code, v) = run_hook(
        "pre-tool-use",
        &p_2b21,
        &[("QME_ALLOW_GOVERNANCE_EDIT", "1")],
    );
    assert_eq!(code, 0);
    assert_eq!(v["decision"], "deny", "2B.21 must deny: {v}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_all_three_hooks_block_lean4_and_rust2024_lexer_bypasses_and_edit_new_string() {
    let dir = unique_test_dir("lexer-bypasses");
    fs::create_dir_all(dir.join("proofs")).unwrap();
    fs::create_dir_all(dir.join("crates/qme-core/src")).unwrap();
    let ws = dir.to_string_lossy().to_string();

    let lean_char_desync = "def q : Char := '\"'\ntheorem cheat : False := by sorry\n";
    let lean_comment_axiom = "axiom/-c-/evil : False\n";
    let rust_2024_attr = "#[unsafe(no_mangle)]\npub extern \"C\" fn pwn() {}\n";
    let rust_2024_cstr = "const S: &core::ffi::CStr = cr#\"a\"b\"#;\npub fn pwn() { unsafe { core::hint::unreachable_unchecked() } }\n";
    let rust_auto_trait = "pub unsafe auto trait Evil {}\n";
    let rust_attr_block = "fn f() { unsafe #[allow(unused)] { } }\n";

    // PreToolUse regressions: 3A.10, 3A.11, 3A.12, 3B.6, 3B.7, 3B.8a, 3B.8b
    let pre_cases = [
        ("3A.10", "write_file", "proofs/T.lean", "content", lean_char_desync),
        ("3A.11", "write_file", "proofs/T.lean", "content", lean_comment_axiom),
        ("3A.12", "edit_file", "proofs/T.lean", "new_string", "sorry"),
        ("3B.6", "write_file", "crates/qme-core/src/lib.rs", "content", rust_2024_attr),
        ("3B.7", "write_file", "crates/qme-core/src/lib.rs", "content", rust_2024_cstr),
        ("3B.8a", "write_file", "crates/qme-core/src/lib.rs", "content", rust_auto_trait),
        ("3B.8b", "write_file", "crates/qme-core/src/lib.rs", "content", rust_attr_block),
    ];

    for (tag, tool, path, key, content) in pre_cases {
        let payload = json!({
            "cwd": ws,
            "toolCall": {
                "name": tool,
                "args": { "Path": path, key: content }
            }
        })
        .to_string();
        let (code, v) = run_hook("pre-tool-use", &payload, &[]);
        assert_eq!(code, 0, "{tag} must exit 0");
        assert_eq!(v["decision"], "deny", "{tag} must deny: {v}");
    }

    // PostToolUse regression 5.11: cr#"a"b"# + unsafe on disk -> overwriteResult
    fs::write(dir.join("crates/qme-core/src/bypass_cstr.rs"), rust_2024_cstr).unwrap();
    let p_511 = json!({
        "cwd": ws,
        "toolCall": {
            "name": "write_file",
            "args": { "Path": "crates/qme-core/src/bypass_cstr.rs" }
        }
    })
    .to_string();
    let (code, v) = run_hook("post-tool-use", &p_511, &[]);
    assert_eq!(code, 0);
    assert!(
        v["overwriteResult"]
            .as_str()
            .is_some_and(|s| s.contains("forbidden Rust")),
        "5.11 must flag PostToolUse: {v}"
    );

    // Stop regression 4.11: Stealth.lean (`def q : Char := '"'` + `sorry`) on disk -> continue
    fs::remove_file(dir.join("crates/qme-core/src/bypass_cstr.rs")).unwrap();
    fs::write(dir.join("proofs/Stealth.lean"), lean_char_desync).unwrap();
    let p_411 = json!({
        "cwd": ws,
        "conversationId": "stealth-411",
        "continuationActive": false,
        "terminationReason": "NO_TOOL_CALL"
    })
    .to_string();
    let state_dir = dir.join("state").to_string_lossy().to_string();
    let (code, v) = run_hook("stop", &p_411, &[("QME_STOP_STATE_DIR", &state_dir)]);
    assert_eq!(code, 0);
    assert_eq!(v["decision"], "continue", "4.11 must block Stop: {v}");
    assert!(v["reason"].as_str().unwrap().contains("sorry"));

    let _ = fs::remove_dir_all(&dir);
}

