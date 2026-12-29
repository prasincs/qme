//! `qme-hooks` CLI binary invoked by `.agents/hooks.json`.
//!
//! Traps all panics and IO/parse errors via `std::panic::catch_unwind`, ALWAYS exits `0`,
//! and emits strictly valid camelCase JSON on stdout (zero unknown keys).

#![forbid(unsafe_code)]

use qme_hooks::{
    PostToolUseOutput, PreToolUseOutput, StopOutput, handle_post_tool_use, handle_pre_tool_use,
    handle_stop,
};
use std::env;
use std::io::{self, Read};
use std::panic;
use std::process::ExitCode;

fn main() -> ExitCode {
    let subcommand = env::args().nth(1).unwrap_or_default();

    let result = panic::catch_unwind(|| {
        let mut stdin_buf = String::new();
        let read_res = io::stdin().read_to_string(&mut stdin_buf);

        match subcommand.as_str() {
            "pre-tool-use" => {
                let out = match read_res {
                    Ok(_) => handle_pre_tool_use(&stdin_buf),
                    Err(err) => PreToolUseOutput::deny(format!(
                        "fail-closed: stdin read error in qme-hooks pre-tool-use: {err}"
                    )),
                };
                serde_json::to_string(&out).unwrap_or_else(|_| {
                    r#"{"decision":"deny","reason":"fail-closed: JSON serialization error"}"#
                        .to_string()
                })
            }
            "post-tool-use" => {
                let out = match read_res {
                    Ok(_) => handle_post_tool_use(&stdin_buf),
                    Err(_) => PostToolUseOutput::ok(),
                };
                serde_json::to_string(&out).unwrap_or_else(|_| "{}".to_string())
            }
            "stop" => {
                let out = match read_res {
                    Ok(_) => handle_stop(&stdin_buf),
                    Err(_) => StopOutput::allow_stop(),
                };
                serde_json::to_string(&out).unwrap_or_else(|_| "{}".to_string())
            }
            _ => {
                let out = PreToolUseOutput::deny(format!(
                    "fail-closed: unknown qme-hooks subcommand `{subcommand}` (expected pre-tool-use | post-tool-use | stop)"
                ));
                serde_json::to_string(&out).unwrap_or_else(|_| {
                    r#"{"decision":"deny","reason":"fail-closed: unknown subcommand"}"#.to_string()
                })
            }
        }
    });

    match result {
        Ok(json_line) => println!("{json_line}"),
        Err(_) => {
            if subcommand == "pre-tool-use" || subcommand.is_empty() {
                println!(
                    r#"{{"decision":"deny","reason":"fail-closed: qme-hooks trapped unexpected panic"}}"#
                );
            } else {
                println!("{{}}");
            }
        }
    }

    // Antigravity workspace hooks MUST exit 0 so structured JSON decision is honored.
    ExitCode::SUCCESS
}
