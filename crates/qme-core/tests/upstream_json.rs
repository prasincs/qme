#![forbid(unsafe_code)]

//! Runs `examples/blood_json_parser.qme` against JSONTestSuite's `test_parsing/` corpus
//! (vendored in `tests/upstream/json/`, see its README for commit and licence).
//!
//! `y_*` must be accepted, `n_*` must be rejected, `i_*` are only recorded. Every file runs
//! through the parser compiled to native Rust; files small enough for the interpreter also run
//! through `eval.rs`, which must agree.
//!
//! QME strings come from Rust `String`s, so a file that is not valid UTF-8 cannot reach the
//! parser at all. Such files are counted as rejected at that boundary (`Verdict::NotUtf8`).

use proptest::prelude::*;
use proptest::test_runner::TestCaseError;
use qme_core::codegen_rust::{RustCodegenOptions, emit_rust_from_source};
use qme_core::lang::ast::Program;
use qme_core::lang::checker::check_program;
use qme_core::lang::eval::{EvalValue, eval_program_fn_with_hooks};
use qme_core::lang::parser::parse_program;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

/// Larger inputs are left to the compiled parser only, to keep the interpreter pass quick.
const EVAL_MAX_BYTES: usize = 4096;
const Y_FILES: usize = 95;
const N_FILES: usize = 188;
const I_FILES: usize = 35;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Accept,
    Reject,
    NotUtf8,
}

struct Case {
    name: String,
    bytes: Vec<u8>,
    verdict: Verdict,
}

fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn program() -> &'static (String, Program) {
    static PROGRAM: OnceLock<(String, Program)> = OnceLock::new();
    PROGRAM.get_or_init(|| {
        let path = crate_dir().join("../../examples/blood_json_parser.qme");
        let src = fs::read_to_string(path).expect("read blood_json_parser.qme");
        let prog = parse_program(&src).expect("parse blood_json_parser.qme");
        let chk = check_program(&prog);
        assert!(chk.diagnostics.is_empty(), "{:?}", chk.diagnostics);
        (src, prog)
    })
}

/// The interpreter's verdict: the final `Bool` of `parse_json_str`.
fn eval_accepts(text: &str) -> bool {
    let out = eval_program_fn_with_hooks(
        &program().1,
        "parse_json_str",
        vec![EvalValue::Str(text.to_string())],
        BTreeMap::new(),
        false,
    )
    .expect("eval parse_json_str");
    match out.result {
        Ok(EvalValue::Tuple(fields)) => match fields.last() {
            Some(EvalValue::Bool(ok)) => *ok,
            other => panic!("unexpected verdict field: {other:?}"),
        },
        other => panic!("unexpected result: {other:?}"),
    }
}

/// The two deep-nesting files are too large to vendor; these reproduce them byte for byte.
fn generated_files() -> [(&'static str, Vec<u8>); 2] {
    [
        (
            "n_structure_100000_opening_arrays.json",
            "[".repeat(100_000).into_bytes(),
        ),
        (
            "n_structure_open_array_object.json",
            format!("{}\n", "[{\"\":".repeat(50_000)).into_bytes(),
        ),
    ]
}

/// Compiles the parser once and runs every file through it.
fn run_suite() -> Vec<Case> {
    let emitted = emit_rust_from_source(&program().0, &RustCodegenOptions::default())
        .expect("emit blood_json_parser.qme");
    let dir = std::env::temp_dir().join(format!("qme_json_suite_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create work dir");

    let mut inputs: Vec<(String, PathBuf)> =
        fs::read_dir(crate_dir().join("tests/upstream/json/test_parsing"))
            .expect("read vendored suite")
            .map(|entry| {
                let path = entry.expect("dir entry").path();
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                (name, path)
            })
            .collect();
    for (name, bytes) in generated_files() {
        let path = dir.join(name);
        fs::write(&path, bytes).expect("write generated input");
        inputs.push((name.to_string(), path));
    }
    inputs.sort();

    let driver = format!(
        r#"{}
fn main() {{
    for path in std::env::args_os().skip(1) {{
        let bytes = std::fs::read(&path).expect("read input");
        let verdict = match std::str::from_utf8(&bytes) {{
            Ok(text) => if parse_json_str(text).4 {{ "accept" }} else {{ "reject" }},
            Err(_) => "not-utf8",
        }};
        println!("{{verdict}}");
    }}
}}
"#,
        emitted.rust_source
    );
    let source = dir.join("suite.rs");
    let binary = dir.join("suite");
    fs::write(&source, driver).expect("write driver");
    let build = Command::new("rustc")
        .args(["-Copt-level=2", "--edition=2024"])
        .arg(&source)
        .arg("-o")
        .arg(&binary)
        .output()
        .expect("invoke rustc");
    assert!(
        build.status.success(),
        "rustc failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&binary)
        .args(inputs.iter().map(|(_, path)| path))
        .output()
        .expect("run suite binary");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let verdicts: Vec<&str> = stdout.lines().collect();
    assert!(
        run.status.success(),
        "parser crashed on {:?}:\n{}",
        inputs.get(verdicts.len()).map(|(name, _)| name),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(verdicts.len(), inputs.len());

    let cases = inputs
        .into_iter()
        .zip(verdicts)
        .map(|((name, path), verdict)| Case {
            bytes: fs::read(path).expect("read input"),
            verdict: match verdict {
                "accept" => Verdict::Accept,
                "reject" => Verdict::Reject,
                "not-utf8" => Verdict::NotUtf8,
                other => panic!("unexpected driver output {other:?}"),
            },
            name,
        })
        .collect();
    let _ = fs::remove_dir_all(dir);
    cases
}

fn suite() -> &'static [Case] {
    static SUITE: OnceLock<Vec<Case>> = OnceLock::new();
    SUITE.get_or_init(run_suite)
}

fn with_prefix(prefix: &str, expected_count: usize) -> Vec<&'static Case> {
    let cases: Vec<_> = suite()
        .iter()
        .filter(|c| c.name.starts_with(prefix))
        .collect();
    assert_eq!(cases.len(), expected_count, "`{prefix}` file count");
    cases
}

fn assert_no_failures(kind: &str, failures: Vec<String>) {
    assert!(
        failures.is_empty(),
        "{} {kind}:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

// The hand-written Rust baseline used by the `JSON_BENCH` benchmark.
include!("upstream/json/rust_strict_baseline.rs");

/// The benchmark's Rust baseline must be exactly as strict as the QME parser, otherwise the
/// speed ratio compares a validator against a non-validator.
#[test]
fn rust_benchmark_baseline_agrees_with_qme_on_every_file() {
    let mut compared = 0usize;
    let failures: Vec<String> = suite()
        .iter()
        .filter(|c| c.verdict != Verdict::NotUtf8)
        .filter_map(|c| {
            compared += 1;
            let text = std::str::from_utf8(&c.bytes).expect("UTF-8 case");
            let baseline_ok = rust_ref_parse_json(text).4;
            (baseline_ok != (c.verdict == Verdict::Accept))
                .then(|| format!("{}: qme={:?} baseline_ok={baseline_ok}", c.name, c.verdict))
        })
        .collect();
    assert!(compared >= Y_FILES + 150, "compared only {compared} files");
    assert_no_failures("files where the Rust baseline and QME disagree", failures);
}

#[test]
fn every_y_file_is_accepted() {
    let failures = with_prefix("y_", Y_FILES)
        .into_iter()
        .filter(|c| c.verdict != Verdict::Accept)
        .map(|c| format!("{} -> {:?}", c.name, c.verdict))
        .collect();
    assert_no_failures("valid files not accepted", failures);
}

#[test]
fn every_n_file_is_rejected() {
    let cases = with_prefix("n_", N_FILES);
    let not_utf8 = cases
        .iter()
        .filter(|c| c.verdict == Verdict::NotUtf8)
        .count();
    println!("n_: {not_utf8} files rejected at the UTF-8 boundary, before the parser");
    let failures = cases
        .into_iter()
        .filter(|c| c.verdict == Verdict::Accept)
        .map(|c| c.name.clone())
        .collect();
    assert_no_failures("invalid files accepted", failures);
}

#[test]
fn record_i_file_behaviour() {
    let cases = with_prefix("i_", I_FILES);
    let (mut qme, mut serde) = (0, 0);
    for case in &cases {
        let serde_ok = serde_json::from_slice::<serde_json::Value>(&case.bytes).is_ok();
        qme += usize::from(case.verdict == Verdict::Accept);
        serde += usize::from(serde_ok);
        println!(
            "{}: qme={:?} serde_json={}",
            case.name,
            case.verdict,
            if serde_ok { "Accept" } else { "Reject" }
        );
    }
    println!(
        "i_: {} files, qme accepts {qme}, serde_json accepts {serde}",
        cases.len()
    );
}

#[test]
fn interpreter_agrees_with_compiled_parser() {
    let mut compared = 0;
    let failures = suite()
        .iter()
        .filter(|c| c.bytes.len() <= EVAL_MAX_BYTES)
        .filter_map(|c| {
            let text = std::str::from_utf8(&c.bytes).ok()?;
            compared += 1;
            let eval = eval_accepts(text);
            (eval != (c.verdict == Verdict::Accept))
                .then(|| format!("{}: eval accepts = {eval}", c.name))
        })
        .collect();
    println!("interpreter pass: {compared} files");
    assert!(
        compared > 250,
        "only {compared} files reached the interpreter"
    );
    assert_no_failures("interpreter/compiled disagreements", failures);
}

/// A syntactically valid document, with the constructs that strict validators tend to get wrong.
fn json_document() -> impl Strategy<Value = String> {
    let string = r#""([a-z /{}\[\]:,é€]|\\["\\/bfnrt]|\\u00[0-9a-fA-F]{2}){0,6}""#;
    let leaf = prop_oneof![
        Just("null".to_string()),
        Just("true".to_string()),
        Just("false".to_string()),
        "-?(0|[1-9][0-9]{0,6})(\\.[0-9]{1,4})?([eE][+-]?[0-9]{1,2})?",
        string,
    ];
    leaf.prop_recursive(4, 32, 4, move |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..4)
                .prop_map(|items| format!("[{}]", items.join(", "))),
            prop::collection::vec((string, inner), 0..4).prop_map(|members| {
                let members: Vec<String> = members
                    .into_iter()
                    .map(|(key, value)| format!("{key}:{value}"))
                    .collect();
                format!("{{{}}}", members.join(","))
            }),
        ]
    })
}

/// Fragments that break a document in interesting ways when spliced into it.
fn noise() -> impl Strategy<Value = String> {
    prop::sample::select(vec![
        "", "{", "}", "[", "]", ",", ":", "\"", "\\", "0", "1", "-", "+", ".", "e", " ", "\n",
        "\t", "\r", "\u{c}", "\u{1}", "\u{7f}", "\u{feff}", "u", "x", "true", "nul", "\\u12", "é",
    ])
    .prop_map(str::to_string)
}

/// A valid document with up to three splices, so both verdicts are common.
fn mutated_document() -> impl Strategy<Value = String> {
    let splice = (any::<prop::sample::Index>(), 0..3usize, noise());
    (json_document(), prop::collection::vec(splice, 0..4)).prop_map(|(document, splices)| {
        let mut chars: Vec<char> = document.chars().collect();
        for (at, remove, insert) in splices {
            let at = at.index(chars.len() + 1);
            let end = (at + remove).min(chars.len());
            chars.splice(at..end, insert.chars());
        }
        chars.into_iter().collect()
    })
}

/// Compares verdicts with `serde_json`, skipping the two places where it goes beyond the
/// RFC 8259 grammar: it rejects unpaired surrogate escapes and numbers that overflow `f64`.
fn assert_matches_serde(text: &str) -> Result<(), TestCaseError> {
    let serde = serde_json::from_str::<serde_json::Value>(text);
    if let Err(err) = &serde {
        let message = err.to_string();
        if message.contains("surrogate") || message.contains("number out of range") {
            return Ok(());
        }
    }
    prop_assert_eq!(eval_accepts(text), serde.is_ok(), "input: {:?}", text);
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 1024,
        failure_persistence: None,
        ..ProptestConfig::default()
    })]

    #[test]
    fn agrees_with_serde_json_on_documents(text in json_document()) {
        prop_assert!(eval_accepts(&text), "rejected a valid document: {:?}", text);
        assert_matches_serde(&text)?;
    }

    #[test]
    fn agrees_with_serde_json_on_mutated_documents(text in mutated_document()) {
        assert_matches_serde(&text)?;
    }
}

#[test]
fn deep_nesting_is_accepted_when_balanced_and_rejected_when_not() {
    // No recursion and no depth limit: the parser keeps open containers on a heap `Vec`.
    let depth = 2_000;
    let balanced = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
    assert!(eval_accepts(&balanced));
    assert!(!eval_accepts(&balanced[1..]));
    assert!(!eval_accepts(&balanced[..balanced.len() - 1]));
}
