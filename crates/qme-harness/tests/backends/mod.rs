//! Runs one program on every backend, and reports which of its cases is wrong.

use qme_core::codegen_rust::{IntWidth, RustCodegenOptions, emit_rust_from_source};
use qme_core::lang::check_source;
use qme_core::lang::eval::eval_program_fn_with_hooks;
use qme_core::lang::parser::parse_program;
use qme_harness::codegen_cranelift::{CraneliftOptions, compile_and_run_cranelift_with_opts};
use std::collections::BTreeMap;
use std::fs;
use std::process::{Command, id};

/// A Boolean expression written in QME, and its value.
pub type Case = (String, bool);

pub fn evaluated(src: &str) -> String {
    let program = parse_program(src).expect("parse");
    let run = eval_program_fn_with_hooks(&program, "main", Vec::new(), BTreeMap::new(), true);
    run.expect("eval").result.expect("no abort").to_string()
}

/// What the program prints, or `Err(stderr)` if it stops with a run-time error.
pub fn cranelift(src: &str, int_width: IntWidth) -> Result<String, String> {
    let opts = CraneliftOptions { entry: Some("main".into()), int_width, ..Default::default() };
    let run = compile_and_run_cranelift_with_opts(src, &opts, &[("QME_CHECK_LEAKS", "1")]);
    let run = run.expect("compile");
    assert_eq!(run.signal, None, "{}", run.stderr);
    if run.exit_code == 0 { Ok(run.stdout.trim().to_string()) } else { Err(run.stderr) }
}

/// As [`cranelift`]. `name` must be unique among concurrent tests.
pub fn rust(src: &str, int_width: IntWidth, name: &str) -> Result<String, String> {
    let opts = RustCodegenOptions { int_width, ..Default::default() };
    let emitted = emit_rust_from_source(src, &opts).expect("emit").rust_source;
    let emitted = emitted.replace("pub fn main()", "pub fn qme_main()");
    let path = std::env::temp_dir().join(format!("qme_{name}_{int_width:?}_{}", id()));
    let source = path.with_extension("rs");
    let main = format!("{emitted}\nfn main() {{ let r = qme_main(); println!(\"{{r}}\"); }}");
    fs::write(&source, main).expect("write");
    let rustc = Command::new("rustc")
        .args(["--edition=2024", "-Copt-level=2", "-Awarnings", "-o"])
        .args([&path, &source])
        .output()
        .expect("rustc");
    assert!(rustc.status.success(), "{}", String::from_utf8_lossy(&rustc.stderr));
    let run = Command::new(&path).output().expect("run");
    let _ = (fs::remove_file(&source), fs::remove_file(&path));
    if run.status.success() {
        Ok(String::from_utf8_lossy(&run.stdout).trim().to_string())
    } else {
        Err(String::from_utf8_lossy(&run.stderr).into_owned())
    }
}

/// A program that returns the number of the first case it gets wrong, or 0.
pub fn program(decls: &str, cases: &[Case]) -> String {
    let checks: String = cases
        .iter()
        .enumerate()
        .map(|(i, (expr, value))| format!("  if ({expr}) != {value} {{ return {}; }}\n", i + 1))
        .collect();
    let src = format!("{decls}\nfn main() -> Int {{\n{checks}  return 0;\n}}\n");
    let report = check_source(&src);
    assert!(report.diagnostics.is_empty(), "{:?}\n{src}", report.diagnostics);
    src
}

pub fn assert_all_right(cases: &[Case], backend: &str, first_wrong: &str) {
    if first_wrong != "0" {
        let n: usize = first_wrong.parse().expect("a case number");
        panic!("{backend} gets this wrong: {:?}", cases[n - 1]);
    }
}
