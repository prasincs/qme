//! End-to-end P3 tests comparing `qme_core::mir` -> Cranelift 0.135 (linked against
//! pure-Rust `qme_core::runtime_tcb::native_rt::NATIVE_RT_SOURCE`) against
//! `qme_core::lang::eval`.

use qme_core::lang::eval::{EvalValue, build_fn_tables, eval_fn_call_in_program};
use qme_core::lang::{check_program, parse_program};
use qme_core::mir::lower_program;
use qme_harness::codegen_cranelift_mir::{
    MIR_TRAP_EXIT_CODE, MirCraneliftOptions, compile_mir_binary, run_mir_fn_i64,
};
use std::fs;
use std::process::Command;

fn lower_checked(src: &str) -> (qme_core::lang::ast::Program, qme_core::mir::MirModule) {
    let prog = parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e}"));
    let report = check_program(&prog);
    assert!(
        report.is_ok(),
        "typecheck failed: {:?}",
        report.diagnostics
    );
    let mir = lower_program(&prog, &report.proven_no_overflow)
        .unwrap_or_else(|e| panic!("MIR lowering failed: {e}"));
    (prog, mir)
}

fn eval_i64(prog: &qme_core::lang::ast::Program, fn_name: &str, args: &[i64]) -> i64 {
    let (fns, _) = build_fn_tables(prog);
    let eval_args: Vec<EvalValue> = args.iter().map(|&v| EvalValue::Int(i128::from(v))).collect();
    match eval_fn_call_in_program(fn_name, eval_args, &fns)
        .unwrap_or_else(|e| panic!("eval `{fn_name}({args:?})` failed: {e}"))
    {
        EvalValue::Int(v) => i64::try_from(v).expect("eval int fits in i64"),
        other => panic!("expected EvalValue::Int, got {other:?}"),
    }
}

#[test]
fn p3_array_fill_lit_index_mutate_len_clone_parity() {
    let src = r#"
        fn fill_and_sum(n: Int) -> Int {
            let mut a: unique Array<Int> = Array::fill(n, 7);
            a[0] = 10;
            a[1] = 20;
            let len: Int = a.len();
            let mut acc: Int = len;
            for i in 0..len {
                acc = acc + a.get(i);
            }
            return acc;
        }

        fn lit_and_clone() -> Int {
            let a: Array<Int> = [1, 2, 3, 4];
            let mut b: unique Array<Int> = Array::clone(a);
            b[2] = 100;
            return a[2] + b[2] + a.len() + b.len();
        }
    "#;
    let (prog, mir) = lower_checked(src);

    let expected_fill = eval_i64(&prog, "fill_and_sum", &[5]);
    let got_fill = run_mir_fn_i64(&mir, "fill_and_sum", &[5]).expect("run fill_and_sum");
    assert_eq!(
        got_fill.exit_code, 0,
        "fill_and_sum failed: stderr={}",
        got_fill.stderr
    );
    assert_eq!(got_fill.value_i64, Some(expected_fill));

    let expected_lit = eval_i64(&prog, "lit_and_clone", &[]);
    let got_lit = run_mir_fn_i64(&mir, "lit_and_clone", &[]).expect("run lit_and_clone");
    assert_eq!(
        got_lit.exit_code, 0,
        "lit_and_clone failed: stderr={}",
        got_lit.stderr
    );
    assert_eq!(got_lit.value_i64, Some(expected_lit));
}

#[test]
fn p3_array_oob_index_traps_exit_101() {
    let src = r#"
        fn read_at(idx: Int) -> Int {
            let a: Array<Int> = [10, 20, 30];
            return a[idx];
        }

        fn write_at(idx: Int) -> Int {
            let mut a: unique Array<Int> = Array::fill(3, 1);
            a[idx] = 99;
            return a[0];
        }
    "#;
    let (_prog, mir) = lower_checked(src);

    for idx in [-1, 3, 100] {
        let r = run_mir_fn_i64(&mir, "read_at", &[idx]).expect("run read_at");
        assert_eq!(
            r.exit_code, MIR_TRAP_EXIT_CODE,
            "read_at({idx}) expected exit 101, got {} (stderr={})",
            r.exit_code, r.stderr
        );
        assert!(
            r.stderr.contains("out of bounds"),
            "read_at({idx}) expected bounds error message, got: {}",
            r.stderr
        );

        let w = run_mir_fn_i64(&mir, "write_at", &[idx]).expect("run write_at");
        assert_eq!(
            w.exit_code, MIR_TRAP_EXIT_CODE,
            "write_at({idx}) expected exit 101, got {} (stderr={})",
            w.exit_code, w.stderr
        );
        assert!(
            w.stderr.contains("out of bounds"),
            "write_at({idx}) expected bounds error message, got: {}",
            w.stderr
        );
    }

    let ok = run_mir_fn_i64(&mir, "read_at", &[2]).expect("run read_at(2)");
    assert_eq!(ok.exit_code, 0);
    assert_eq!(ok.value_i64, Some(30));
}

#[test]
fn p3_loop_allocated_arrays_zero_leaks() {
    let src = r#"
        fn main() -> Int {
            let mut acc: Int = 0;
            for i in 0..200 {
                let mut a: unique Array<Int> = Array::fill(16, i);
                let b: Array<Int> = Array::clone(a);
                a[0] = b[0] + 1;
                acc = acc + a[0];
            }
            return acc;
        }
    "#;
    let (prog, mir) = lower_checked(src);
    let expected = eval_i64(&prog, "main", &[]);

    let out_bin = std::env::temp_dir().join(format!(
        "qme_p3_leak_test_{}",
        std::process::id()
    ));
    let bin_path = compile_mir_binary(&mir, &out_bin, &MirCraneliftOptions::default())
        .expect("compile_mir_binary");

    let output = Command::new(&bin_path)
        .env("QME_CHECK_LEAKS", "1")
        .env("QME_REPORT_MEM", "1")
        .output()
        .expect("execute leak check binary");
    let _ = fs::remove_file(&bin_path);

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(0),
        "expected exit 0 with QME_CHECK_LEAKS=1, got {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status.code()
    );
    assert_eq!(stdout.trim(), expected.to_string());
    assert!(
        stderr.contains("live_allocs=0 live_bytes=0"),
        "expected 0 live allocs/bytes in QME_REPORT_MEM output, got:\n{stderr}"
    );
}

#[test]
fn p3_tuples_let_destructure_fields_and_fn_passing_parity() {
    let src = r#"
        fn make_pair(x: Int) -> (Int, Int) {
            return (x, x + 5);
        }

        fn sum_pair(p: (Int, Int)) -> Int {
            return p.0 + p.1;
        }

        fn tuple_ops(x: Int) -> Int {
            let (a, b) = (10, 20);
            let p: (Int, Int) = make_pair(x);
            let q: (Int, (Int, Int)) = (a, p);
            return a + b + p.0 + p.1 + sum_pair(q.1);
        }
    "#;
    let (prog, mir) = lower_checked(src);

    for x in [0, 3, -7, 42] {
        let expected = eval_i64(&prog, "tuple_ops", &[x]);
        let got = run_mir_fn_i64(&mir, "tuple_ops", &[x]).expect("run tuple_ops");
        assert_eq!(
            got.exit_code, 0,
            "tuple_ops({x}) failed: stderr={}",
            got.stderr
        );
        assert_eq!(got.value_i64, Some(expected), "tuple_ops({x}) mismatch");
    }
}
