//! End-to-end tests comparing `qme_core::mir` -> Cranelift 0.135 -> native binary
//! against `qme_core::lang::eval`.

use qme_core::lang::eval::{EvalValue, build_fn_tables, eval_fn_call_in_program};
use qme_core::lang::{check_program, parse_program};
use qme_core::mir::{MirBinOp, MirExpr, MirOverflow, MirStmt, lower_program};
use qme_harness::codegen_cranelift_mir::{
    MIR_TRAP_EXIT_CODE, MirCraneliftOptions, compile_mir_binary, compile_mir_to_object,
    run_mir_fn_i64,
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

fn contains_overflow_tag(expr: &MirExpr, expected: MirOverflow) -> bool {
    match expr {
        MirExpr::Binary {
            overflow, lhs, rhs, ..
        } => {
            *overflow == Some(expected)
                || contains_overflow_tag(lhs, expected)
                || contains_overflow_tag(rhs, expected)
        }
        MirExpr::Unary {
            overflow, operand, ..
        } => *overflow == Some(expected) || contains_overflow_tag(operand, expected),
        MirExpr::Call { args, .. } => args.iter().any(|a| contains_overflow_tag(a, expected)),
        MirExpr::Block(b) => {
            b.stmts.iter().any(|s| stmt_has_overflow(s, expected))
                || b.tail_expr
                    .as_deref()
                    .is_some_and(|e| contains_overflow_tag(e, expected))
        }
        _ => false,
    }
}

fn stmt_has_overflow(stmt: &MirStmt, expected: MirOverflow) -> bool {
    match stmt {
        MirStmt::Let { value, .. }
        | MirStmt::Assign { value, .. }
        | MirStmt::Return { value }
        | MirStmt::Expr(value) => contains_overflow_tag(value, expected),
        _ => false,
    }
}

fn contains_binop(expr: &MirExpr, pred: &dyn Fn(MirBinOp) -> bool) -> bool {
    match expr {
        MirExpr::Binary { op, lhs, rhs, .. } => {
            pred(*op) || contains_binop(lhs, pred) || contains_binop(rhs, pred)
        }
        MirExpr::Unary { operand, .. } => contains_binop(operand, pred),
        MirExpr::Call { args, .. } => args.iter().any(|a| contains_binop(a, pred)),
        MirExpr::Block(b) => {
            b.stmts.iter().any(|s| match s {
                MirStmt::Let { value, .. }
                | MirStmt::Assign { value, .. }
                | MirStmt::Return { value }
                | MirStmt::Expr(value) => contains_binop(value, pred),
                _ => false,
            }) || b
                .tail_expr
                .as_deref()
                .is_some_and(|e| contains_binop(e, pred))
        }
        _ => false,
    }
}

#[test]
fn mir_overflow_trap_exits_101_on_i64_max_plus_1() {
    let src = r#"
        fn add_unbounded(a: Int, b: Int) -> Int {
            return a + b;
        }
    "#;
    let (_prog, mir) = lower_checked(src);
    assert!(
        mir.functions[0]
            .body
            .stmts
            .iter()
            .any(|s| stmt_has_overflow(s, MirOverflow::Trap)),
        "expected MirOverflow::Trap on unbounded `a + b`"
    );

    let ok = run_mir_fn_i64(&mir, "add_unbounded", &[40, 2]).expect("run ok");
    assert_eq!(ok.exit_code, 0);
    assert_eq!(ok.value_i64, Some(42));

    let trapped = run_mir_fn_i64(&mir, "add_unbounded", &[i64::MAX, 1]).expect("run trap");
    assert_eq!(
        trapped.exit_code, MIR_TRAP_EXIT_CODE,
        "expected trap exit 101, got {} (stderr: {})",
        trapped.exit_code, trapped.stderr
    );
    assert!(
        trapped.stderr.contains("overflow"),
        "expected overflow message in stderr, got: {}",
        trapped.stderr
    );
}

#[test]
fn mir_proven_no_overflow_executes_fast_bare_add() {
    let src = r#"
        fn inc_bounded(a: { a: Int | a >= 0 && a < 100 }) -> Int {
            return a + 1;
        }
    "#;
    let (prog, mir) = lower_checked(src);
    assert!(
        mir.functions[0]
            .body
            .stmts
            .iter()
            .any(|s| stmt_has_overflow(s, MirOverflow::ProvenNoOverflow)),
        "expected MirOverflow::ProvenNoOverflow on bounded `a + 1`"
    );

    // Ensure the emitted object compiles cleanly and does NOT import the overflow trap stub.
    let obj = compile_mir_to_object(&mir, &MirCraneliftOptions::default()).expect("compile obj");
    assert!(!obj.object_bytes.is_empty());
    let has_trap_sym = obj
        .object_bytes
        .windows(b"qme_mir_rt_trap_overflow".len())
        .any(|w| w == b"qme_mir_rt_trap_overflow");
    assert!(
        !has_trap_sym,
        "ProvenNoOverflow function must emit bare `iadd` with no reference to overflow trap"
    );

    for x in [0, 1, 42, 99] {
        let expected = eval_i64(&prog, "inc_bounded", &[x]);
        let res = run_mir_fn_i64(&mir, "inc_bounded", &[x]).expect("run inc_bounded");
        assert_eq!(res.exit_code, 0);
        assert_eq!(res.value_i64, Some(expected));
    }
}

#[test]
fn mir_nat_shift_right_and_bit_and_parity() {
    let src = r#"
        fn div_pow2(n: Nat) -> Nat {
            return n / 2;
        }
        fn mod_pow2(n: Nat) -> Nat {
            return n % 4;
        }
    "#;
    let (prog, mir) = lower_checked(src);

    let div_fn = mir.functions.iter().find(|f| f.name == "div_pow2").unwrap();
    let mod_fn = mir.functions.iter().find(|f| f.name == "mod_pow2").unwrap();
    assert!(
        div_fn.body.stmts.iter().any(|s| match s {
            MirStmt::Return { value } => {
                contains_binop(value, &|op| matches!(op, MirBinOp::NatShiftRight(1)))
            }
            _ => false,
        }),
        "expected NatShiftRight(1) for `n / 2`"
    );
    assert!(
        mod_fn.body.stmts.iter().any(|s| match s {
            MirStmt::Return { value } => {
                contains_binop(value, &|op| matches!(op, MirBinOp::NatBitAnd(3)))
            }
            _ => false,
        }),
        "expected NatBitAnd(3) for `n % 4`"
    );

    for n in [0, 1, 2, 3, 7, 16, 1025, 1_000_003] {
        let exp_div = eval_i64(&prog, "div_pow2", &[n]);
        let got_div = run_mir_fn_i64(&mir, "div_pow2", &[n]).expect("run div_pow2");
        assert_eq!(got_div.exit_code, 0);
        assert_eq!(got_div.value_i64, Some(exp_div), "div_pow2({n}) mismatch");

        let exp_mod = eval_i64(&prog, "mod_pow2", &[n]);
        let got_mod = run_mir_fn_i64(&mir, "mod_pow2", &[n]).expect("run mod_pow2");
        assert_eq!(got_mod.exit_code, 0);
        assert_eq!(got_mod.value_i64, Some(exp_mod), "mod_pow2({n}) mismatch");
    }
}

#[test]
fn mir_div_zero_and_min_div_neg_one_trap_101() {
    let src = r#"
        fn safe_div(a: Int, b: Int) -> Int {
            return a / b;
        }
        fn safe_rem(a: Int, b: Int) -> Int {
            return a % b;
        }
    "#;
    let (_prog, mir) = lower_checked(src);

    let div_zero = run_mir_fn_i64(&mir, "safe_div", &[10, 0]).expect("run div 0");
    assert_eq!(div_zero.exit_code, MIR_TRAP_EXIT_CODE);

    let rem_zero = run_mir_fn_i64(&mir, "safe_rem", &[10, 0]).expect("run rem 0");
    assert_eq!(rem_zero.exit_code, MIR_TRAP_EXIT_CODE);

    let div_ovf = run_mir_fn_i64(&mir, "safe_div", &[i64::MIN, -1]).expect("run min / -1");
    assert_eq!(div_ovf.exit_code, MIR_TRAP_EXIT_CODE);

    let rem_ovf = run_mir_fn_i64(&mir, "safe_rem", &[i64::MIN, -1]).expect("run min % -1");
    assert_eq!(rem_ovf.exit_code, MIR_TRAP_EXIT_CODE);

    let ok = run_mir_fn_i64(&mir, "safe_div", &[42, 6]).expect("run ok div");
    assert_eq!(ok.exit_code, 0);
    assert_eq!(ok.value_i64, Some(7));
}

#[test]
fn mir_loops_if_else_and_recursive_fib_match_eval() {
    let src = r#"
        fn sum_for(n: Int) -> Int {
            let mut acc: Int = 0;
            for i in 0..n {
                if i % 2 == 0 {
                    acc = acc + i;
                } else {
                    acc = acc + 1;
                }
            }
            return acc;
        }

        fn sum_while_continue(n: Int) -> Int {
            let mut i: Int = 0;
            let mut acc: Int = 0;
            while i < n {
                i = i + 1;
                if i == 3 {
                    continue;
                }
                acc = acc + i;
            }
            return acc;
        }

        fn loop_break(n: Int) -> Int {
            let mut i: Int = 0;
            let mut acc: Int = 0;
            loop {
                if i >= n {
                    break;
                }
                acc = acc + i;
                i = i + 1;
            }
            return acc;
        }

        fn fib(n: Int) -> Int {
            if n <= 1 {
                return n;
            }
            return fib(n - 1) + fib(n - 2);
        }

        fn main() -> Int {
            return fib(15);
        }
    "#;
    let (prog, mir) = lower_checked(src);

    for (name, arg) in [
        ("sum_for", 10),
        ("sum_while_continue", 10),
        ("loop_break", 10),
        ("fib", 15),
    ] {
        let expected = eval_i64(&prog, name, &[arg]);
        let res = run_mir_fn_i64(&mir, name, &[arg]).expect("run mir fn");
        assert_eq!(
            res.exit_code, 0,
            "{name}({arg}) exited {} stderr={}",
            res.exit_code, res.stderr
        );
        assert_eq!(res.value_i64, Some(expected), "{name}({arg}) mismatch");
    }

    // Also test standalone compile_mir_binary targeting `main`.
    let out_bin = std::env::temp_dir().join(format!("qme_mir_main_test_{}", std::process::id()));
    let bin_path = compile_mir_binary(&mir, &out_bin, &MirCraneliftOptions::default())
        .expect("compile_mir_binary");
    let out = Command::new(&bin_path).output().expect("exec mir binary");
    let _ = fs::remove_file(&bin_path);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "610");
}

#[test]
fn mir_u8_nat_shift_right_ge_bit_width_returns_zero() {
    use qme_core::codegen_rust::IntWidth;
    use qme_core::mir::{MirBlock, MirFunction, MirModule, MirParam, MirType};
    use qme_core::modes::Mode;
    use qme_core::qtt::Grade;

    let mir = MirModule {
        int_width: IntWidth::I64,
        structs: vec![],
        enums: vec![],
        functions: vec![MirFunction {
            name: "u8_div_256".to_string(),
            type_params: vec![],
            params: vec![MirParam {
                name: "x".to_string(),
                ty: MirType::U8,
                grade: Grade::Omega,
                mode: Mode::global_shared(),
            }],
            ret_ty: MirType::U8,
            body: MirBlock {
                stmts: vec![MirStmt::Return {
                    value: MirExpr::Binary {
                        op: MirBinOp::NatShiftRight(8),
                        overflow: None,
                        lhs: Box::new(MirExpr::Var("x".to_string(), MirType::U8)),
                        rhs: Box::new(MirExpr::Int(256, MirType::Int(IntWidth::I64))),
                        ty: MirType::U8,
                    },
                }],
                tail_expr: None,
                ty: MirType::Unit,
            },
        }],
    };

    for x in [0, 1, 42, 127, 255] {
        let res = run_mir_fn_i64(&mir, "u8_div_256", &[x]).expect("run u8_div_256");
        assert_eq!(
            res.exit_code, 0,
            "u8_div_256({x}) exited {} stderr={}",
            res.exit_code, res.stderr
        );
        assert_eq!(
            res.value_i64,
            Some(0),
            "u8_div_256({x}) must return 0, got {:?}",
            res.value_i64
        );
    }

    // Also test end-to-end through `lower_checked` if `x: U8; x / 256` lowers directly.
    let src = r#"
        fn u8_div_256_src(x: U8) -> U8 {
            return x / 256;
        }
    "#;
    let (_prog, lowered_mir) = lower_checked(src);
    for x in [1, 42, 255] {
        let res = run_mir_fn_i64(&lowered_mir, "u8_div_256_src", &[x]).expect("run u8_div_256_src");
        assert_eq!(res.exit_code, 0);
        assert_eq!(
            res.value_i64,
            Some(0),
            "u8_div_256_src({x}) must return 0, got {:?}",
            res.value_i64
        );
    }
}

#[test]
fn mir_diverging_if_condition_returns_cleanly() {
    use qme_core::codegen_rust::IntWidth;
    use qme_core::mir::{MirBlock, MirFunction, MirModule, MirType};

    // Represents `if ({ return 7; }) { 1 } else { 2 }` returning 7 cleanly.
    let mir = MirModule {
        int_width: IntWidth::I64,
        structs: vec![],
        enums: vec![],
        functions: vec![MirFunction {
            name: "div_if_cond".to_string(),
            type_params: vec![],
            params: vec![],
            ret_ty: MirType::Int(IntWidth::I64),
            body: MirBlock {
                stmts: vec![MirStmt::If {
                    cond: MirExpr::Block(MirBlock {
                        stmts: vec![MirStmt::Return {
                            value: MirExpr::Int(7, MirType::Int(IntWidth::I64)),
                        }],
                        tail_expr: None,
                        ty: MirType::Bool,
                    }),
                    then_block: MirBlock {
                        stmts: vec![MirStmt::Return {
                            value: MirExpr::Int(1, MirType::Int(IntWidth::I64)),
                        }],
                        tail_expr: None,
                        ty: MirType::Unit,
                    },
                    else_block: Some(MirBlock {
                        stmts: vec![MirStmt::Return {
                            value: MirExpr::Int(2, MirType::Int(IntWidth::I64)),
                        }],
                        tail_expr: None,
                        ty: MirType::Unit,
                    }),
                }],
                tail_expr: None,
                ty: MirType::Unit,
            },
        }],
    };

    let res = run_mir_fn_i64(&mir, "div_if_cond", &[]).expect("run div_if_cond");
    assert_eq!(
        res.exit_code, 0,
        "div_if_cond exited {} stderr={}",
        res.exit_code, res.stderr
    );
    assert_eq!(res.value_i64, Some(7));
}

#[test]
fn mir_unsigned_literal_range_checks_and_widening() {
    use qme_core::codegen_rust::IntWidth;
    use qme_core::mir::{MirBlock, MirFunction, MirModule, MirParam, MirType};
    use qme_core::modes::Mode;
    use qme_core::qtt::Grade;

    let make_ret_lit = |ty: MirType, val: i128| MirModule {
        int_width: IntWidth::I64,
        structs: vec![],
        enums: vec![],
        functions: vec![MirFunction {
            name: "lit".to_string(),
            type_params: vec![],
            params: vec![],
            ret_ty: ty.clone(),
            body: MirBlock {
                stmts: vec![MirStmt::Return {
                    value: MirExpr::Int(val, ty),
                }],
                tail_expr: None,
                ty: MirType::Unit,
            },
        }],
    };

    assert!(compile_mir_to_object(&make_ret_lit(MirType::U8, 256), &MirCraneliftOptions::default()).is_err());
    assert!(compile_mir_to_object(&make_ret_lit(MirType::U8, -1), &MirCraneliftOptions::default()).is_err());
    assert!(compile_mir_to_object(&make_ret_lit(MirType::U32, i128::from(u32::MAX) + 1), &MirCraneliftOptions::default()).is_err());
    assert!(compile_mir_to_object(&make_ret_lit(MirType::U64, i128::from(u64::MAX) + 1), &MirCraneliftOptions::default()).is_err());
    assert!(compile_mir_to_object(&make_ret_lit(MirType::U64, -1), &MirCraneliftOptions::default()).is_err());

    // Comparison widening: 0u8 == 256i64 must widen 0u8 -> 0i64 (false), never truncate 256i64 -> 0u8!
    let cmp_mir = MirModule {
        int_width: IntWidth::I64,
        structs: vec![],
        enums: vec![],
        functions: vec![MirFunction {
            name: "u8_eq_256".to_string(),
            type_params: vec![],
            params: vec![MirParam {
                name: "x".to_string(),
                ty: MirType::U8,
                grade: Grade::Omega,
                mode: Mode::global_shared(),
            }],
            ret_ty: MirType::Bool,
            body: MirBlock {
                stmts: vec![MirStmt::Return {
                    value: MirExpr::Binary {
                        op: MirBinOp::Eq,
                        overflow: None,
                        lhs: Box::new(MirExpr::Var("x".to_string(), MirType::U8)),
                        rhs: Box::new(MirExpr::Int(256, MirType::Int(IntWidth::I64))),
                        ty: MirType::Bool,
                    },
                }],
                tail_expr: None,
                ty: MirType::Unit,
            },
        }],
    };
    let res = run_mir_fn_i64(&cmp_mir, "u8_eq_256", &[0]).expect("run u8_eq_256");
    assert_eq!(res.exit_code, 0);
    assert_eq!(res.value_i64, Some(0), "0u8 == 256i64 must be false (0)");

    // Mixed U64 / I64 comparison cannot be widened losslessly in I64 -> must return Err.
    let bad_cmp_mir = MirModule {
        int_width: IntWidth::I64,
        structs: vec![],
        enums: vec![],
        functions: vec![MirFunction {
            name: "u64_lt_i64".to_string(),
            type_params: vec![],
            params: vec![
                MirParam {
                    name: "a".to_string(),
                    ty: MirType::U64,
                    grade: Grade::Omega,
                    mode: Mode::global_shared(),
                },
                MirParam {
                    name: "b".to_string(),
                    ty: MirType::I64,
                    grade: Grade::Omega,
                    mode: Mode::global_shared(),
                },
            ],
            ret_ty: MirType::Bool,
            body: MirBlock {
                stmts: vec![MirStmt::Return {
                    value: MirExpr::Binary {
                        op: MirBinOp::Lt,
                        overflow: None,
                        lhs: Box::new(MirExpr::Var("a".to_string(), MirType::U64)),
                        rhs: Box::new(MirExpr::Var("b".to_string(), MirType::I64)),
                        ty: MirType::Bool,
                    },
                }],
                tail_expr: None,
                ty: MirType::Unit,
            },
        }],
    };
    assert!(compile_mir_to_object(&bad_cmp_mir, &MirCraneliftOptions::default()).is_err());
}


/// A shift has the type of its left operand, whatever the type of the amount (issue #40).
#[test]
fn mir_shift_by_a_fixed_width_amount_matches_eval() {
    let src = "
fn shl(a: Int) -> Int { let k: U8 = 1; return a << k; }
fn shr(a: Int) -> Int { let k: U8 = 1; return a >> k; }";
    let (prog, mir) = lower_checked(src);
    for f in ["shl", "shr"] {
        for a in [263, 1000, -8] {
            let compiled = run_mir_fn_i64(&mir, f, &[a]).unwrap_or_else(|e| panic!("{f}({a}): {e}"));
            assert_eq!(compiled.value_i64, Some(eval_i64(&prog, f, &[a])), "{f}({a})");
        }
    }
}
