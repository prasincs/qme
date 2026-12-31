//! Unit tests for the P0 shared typed, Grade-0-erased MIR skeleton (`issue #18`).

use super::{
    MirBinOp, MirExpr, MirLowerError, MirOverflow, MirStmt, lower_program,
};
use crate::lang::{check_program, parse_program};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

fn examples_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples")
}

fn lower_example(filename: &str) -> Result<super::MirModule, MirLowerError> {
    let path = examples_dir().join(filename);
    let src = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    let prog = parse_program(&src)
        .unwrap_or_else(|e| panic!("failed to parse {filename}: {e}"));
    let report = check_program(&prog);
    lower_program(&prog, &report.proven_no_overflow)
}

#[test]
fn lowers_numeric_array_tuple_examples() {
    let targets = [
        "sieve_of_eratosthenes.qme",
        "clbg_nbody.qme",
        "clbg_spectral_norm.qme",
        "clbg_fannkuch.qme",
        "binary_search.qme",
        "insertion_sort.qme",
    ];

    for file in targets {
        let mir = lower_example(file)
            .unwrap_or_else(|e| panic!("expected {file} to lower cleanly, got: {e}"));
        assert!(
            !mir.functions.is_empty(),
            "expected at least one lowered function in {file}"
        );
    }
}

#[test]
fn grade0_obs_erasure_produces_identical_mir() {
    let with_obs = r#"
        fn compute(n: Nat) -> Int {
            let mut acc: Int = 0;
            for i in 0..n {
                obs { #probe(i, acc); }
                acc = acc + i;
            }
            let 0 diag: View = #diagram[acc](acc);
            return acc;
        }
    "#;
    let stripped = r#"
        fn compute(n: Nat) -> Int {
            let mut acc: Int = 0;
            for i in 0..n {
                acc = acc + i;
            }
            return acc;
        }
    "#;

    let p_obs = parse_program(with_obs).expect("parse with_obs");
    let r_obs = check_program(&p_obs);
    let m_obs = lower_program(&p_obs, &r_obs.proven_no_overflow).expect("lower with_obs");

    let p_strip = parse_program(stripped).expect("parse stripped");
    let r_strip = check_program(&p_strip);
    let m_strip = lower_program(&p_strip, &r_strip.proven_no_overflow).expect("lower stripped");

    assert_eq!(m_obs, m_strip, "MIR must be identical after Grade-0 erasure");
}

#[test]
fn tags_proven_no_overflow_for_refined_add() {
    let src = r#"
        fn inc_bounded(a: { a: Int | a >= 0 && a < 100 }) -> Int {
            return a + 1;
        }
    "#;
    let prog = parse_program(src).expect("parse inc_bounded");
    let report = check_program(&prog);
    assert!(report.is_ok(), "unexpected errors: {:?}", report.diagnostics);
    assert!(
        !report.proven_no_overflow.is_empty(),
        "expected checker to populate proven_no_overflow for `a + 1` with `a >= 0 && a < 100`"
    );

    let mir = lower_program(&prog, &report.proven_no_overflow).expect("lower inc_bounded");
    let func = &mir.functions[0];
    let ret_expr = match &func.body.stmts[0] {
        MirStmt::Return { value } => value,
        other => panic!("expected Return stmt, got {other:?}"),
    };
    match ret_expr {
        MirExpr::Binary {
            op: MirBinOp::Add,
            overflow,
            ..
        } => {
            assert_eq!(*overflow, Some(MirOverflow::ProvenNoOverflow));
        }
        other => panic!("expected Add binary expr, got {other:?}"),
    }

    // Without checker provenance, interval bounds still prove `a + 1` fits in i64.
    let empty = BTreeSet::new();
    let mir_interval = lower_program(&prog, &empty).expect("lower without provenance");
    let ret_expr2 = match &mir_interval.functions[0].body.stmts[0] {
        MirStmt::Return { value } => value,
        other => panic!("expected Return stmt, got {other:?}"),
    };
    match ret_expr2 {
        MirExpr::Binary {
            op: MirBinOp::Add,
            overflow,
            ..
        } => {
            assert_eq!(*overflow, Some(MirOverflow::IntervalElided));
        }
        other => panic!("expected Add binary expr, got {other:?}"),
    }
}

#[test]
fn tags_trap_for_unbounded_int_add() {
    let src = r#"
        fn add_unbounded(a: Int, b: Int) -> Int {
            return a + b;
        }
    "#;
    let prog = parse_program(src).expect("parse add_unbounded");
    let empty = BTreeSet::new();
    let mir = lower_program(&prog, &empty).expect("lower add_unbounded");
    match &mir.functions[0].body.stmts[0] {
        MirStmt::Return {
            value:
                MirExpr::Binary {
                    op: MirBinOp::Add,
                    overflow,
                    ..
                },
        } => assert_eq!(*overflow, Some(MirOverflow::Trap)),
        other => panic!("expected Add Return stmt, got {other:?}"),
    }
}

#[test]
fn strength_reduces_nat_div_and_rem_by_power_of_two() {
    let src = r#"
        fn half_and_mod(n: Nat) -> (Nat, Nat) {
            return (n / 2, n % 8);
        }
    "#;
    let prog = parse_program(src).expect("parse half_and_mod");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower half_and_mod");
    match &mir.functions[0].body.stmts[0] {
        MirStmt::Return {
            value: MirExpr::Tuple(elems, _),
        } => {
            assert!(matches!(
                &elems[0],
                MirExpr::Binary {
                    op: MirBinOp::NatShiftRight(1),
                    ..
                }
            ));
            assert!(matches!(
                &elems[1],
                MirExpr::Binary {
                    op: MirBinOp::NatBitAnd(7),
                    ..
                }
            ));
        }
        other => panic!("expected tuple Return stmt, got {other:?}"),
    }
}

#[test]
fn rejects_provide_with_explicit_unsupported_error() {
    let src = r#"
        effect Yield : LinearOneShot {
            op emit(v: Int) -> ();
        }
        fn use_provide() -> Int {
            provide y : Cap<Yield> {
                perform y.emit(1);
            };
            return 0;
        }
    "#;
    let prog = parse_program(src).expect("parse use_provide");
    let err = lower_program(&prog, &BTreeSet::new()).expect_err("expected Provide error");
    match err {
        MirLowerError::Unsupported {
            func, construct, ..
        } => {
            assert_eq!(func, "use_provide");
            assert!(
                construct.contains("Expr::Provide"),
                "expected construct to mention Expr::Provide, got `{construct}`"
            );
        }
        other => panic!("expected MirLowerError::Unsupported, got {other:?}"),
    }
}

#[test]
fn lowers_struct_lit_update_field_and_field_assign() {
    let src = r#"
        struct Point { x: Int, y: Int }
        fn move_point(p: Point) -> Point {
            let mut q: Point = Point { ..p, x: 10 };
            q.y = q.x + 1;
            return q;
        }
    "#;
    let prog = parse_program(src).expect("parse move_point");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower move_point");
    let stmts = &mir.functions[0].body.stmts;
    assert!(matches!(
        &stmts[0],
        MirStmt::Let {
            name,
            mutable: true,
            ty: super::MirType::Struct(sname),
            value: MirExpr::StructLit {
                name: lit_name,
                base: Some(_),
                ..
            },
        } if name == "q" && sname == "Point" && lit_name == "Point"
    ));
    assert!(matches!(
        &stmts[1],
        MirStmt::FieldAssign {
            target,
            field,
            value: MirExpr::Binary { op: MirBinOp::Add, .. },
        } if target == "q" && field == "y"
    ));
}

#[test]
fn lowers_match_with_guard_and_enum_pattern() {
    let src = r#"
        enum Opt {
            None,
            Some(Int),
        }
        fn get_pos(o: Opt) -> Int {
            return match o {
                Opt::Some(v) if v > 0 => v,
                Opt::Some(_) => 0,
                Opt::None => -1,
            };
        }
    "#;
    let prog = parse_program(src).expect("parse get_pos");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower get_pos");
    match &mir.functions[0].body.stmts[0] {
        MirStmt::Return {
            value: MirExpr::Match { arms, ty, .. },
        } => {
            assert_eq!(arms.len(), 3);
            assert!(arms[0].guard.is_some());
            assert!(arms[1].guard.is_none());
            assert_eq!(*ty, super::MirType::Int(mir.int_width));
        }
        other => panic!("expected Match Return stmt, got {other:?}"),
    }
}

#[test]
fn lowers_p1_aggregate_and_generic_examples() {
    let targets = [
        "clbg_binary_trees_arena.qme",
        "ct_secret_audit.qme",
        "fbip_rbtree.qme",
        "generic_collections.qme",
        "fe25519_mul.qme",
    ];
    for file in targets {
        let mir = lower_example(file)
            .unwrap_or_else(|e| panic!("expected {file} to lower cleanly, got: {e}"));
        assert!(
            !mir.functions.is_empty(),
            "expected at least one lowered function in {file}"
        );
    }

    // Verify exact 8-byte TreeNode layout in clbg_binary_trees_arena.qme.
    let bt_mir = lower_example("clbg_binary_trees_arena.qme").expect("lower binary trees");
    let tree_node = bt_mir
        .struct_def("TreeNode")
        .expect("TreeNode struct def present");
    let layout = tree_node.layout.as_ref().expect("TreeNode layout computed");
    assert_eq!(layout.size, 8);
    assert_eq!(layout.align, 4);
    assert_eq!(layout.field_offsets, vec![0, 4]);
    assert_eq!(layout.tag_offset, None);
    assert!(layout.is_pod_copy);

    // Verify Color (POD) and RBTree (boxed recursive, non-POD) enum layouts.
    let rb_mir = lower_example("fbip_rbtree.qme").expect("lower fbip_rbtree");
    let color_layout = rb_mir
        .enum_def("Color")
        .expect("Color enum")
        .layout
        .as_ref()
        .expect("Color layout");
    assert_eq!(color_layout.size, 1);
    assert_eq!(color_layout.align, 1);
    assert_eq!(color_layout.tag_offset, Some(0));
    assert!(color_layout.is_pod_copy);

    let rbtree_def = rb_mir.enum_def("RBTree").expect("RBTree enum");
    let rbtree_layout = rbtree_def.layout.as_ref().expect("RBTree layout");
    assert_eq!(rbtree_layout.tag_offset, Some(0));
    assert!(!rbtree_layout.is_pod_copy);
    assert!(rbtree_layout.size > 0);
    assert!(
        rbtree_def.variants[1]
            .fields
            .iter()
            .any(|ty| matches!(ty, super::MirType::Boxed(_))),
        "expected recursive RBTree::Node fields to be boxed"
    );

    // Verify generic type_params preserved on lowered functions.
    let gen_mir = lower_example("generic_collections.qme").expect("lower generic_collections");
    let swap = gen_mir
        .functions
        .iter()
        .find(|f| f.name == "swap_pair")
        .expect("swap_pair lowered");
    assert_eq!(swap.type_params, vec!["A".to_string(), "B".to_string()]);
    let unwrap = gen_mir
        .functions
        .iter()
        .find(|f| f.name == "unwrap_or")
        .expect("unwrap_or lowered");
    assert_eq!(unwrap.type_params, vec!["T".to_string()]);
}

#[test]
fn lowers_tuple_field_projection() {
    let src = r#"
        fn swap_sum(p: (Int, Nat)) -> Int {
            let a: Int = p.0;
            let b: Nat = p.1;
            return a + b;
        }
    "#;
    let prog = parse_program(src).expect("parse swap_sum");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower swap_sum");
    let stmts = &mir.functions[0].body.stmts;
    assert!(matches!(
        &stmts[0],
        MirStmt::Let {
            name,
            value: MirExpr::TupleField { index: 0, .. },
            ..
        } if name == "a"
    ));
    assert!(matches!(
        &stmts[1],
        MirStmt::Let {
            name,
            value: MirExpr::TupleField { index: 1, ty: super::MirType::Nat, .. },
            ..
        } if name == "b"
    ));
}

#[test]
fn rejects_oob_or_non_tuple_field_with_explicit_unsupported_error() {
    let oob_src = r#"
        fn bad_idx(p: (Int, Int)) -> Int {
            return p.2;
        }
    "#;
    let prog = parse_program(oob_src).expect("parse bad_idx");
    let err = lower_program(&prog, &BTreeSet::new()).expect_err("expected oob tuple index error");
    assert!(matches!(
        err,
        MirLowerError::Unsupported { ref construct, .. } if construct.contains("out of bounds")
    ));

    let non_tuple_src = r#"
        fn bad_base(x: Int) -> Int {
            return x.foo;
        }
    "#;
    let prog2 = parse_program(non_tuple_src).expect("parse bad_base");
    let err2 = lower_program(&prog2, &BTreeSet::new()).expect_err("expected non-tuple field error");
    assert!(matches!(
        err2,
        MirLowerError::Unsupported { ref construct, .. } if construct.contains("non-Tuple/non-Struct")
    ));
}

#[test]
fn reports_parity_across_all_examples() {
    let mut entries: Vec<_> = fs::read_dir(examples_dir())
        .expect("read examples dir")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("qme"))
        .collect();
    entries.sort();

    let mut lowered = 0usize;
    let mut rejected = 0usize;
    for path in &entries {
        let name = path.file_name().unwrap().to_string_lossy();
        let src = fs::read_to_string(path).expect("read qme file");
        let prog = match parse_program(&src) {
            Ok(p) => p,
            Err(e) => {
                rejected += 1;
                eprintln!("  [parse-err] {name}: {e}");
                continue;
            }
        };
        let report = check_program(&prog);
        match lower_program(&prog, &report.proven_no_overflow) {
            Ok(_) => lowered += 1,
            Err(e) => {
                rejected += 1;
                eprintln!("  [lower-err] {name}: {e}");
            }
        }
    }
    eprintln!(
        "MIR P1 parity across examples/*.qme: {lowered}/{} lowered, {rejected} rejected",
        entries.len()
    );
    assert!(lowered >= 26, "expected at least 26 examples to lower, got {lowered}");
}

#[test]
fn for_loop_unknown_bounds_disables_nat_strength_reduction() {
    let src = r#"
        fn loop_signed(lo: Int, hi: Int) -> Int {
            let mut acc: Int = 0;
            for i in lo..hi {
                acc = acc + (i / 2) + (i % 8);
            }
            return acc;
        }
    "#;
    let prog = parse_program(src).expect("parse loop_signed");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower loop_signed");
    let body = match &mir.functions[0].body.stmts[1] {
        MirStmt::For { body, .. } => body,
        other => panic!("expected For stmt, got {other:?}"),
    };
    let acc_rhs = match &body.stmts[0] {
        MirStmt::Assign { value, .. } => value,
        other => panic!("expected Assign stmt, got {other:?}"),
    };
    // acc + (i / 2) + (i % 8) -> neither div nor rem may be strength-reduced to NatShiftRight / NatBitAnd.
    fn assert_no_nat_strength_reduce(expr: &MirExpr) {
        if let MirExpr::Binary { op, lhs, rhs, .. } = expr {
            assert!(
                !matches!(op, MirBinOp::NatShiftRight(_) | MirBinOp::NatBitAnd(_)),
                "unexpected strength reduction {op:?} on unbounded loop var"
            );
            assert_no_nat_strength_reduce(lhs);
            assert_no_nat_strength_reduce(rhs);
        }
    }
    assert_no_nat_strength_reduce(acc_rhs);
}

#[test]
fn while_condition_is_lowered_before_refinement() {
    let src = r#"
        fn check_while(mut i: Int) -> Int {
            while (i + 1) > 0 && i < 10 {
                i = i + 1;
            }
            return i;
        }
    "#;
    let prog = parse_program(src).expect("parse check_while");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower check_while");
    let cond = match &mir.functions[0].body.stmts[0] {
        MirStmt::While { cond, .. } => cond,
        other => panic!("expected While stmt, got {other:?}"),
    };
    // Extract `i + 1` from `(i + 1) > 0 && i < 10`.
    let lhs_cmp = match cond {
        MirExpr::Binary {
            op: MirBinOp::And,
            lhs,
            ..
        } => lhs.as_ref(),
        other => panic!("expected And cond, got {other:?}"),
    };
    let add_expr = match lhs_cmp {
        MirExpr::Binary {
            op: MirBinOp::Gt,
            lhs,
            ..
        } => lhs.as_ref(),
        other => panic!("expected Gt lhs, got {other:?}"),
    };
    match add_expr {
        MirExpr::Binary {
            op: MirBinOp::Add,
            overflow,
            ..
        } => {
            assert_eq!(
                *overflow,
                Some(MirOverflow::Trap),
                "while condition must not elide overflow using its own refinement"
            );
        }
        other => panic!("expected Add expr, got {other:?}"),
    }
}

#[test]
fn collect_assigned_vars_widens_nested_block_mutations() {
    let src = r#"
        fn mutate_in_nested() -> Int {
            let mut x: Int = 10;
            while x > 0 {
                let d: Int = x / 2;
                let _unused: Int = {
                    x = x - 1;
                    d
                };
            }
            return x / 2;
        }
    "#;
    let prog = parse_program(src).expect("parse mutate_in_nested");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower mutate_in_nested");
    let ret_val = match &mir.functions[0].body.stmts[2] {
        MirStmt::Return { value } => value,
        other => panic!("expected Return stmt, got {other:?}"),
    };
    // Because `x` is assigned inside `let _unused = { x = x - 1; d }`,
    // `x` must be widened after the loop so `x / 2` is NOT strength-reduced.
    match ret_val {
        MirExpr::Binary { op, .. } => {
            assert!(
                !matches!(op, MirBinOp::NatShiftRight(_)),
                "expected x / 2 after nested mutation to stay Div, got {op:?}"
            );
        }
        other => panic!("expected Binary return expr, got {other:?}"),
    }
}

#[test]
fn struct_with_fixed_array_is_not_pod_copy() {
    let src = r#"
        struct WithArr {
            data: Array<U32, 4>,
        }
        fn noop() -> Int {
            return 0;
        }
    "#;
    let prog = parse_program(src).expect("parse WithArr");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower WithArr");
    let def = mir.struct_def("WithArr").expect("WithArr struct def");
    let layout = def.layout.as_ref().expect("WithArr layout");
    assert_eq!(layout.size, 8);
    assert_eq!(layout.align, 8);
    assert!(
        !layout.is_pod_copy,
        "struct containing Array<U32, 4> must have is_pod_copy == false"
    );
}

#[test]
fn lowers_string_vec_and_io_examples() {
    let targets = [
        "hello_world.qme",
        "blood_bgrep.qme",
        "blood_json_parser.qme",
    ];
    for file in targets {
        let mir = lower_example(file)
            .unwrap_or_else(|e| panic!("expected {file} to lower cleanly, got: {e}"));
        assert!(
            !mir.functions.is_empty(),
            "expected at least one lowered function in {file}"
        );
    }

    let hw = lower_example("hello_world.qme").expect("lower hello_world");
    let main_fn = hw
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main present");
    assert!(matches!(
        &main_fn.body.stmts[0],
        MirStmt::Let {
            name,
            ty: super::MirType::String,
            value: MirExpr::Str(s),
            ..
        } if name == "msg" && s == "hello world"
    ));
}

#[test]
fn string_and_vec_have_heap_pointer_layout() {
    let src = r#"
        struct Buf {
            label: String,
            items: Vec<Int>,
        }
        fn noop() -> Int {
            return 0;
        }
    "#;
    let prog = parse_program(src).expect("parse Buf");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower Buf");
    let def = mir.struct_def("Buf").expect("Buf struct def");
    let layout = def.layout.as_ref().expect("Buf layout");
    assert_eq!(layout.size, 16);
    assert_eq!(layout.align, 8);
    assert_eq!(layout.field_offsets, vec![0, 8]);
    assert!(
        !layout.is_pod_copy,
        "struct containing String and Vec<Int> must have is_pod_copy == false"
    );
}

#[test]
fn infers_string_vec_and_io_builtin_return_types() {
    let src = r#"
        fn check_builtins(path: String, s: String) -> Bool ! IO {
            let content: String = read_file(path);
            let ok_write: Bool = write_file(path, content);
            let n: Int = str_len(content);
            let b: Int = str_byte_at(content, 0);
            let sub: String = str_slice(content, 0, n);
            let joined: String = str_concat(sub, s);
            let same: Bool = str_eq(joined, s);
            print_str(joined);
            print_int(b);
            print_float(1.5);
            print_bool(same);
            let v0: Vec<Int> = vec_new();
            let v1: Vec<Int> = vec_push(v0, 42);
            let v2: Vec<Int> = vec_set(v1, 0, 7);
            let _len: Nat = vec_len(v2);
            let _elem: Int = vec_get(v2, 0);
            let (_v3, _popped) = vec_pop(v2);
            return ok_write && same;
        }
    "#;
    let prog = parse_program(src).expect("parse check_builtins");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower check_builtins");
    let func = &mir.functions[0];
    assert_eq!(func.ret_ty, super::MirType::Bool);

    let find_let_val_ty = |name: &str| {
        func.body
            .stmts
            .iter()
            .find_map(|s| match s {
                MirStmt::Let {
                    name: n, value, ..
                } if n == name => Some(value.ty()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing let `{name}`"))
    };

    assert_eq!(find_let_val_ty("content"), super::MirType::String);
    assert_eq!(find_let_val_ty("ok_write"), super::MirType::Bool);
    assert_eq!(find_let_val_ty("n"), super::MirType::Int(mir.int_width));
    assert_eq!(find_let_val_ty("b"), super::MirType::Int(mir.int_width));
    assert_eq!(find_let_val_ty("sub"), super::MirType::String);
    assert_eq!(find_let_val_ty("joined"), super::MirType::String);
    assert_eq!(find_let_val_ty("same"), super::MirType::Bool);
    let vec_int = super::MirType::Vec(Box::new(super::MirType::Int(mir.int_width)));
    assert_eq!(find_let_val_ty("v0"), vec_int);
    assert_eq!(find_let_val_ty("v1"), vec_int);
    assert_eq!(find_let_val_ty("v2"), vec_int);
    assert_eq!(find_let_val_ty("_len"), super::MirType::Nat);
    assert_eq!(find_let_val_ty("_elem"), super::MirType::Int(mir.int_width));
}

#[test]
fn vec_len_is_nat_print_bool_is_unit_and_non_vec_errors() {
    let src = r#"
        fn check_types(flag: Bool) -> Unit ! IO {
            let pb: Unit = print_bool(flag);
            let v: Vec<Int> = vec_new();
            let _n: Nat = vec_len(v);
            return pb;
        }
    "#;
    let prog = parse_program(src).expect("parse check_types");
    let mir = lower_program(&prog, &BTreeSet::new()).expect("lower check_types");
    let func = &mir.functions[0];
    let find_let_val_ty = |name: &str| {
        func.body
            .stmts
            .iter()
            .find_map(|s| match s {
                MirStmt::Let {
                    name: n, value, ..
                } if n == name => Some(value.ty()),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing let `{name}`"))
    };
    assert_eq!(find_let_val_ty("pb"), super::MirType::Unit);
    assert_eq!(find_let_val_ty("_n"), super::MirType::Nat);

    for bad_call in [
        "vec_push(1, 2)",
        "vec_set(1, 0, 2)",
        "vec_pop(1)",
        "vec_get(1, 0)",
    ] {
        let bad_src = format!(
            "fn bad() -> Int {{\n    let _x = {bad_call};\n    return 0;\n}}\n"
        );
        let bad_prog = parse_program(&bad_src).expect("parse bad_src");
        let err = lower_program(&bad_prog, &BTreeSet::new())
            .expect_err(&format!("expected {bad_call} to reject non-Vec argument"));
        assert!(
            matches!(err, MirLowerError::Unsupported { .. }),
            "expected MirLowerError::Unsupported for {bad_call}, got {err:?}"
        );
    }
}
