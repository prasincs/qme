//! Core-QME Gate 1 Pure-Rust Soundness Property Fuzzing Suite (`proptest` + `bolero`).
//!
//! Targets all 7 required properties in `benchmarks/frozen/benchmark_targets.toml` `[gate1_fuzz]`
//! plus Verified Semantic Zoom composition & anti-laundering invariants:
//! 1. `progress`
//! 2. `preservation`
//! 3. `qtt_zero_non_promotability`
//! 4. `mode_integrity_unique_once_local`
//! 5. `control_flow_linearity_multishot_abortive`
//! 6. `cbpv_fire_triangle_safety`
//! 7. `grade0_obs0_erasure_equivalence`
//! 8. `semantic_zoom_badge_and_anti_laundering`

#![forbid(unsafe_code)]

use proptest::prelude::*;
use qme_core::cbpv::{
    CoreExpr, RuntimeVal, TermKind, Universe, check_dependent_index, check_prop0_value,
    check_universe_flow, contains_grade0_nodes, erase_grade0, eval_pure,
};
use qme_core::effects::{
    ControlFlowLinearity, EffectLabel, EffectRow, LiveBinding, check_continuation_capture,
    check_defer_cleanup_effects,
};
use qme_core::lang::ast::{Block, Expr, FnDecl, Stmt};
use qme_core::lang::{
    EvalValue, check_program, check_source, erase_fn_grade0, eval_zero_arg_in_program,
    parse_program,
};
use qme_core::modes::{
    Linearity, Locality, Mode, Uniqueness, check_closure_capture, check_duplication,
    check_grade_mode_coupling, check_in_place_mutation, check_mode_weakening, check_region_escape,
};
use qme_core::qtt::Grade;
use qme_core::zoom::{
    EffectBoundary, LivenessBadge, ModeBoundary, ZoomEdge, ZoomError, compose_badges,
    verify_zoom_chain, verify_zoom_edge,
};
use std::collections::{BTreeMap, BTreeSet};

/// Builds a `ProptestConfig` with a high default case count while still honoring `PROPTEST_CASES`.
fn gate1_config(default_cases: u32) -> ProptestConfig {
    let cases = std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse::<u32>().ok())
        .filter(|&n| n > 0)
        .unwrap_or(default_cases);
    ProptestConfig {
        cases,
        failure_persistence: None,
        ..ProptestConfig::default()
    }
}

// ============================================================================
// Shared Proptest Strategies for Core-QME Algebras
// ============================================================================

fn arb_grade() -> impl Strategy<Value = Grade> {
    prop_oneof![
        Just(Grade::Zero),
        Just(Grade::One),
        Just(Grade::Aff),
        Just(Grade::Rel),
        Just(Grade::Omega),
    ]
}

fn arb_uniqueness() -> impl Strategy<Value = Uniqueness> {
    prop_oneof![Just(Uniqueness::Unique), Just(Uniqueness::Aliased)]
}

fn arb_linearity() -> impl Strategy<Value = Linearity> {
    prop_oneof![Just(Linearity::Many), Just(Linearity::Once)]
}

fn arb_locality() -> impl Strategy<Value = Locality> {
    prop_oneof![Just(Locality::Global), Just(Locality::Local)]
}

fn arb_mode() -> impl Strategy<Value = Mode> {
    (arb_uniqueness(), arb_linearity(), arb_locality()).prop_map(|(u, l, r)| Mode::new(u, l, r))
}

fn arb_cfl() -> impl Strategy<Value = ControlFlowLinearity> {
    prop_oneof![
        Just(ControlFlowLinearity::LinearOneShot),
        Just(ControlFlowLinearity::AbortiveOneShot),
        Just(ControlFlowLinearity::Multishot),
    ]
}

fn arb_universe() -> impl Strategy<Value = Universe> {
    prop_oneof![
        Just(Universe::Exec),
        Just(Universe::Prop0),
        Just(Universe::Obs0),
    ]
}

fn arb_term_kind() -> impl Strategy<Value = TermKind> {
    prop_oneof![
        Just(TermKind::PureValue),
        Just(TermKind::EffectfulComp),
        Just(TermKind::ObsView),
    ]
}

fn arb_badge() -> impl Strategy<Value = LivenessBadge> {
    prop_oneof![
        Just(LivenessBadge::Ti),
        Just(LivenessBadge::Ts),
        Just(LivenessBadge::Live),
    ]
}

fn grade_from_u8(b: u8) -> Grade {
    Grade::ALL[(b as usize) % Grade::ALL.len()]
}

fn mode_from_u8(b: u8) -> Mode {
    let u = if b & 1 == 0 {
        Uniqueness::Unique
    } else {
        Uniqueness::Aliased
    };
    let l = if b & 2 == 0 {
        Linearity::Many
    } else {
        Linearity::Once
    };
    let r = if b & 4 == 0 {
        Locality::Global
    } else {
        Locality::Local
    };
    Mode::new(u, l, r)
}

fn cfl_from_u8(b: u8) -> ControlFlowLinearity {
    match b % 3 {
        0 => ControlFlowLinearity::LinearOneShot,
        1 => ControlFlowLinearity::AbortiveOneShot,
        _ => ControlFlowLinearity::Multishot,
    }
}

fn badge_from_u8(b: u8) -> LivenessBadge {
    match b % 3 {
        0 => LivenessBadge::Ti,
        1 => LivenessBadge::Ts,
        _ => LivenessBadge::Live,
    }
}

fn grade_surface(g: Grade) -> &'static str {
    match g {
        Grade::Zero => "0",
        Grade::One => "1",
        Grade::Aff => "Aff",
        Grade::Rel => "Rel",
        Grade::Omega => "omega",
    }
}

fn mode_surface(m: Mode) -> String {
    let mut parts = Vec::new();
    if m.uniqueness == Uniqueness::Unique {
        parts.push("unique");
    }
    if m.linearity == Linearity::Once {
        parts.push("once");
    }
    if m.locality == Locality::Local {
        parts.push("local");
    }
    parts.join(" ")
}

fn format_param_type(g: Grade, m: Mode, base: &str) -> String {
    let ms = mode_surface(m);
    if ms.is_empty() {
        format!("{} {base}", grade_surface(g))
    } else {
        format!("{} {ms} {base}", grade_surface(g))
    }
}

// ============================================================================
// 1 & 2. Progress & Preservation (Small-Step CBPV Semantics + .qme Programs)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CoreTy {
    Unit,
    Int,
    Bool,
}

#[derive(Debug, Clone)]
struct TypedBinding {
    ty: CoreTy,
    grade: Grade,
    mode: Mode,
    universe: Universe,
}

fn is_core_value(expr: &CoreExpr) -> bool {
    matches!(expr, CoreExpr::Unit | CoreExpr::Int(_) | CoreExpr::Bool(_))
}

fn runtime_val_ty(val: &RuntimeVal) -> CoreTy {
    match val {
        RuntimeVal::Unit => CoreTy::Unit,
        RuntimeVal::Int(_) => CoreTy::Int,
        RuntimeVal::Bool(_) => CoreTy::Bool,
    }
}

/// Checks typing, QTT sub-usaging (`demand <= supply`), OxCaml mode coupling, and universe flow
/// (`Exec <= Prop_0 < Obs_0`) for `CoreExpr`, returning `(CoreTy, Mode, Universe)` plus runtime use counts.
fn typecheck_core_expr(
    expr: &CoreExpr,
    ctx: &BTreeMap<String, TypedBinding>,
    ctx_universe: Universe,
) -> Result<(CoreTy, Mode, Universe, BTreeMap<String, usize>), String> {
    match expr {
        CoreExpr::Unit => Ok((CoreTy::Unit, Mode::global_shared(), Universe::Exec, BTreeMap::new())),
        CoreExpr::Int(_) => Ok((CoreTy::Int, Mode::global_shared(), Universe::Exec, BTreeMap::new())),
        CoreExpr::Bool(_) => Ok((CoreTy::Bool, Mode::global_shared(), Universe::Exec, BTreeMap::new())),
        CoreExpr::Var(name) => {
            let b = ctx
                .get(name)
                .ok_or_else(|| format!("unbound variable `{name}`"))?;
            check_universe_flow(b.universe, ctx_universe, name).map_err(|e| e.to_string())?;
            let mut uses = BTreeMap::new();
            if ctx_universe == Universe::Exec {
                if !Grade::sub_usage_allows(b.grade, Grade::One) {
                    return Err(format!(
                        "grade `{}` of `{name}` cannot satisfy runtime demand `1`",
                        b.grade
                    ));
                }
                uses.insert(name.clone(), 1);
            }
            Ok((b.ty, b.mode, b.universe, uses))
        }
        CoreExpr::Add(a, b) => {
            let (ta, _, ua, mut uses_a) = typecheck_core_expr(a, ctx, ctx_universe)?;
            let (tb, _, ub, uses_b) = typecheck_core_expr(b, ctx, ctx_universe)?;
            if ta != CoreTy::Int || tb != CoreTy::Int {
                return Err(format!("Add expects (Int, Int), got ({ta:?}, {tb:?})"));
            }
            check_universe_flow(ua, ctx_universe, "add lhs").map_err(|e| e.to_string())?;
            check_universe_flow(ub, ctx_universe, "add rhs").map_err(|e| e.to_string())?;
            for (k, v) in uses_b {
                *uses_a.entry(k).or_insert(0) += v;
            }
            Ok((CoreTy::Int, Mode::global_shared(), Universe::Exec, uses_a))
        }
        CoreExpr::ObsView { inspected, .. } => {
            // Obs_0 may read Exec/Prop_0/Obs_0 bindings at grade 0 without runtime consumption.
            let _ = typecheck_core_expr(inspected, ctx, Universe::Obs0)?;
            Ok((CoreTy::Unit, Mode::global_shared(), Universe::Obs0, BTreeMap::new()))
        }
        CoreExpr::PropWitness { .. } => {
            Ok((CoreTy::Unit, Mode::global_shared(), Universe::Prop0, BTreeMap::new()))
        }
        CoreExpr::Seq(first, second) => {
            let (_, _, _, mut u1) = typecheck_core_expr(first, ctx, ctx_universe)?;
            let (t2, m2, uni2, u2) = typecheck_core_expr(second, ctx, ctx_universe)?;
            for (k, v) in u2 {
                *u1.entry(k).or_insert(0) += v;
            }
            Ok((t2, m2, uni2, u1))
        }
        CoreExpr::Let {
            name,
            grade,
            universe,
            rhs,
            body,
        } => {
            let rhs_target_u = if grade.is_erased() && *universe == Universe::Exec {
                Universe::Prop0
            } else {
                *universe
            };
            let (rhs_ty, rhs_mode, rhs_u, mut u_rhs) = typecheck_core_expr(rhs, ctx, rhs_target_u)?;
            check_universe_flow(rhs_u, rhs_target_u, name).map_err(|e| e.to_string())?;
            let binding_mode = if *grade == Grade::One {
                Mode::linear_handle()
            } else {
                rhs_mode
            };
            check_grade_mode_coupling(name, *grade, binding_mode).map_err(|e| e.to_string())?;

            let mut inner_ctx = ctx.clone();
            inner_ctx.insert(
                name.clone(),
                TypedBinding {
                    ty: rhs_ty,
                    grade: *grade,
                    mode: binding_mode,
                    universe: *universe,
                },
            );
            let (body_ty, body_mode, body_u, mut u_body) =
                typecheck_core_expr(body, &inner_ctx, ctx_universe)?;
            let count = u_body.remove(name).unwrap_or(0);
            let demand = match count {
                0 => Grade::Zero,
                1 => Grade::One,
                _ => Grade::Rel,
            };
            if *universe == Universe::Exec {
                if !Grade::sub_usage_allows(*grade, demand) {
                    return Err(format!(
                        "let `{name}` supplies grade `{grade}` but body demands `{demand}` ({count} uses)"
                    ));
                }
            } else if count > 0 {
                return Err(format!(
                    "non-Exec binding `{name}` ({universe}) used {count} times at runtime"
                ));
            }
            if !grade.is_erased() && *universe == Universe::Exec {
                for (k, v) in u_body {
                    *u_rhs.entry(k).or_insert(0) += v;
                }
                Ok((body_ty, body_mode, body_u, u_rhs))
            } else {
                Ok((body_ty, body_mode, body_u, u_body))
            }
        }
    }
}

/// Capture-avoiding substitution of a closed pure value `val` for `var` in `expr`.
fn subst_core_expr(expr: &CoreExpr, var: &str, val: &CoreExpr) -> CoreExpr {
    match expr {
        CoreExpr::Unit => CoreExpr::Unit,
        CoreExpr::Int(n) => CoreExpr::Int(*n),
        CoreExpr::Bool(b) => CoreExpr::Bool(*b),
        CoreExpr::Var(name) => {
            if name == var {
                val.clone()
            } else {
                CoreExpr::Var(name.clone())
            }
        }
        CoreExpr::Add(a, b) => CoreExpr::Add(
            Box::new(subst_core_expr(a, var, val)),
            Box::new(subst_core_expr(b, var, val)),
        ),
        CoreExpr::Seq(a, b) => CoreExpr::Seq(
            Box::new(subst_core_expr(a, var, val)),
            Box::new(subst_core_expr(b, var, val)),
        ),
        CoreExpr::ObsView { label, inspected } => CoreExpr::ObsView {
            label: label.clone(),
            inspected: Box::new(subst_core_expr(inspected, var, val)),
        },
        CoreExpr::PropWitness { prop } => CoreExpr::PropWitness { prop: prop.clone() },
        CoreExpr::Let {
            name,
            grade,
            universe,
            rhs,
            body,
        } => {
            let new_rhs = subst_core_expr(rhs, var, val);
            let new_body = if name == var {
                (**body).clone()
            } else {
                subst_core_expr(body, var, val)
            };
            CoreExpr::Let {
                name: name.clone(),
                grade: *grade,
                universe: *universe,
                rhs: Box::new(new_rhs),
                body: Box::new(new_body),
            }
        }
    }
}

/// Small-step CBPV operational semantics for closed `CoreExpr`.
fn step_core_expr(expr: &CoreExpr) -> Result<Option<CoreExpr>, String> {
    match expr {
        CoreExpr::Unit | CoreExpr::Int(_) | CoreExpr::Bool(_) => Ok(None),
        CoreExpr::Var(name) => Err(format!("stuck on free variable `{name}`")),
        CoreExpr::ObsView { .. } | CoreExpr::PropWitness { .. } => Ok(Some(CoreExpr::Unit)),
        CoreExpr::Add(a, b) => {
            if !is_core_value(a) {
                let a_next = step_core_expr(a)?.ok_or("Add lhs non-value failed to step")?;
                return Ok(Some(CoreExpr::Add(Box::new(a_next), b.clone())));
            }
            if !is_core_value(b) {
                let b_next = step_core_expr(b)?.ok_or("Add rhs non-value failed to step")?;
                return Ok(Some(CoreExpr::Add(a.clone(), Box::new(b_next))));
            }
            match (a.as_ref(), b.as_ref()) {
                (CoreExpr::Int(x), CoreExpr::Int(y)) => x
                    .checked_add(*y)
                    .map(|sum| Some(CoreExpr::Int(sum)))
                    .ok_or_else(|| "integer overflow in Add".to_string()),
                (l, r) => Err(format!("stuck on ill-typed Add({l:?}, {r:?})")),
            }
        }
        CoreExpr::Seq(first, second) => {
            if !is_core_value(first) {
                let f_next = step_core_expr(first)?.ok_or("Seq first non-value failed to step")?;
                Ok(Some(CoreExpr::Seq(Box::new(f_next), second.clone())))
            } else {
                Ok(Some((**second).clone()))
            }
        }
        CoreExpr::Let {
            name,
            grade,
            universe,
            rhs,
            body,
        } => {
            // Grade-0 / Prop_0 / Obs_0 bindings erase without evaluating rhs at runtime.
            if grade.is_erased() || *universe != Universe::Exec {
                Ok(Some((**body).clone()))
            } else if !is_core_value(rhs) {
                let r_next = step_core_expr(rhs)?.ok_or("Let rhs non-value failed to step")?;
                Ok(Some(CoreExpr::Let {
                    name: name.clone(),
                    grade: *grade,
                    universe: *universe,
                    rhs: Box::new(r_next),
                    body: body.clone(),
                }))
            } else {
                Ok(Some(subst_core_expr(body, name, rhs)))
            }
        }
    }
}

/// Generates a well-typed closed `CoreExpr` of the requested `CoreTy`, exercising all 5 QTT grades,
/// `ObsView`, `PropWitness`, `Let`, `Seq`, and `Add` while keeping integers overflow-free.
fn gen_well_typed_core_expr(target_ty: CoreTy, depth: u32, next_id: usize) -> BoxedStrategy<CoreExpr> {
    let base_leaf: BoxedStrategy<CoreExpr> = match target_ty {
        CoreTy::Unit => prop_oneof![
            Just(CoreExpr::Unit),
            Just(CoreExpr::PropWitness {
                prop: "true == true".to_string(),
            }),
        ]
        .boxed(),
        CoreTy::Int => (-500_i64..=500_i64).prop_map(CoreExpr::Int).boxed(),
        CoreTy::Bool => any::<bool>().prop_map(CoreExpr::Bool).boxed(),
    };

    if depth == 0 {
        return base_leaf;
    }

    let var_name = format!("v{next_id}");
    let mut branches: Vec<BoxedStrategy<CoreExpr>> = vec![base_leaf];

    // Seq(ObsView / PropWitness / Unit, body)
    let seq_obs = (
        (-100_i64..=100_i64),
        gen_well_typed_core_expr(target_ty, depth - 1, next_id + 1),
    )
        .prop_map(|(n, body)| {
            CoreExpr::Seq(
                Box::new(CoreExpr::ObsView {
                    label: "probe".to_string(),
                    inspected: Box::new(CoreExpr::Int(n)),
                }),
                Box::new(body),
            )
        })
        .boxed();
    branches.push(seq_obs);

    let seq_prop = gen_well_typed_core_expr(target_ty, depth - 1, next_id + 1)
        .prop_map(|body| {
            CoreExpr::Seq(
                Box::new(CoreExpr::PropWitness {
                    prop: "n >= 0".to_string(),
                }),
                Box::new(body),
            )
        })
        .boxed();
    branches.push(seq_prop);

    // Erased grade-0 / Obs_0 / Prop_0 Let binding (never used in Exec body)
    let v_erased = var_name.clone();
    let let_erased = (
        prop_oneof![
            Just((Grade::Zero, Universe::Prop0)),
            Just((Grade::Zero, Universe::Obs0)),
            Just((Grade::Zero, Universe::Exec)),
        ],
        gen_well_typed_core_expr(target_ty, depth - 1, next_id + 1),
    )
        .prop_map(move |((g, u), body)| {
            let rhs = match u {
                Universe::Obs0 => CoreExpr::ObsView {
                    label: "diag".to_string(),
                    inspected: Box::new(CoreExpr::Int(7)),
                },
                Universe::Prop0 => CoreExpr::PropWitness {
                    prop: "x == x".to_string(),
                },
                Universe::Exec => CoreExpr::Int(99),
            };
            CoreExpr::Let {
                name: v_erased.clone(),
                grade: g,
                universe: u,
                rhs: Box::new(rhs),
                body: Box::new(body),
            }
        })
        .boxed();
    branches.push(let_erased);

    if target_ty == CoreTy::Int {
        // Add(e1, e2)
        let add_strat = (
            gen_well_typed_core_expr(CoreTy::Int, depth - 1, next_id + 1),
            gen_well_typed_core_expr(CoreTy::Int, depth - 1, next_id + 10),
        )
            .prop_map(|(a, b)| CoreExpr::Add(Box::new(a), Box::new(b)))
            .boxed();
        branches.push(add_strat);

        // Runtime Let with exact QTT grade compliance:
        // - Grade::One: used strictly once
        // - Grade::Aff: used 0 or 1 times
        // - Grade::Rel: used 2 times
        // - Grade::Omega: used 0, 1, or 2 times
        let v_rt = var_name;
        let let_rt = (
            prop_oneof![
                Just((Grade::One, 1usize)),
                Just((Grade::Aff, 0usize)),
                Just((Grade::Aff, 1usize)),
                Just((Grade::Rel, 2usize)),
                Just((Grade::Omega, 0usize)),
                Just((Grade::Omega, 1usize)),
                Just((Grade::Omega, 2usize)),
            ],
            gen_well_typed_core_expr(CoreTy::Int, depth - 1, next_id + 1),
            gen_well_typed_core_expr(CoreTy::Int, depth - 1, next_id + 10),
        )
            .prop_map(move |((grade, uses), rhs, extra)| {
                let body = match uses {
                    0 => extra,
                    1 => CoreExpr::Add(Box::new(CoreExpr::Var(v_rt.clone())), Box::new(extra)),
                    _ => CoreExpr::Add(
                        Box::new(CoreExpr::Add(
                            Box::new(CoreExpr::Var(v_rt.clone())),
                            Box::new(CoreExpr::Var(v_rt.clone())),
                        )),
                        Box::new(extra),
                    ),
                };
                CoreExpr::Let {
                    name: v_rt.clone(),
                    grade,
                    universe: Universe::Exec,
                    rhs: Box::new(rhs),
                    body: Box::new(body),
                }
            })
            .boxed();
        branches.push(let_rt);
    }

    proptest::strategy::Union::new(branches).boxed()
}

fn core_expr_to_runtime_val(expr: &CoreExpr) -> Option<RuntimeVal> {
    match expr {
        CoreExpr::Unit => Some(RuntimeVal::Unit),
        CoreExpr::Int(n) => Some(RuntimeVal::Int(*n)),
        CoreExpr::Bool(b) => Some(RuntimeVal::Bool(*b)),
        _ => None,
    }
}

fn verify_progress_and_preservation(expr: &CoreExpr) {
    let empty_ctx = BTreeMap::new();
    let (init_ty, init_mode, init_uni, _) = typecheck_core_expr(expr, &empty_ctx, Universe::Exec)
        .expect("generated closed CoreExpr must be well-typed");

    let mut cur = expr.clone();
    let mut steps = 0usize;
    while !is_core_value(&cur) {
        // PROGRESS: every well-typed closed non-value takes a valid step without getting stuck.
        let next = step_core_expr(&cur)
            .expect("well-typed closed CoreExpr must not get stuck")
            .expect("non-value CoreExpr must take a step");

        // PRESERVATION: step preserves type, QTT validity, mode submoding, and universe flow.
        let (next_ty, next_mode, next_uni, _) =
            typecheck_core_expr(&next, &empty_ctx, Universe::Exec)
                .expect("stepped CoreExpr must remain well-typed (Preservation)");
        assert_eq!(next_ty, init_ty, "Preservation violated: type changed after step");
        assert!(
            next_mode.can_weaken(init_mode) || init_mode.can_weaken(next_mode),
            "Preservation violated: incompatible mode transition {init_mode} -> {next_mode}"
        );
        assert!(
            check_universe_flow(next_uni, init_uni, "preservation step").is_ok(),
            "Preservation violated: universe escalated {init_uni} -> {next_uni}"
        );

        cur = next;
        steps += 1;
        assert!(steps <= 10_000, "pure CoreExpr failed to terminate within fuel");
    }

    // Small-step normal form must agree with big-step `eval_pure` AND `erase_grade0`.
    let small_val = core_expr_to_runtime_val(&cur).expect("normal form is a value");
    assert_eq!(runtime_val_ty(&small_val), init_ty);
    let big_val = eval_pure(expr).expect("big-step eval_pure must succeed");
    let erased = erase_grade0(expr);
    assert!(!contains_grade0_nodes(&erased));
    let erased_val = eval_pure(&erased).expect("eval_pure on erased must succeed");
    assert_eq!(small_val, big_val);
    assert_eq!(big_val, erased_val);
}

proptest! {
    #![proptest_config(gate1_config(512))]

    #[test]
    fn prop_progress_and_preservation_core_cbpv(
        expr in prop_oneof![
            gen_well_typed_core_expr(CoreTy::Int, 3, 0),
            gen_well_typed_core_expr(CoreTy::Bool, 3, 0),
            gen_well_typed_core_expr(CoreTy::Unit, 3, 0),
        ]
    ) {
        verify_progress_and_preservation(&expr);
    }
}

#[test]
fn bolero_progress_and_preservation_core_cbpv() {
    bolero::check!().with_type::<(u8, i8, i8, i8, u8)>().for_each(
        |&(shape, a, b, c, grade_sel)| {
            let x = i64::from(a);
            let y = i64::from(b);
            let z = i64::from(c);
            let g = match grade_sel % 4 {
                0 => Grade::One,
                1 => Grade::Aff,
                2 => Grade::Rel,
                _ => Grade::Omega,
            };
            let body = match g {
                Grade::One => CoreExpr::Add(Box::new(CoreExpr::Var("x".into())), Box::new(CoreExpr::Int(z))),
                Grade::Aff => {
                    if shape & 1 == 0 {
                        CoreExpr::Int(z)
                    } else {
                        CoreExpr::Add(Box::new(CoreExpr::Var("x".into())), Box::new(CoreExpr::Int(z)))
                    }
                }
                Grade::Rel | Grade::Omega => CoreExpr::Add(
                    Box::new(CoreExpr::Var("x".into())),
                    Box::new(CoreExpr::Add(
                        Box::new(CoreExpr::Var("x".into())),
                        Box::new(CoreExpr::Int(z)),
                    )),
                ),
                Grade::Zero => unreachable!(),
            };
            let expr = CoreExpr::Let {
                name: "ghost".into(),
                grade: Grade::Zero,
                universe: Universe::Obs0,
                rhs: Box::new(CoreExpr::ObsView {
                    label: "bolero_probe".into(),
                    inspected: Box::new(CoreExpr::Int(x)),
                }),
                body: Box::new(CoreExpr::Let {
                    name: "x".into(),
                    grade: g,
                    universe: Universe::Exec,
                    rhs: Box::new(CoreExpr::Add(Box::new(CoreExpr::Int(x)), Box::new(CoreExpr::Int(y)))),
                    body: Box::new(body),
                }),
            };
            verify_progress_and_preservation(&expr);
        },
    );
}

// ============================================================================
// 3. QTT 5-Point Semiring & Non-Promotability of Grade `0`
// ============================================================================

fn grade_contains_nat(g: Grade, n: usize) -> bool {
    match g {
        Grade::Zero => n == 0,
        Grade::One => n == 1,
        Grade::Aff => n <= 1,
        Grade::Rel => n >= 1,
        Grade::Omega => true,
    }
}

#[test]
fn exhaustive_qtt_zero_non_promotability_and_monotonicity() {
    for &a in &Grade::ALL {
        // Non-promotability of 0: g != 0 => !(g <= 0)
        if a != Grade::Zero {
            assert!(
                !Grade::sub_usage_allows(Grade::Zero, a),
                "0 supply must NEVER promote to runtime demand {a}"
            );
            assert!(a.is_runtime() && !a.is_erased());
        } else {
            assert!(Grade::sub_usage_allows(Grade::Zero, Grade::Zero));
            assert!(a.is_erased() && !a.is_runtime());
        }

        // Dropping allowed iff 0 <= supply (i.e. supply in {0, Aff, omega})
        assert_eq!(
            Grade::sub_usage_allows(a, Grade::Zero),
            matches!(a, Grade::Zero | Grade::Aff | Grade::Omega)
        );

        // Annihilation & additive/multiplicative identity
        assert_eq!(a.add(Grade::Zero), a);
        assert_eq!(Grade::Zero.add(a), a);
        assert_eq!(a.mul(Grade::One), a);
        assert_eq!(Grade::One.mul(a), a);
        assert_eq!(a.mul(Grade::Zero), Grade::Zero);
        assert_eq!(Grade::Zero.mul(a), Grade::Zero);

        for &b in &Grade::ALL {
            // Exact interval-subset correspondence for sub-usaging
            let subset = (0..=6usize).all(|n| !grade_contains_nat(b, n) || grade_contains_nat(a, n));
            assert_eq!(
                Grade::sub_usage_allows(a, b),
                subset,
                "sub_usage_allows({a}, {b}) disagreed with interval subset"
            );

            // Commutativity
            assert_eq!(a.add(b), b.add(a));
            assert_eq!(a.mul(b), b.mul(a));

            // Antisymmetry
            if Grade::sub_usage_allows(a, b) && Grade::sub_usage_allows(b, a) {
                assert_eq!(a, b);
            }

            // Monotonicity of + and * with respect to sub-usaging
            for &c in &Grade::ALL {
                // Associativity & distributivity
                assert_eq!(a.add(b).add(c), a.add(b.add(c)));
                assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
                assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
                assert_eq!(a.add(b).mul(c), a.mul(c).add(b.mul(c)));

                // Transitivity
                if Grade::sub_usage_allows(b, a) && Grade::sub_usage_allows(c, b) {
                    assert!(Grade::sub_usage_allows(c, a));
                }

                for &d in &Grade::ALL {
                    if Grade::sub_usage_allows(b, a) && Grade::sub_usage_allows(d, c) {
                        assert!(
                            Grade::sub_usage_allows(b.add(d), a.add(c)),
                            "addition monotonicity failed: ({a}+{c}) <= ({b}+{d})"
                        );
                        assert!(
                            Grade::sub_usage_allows(b.mul(d), a.mul(c)),
                            "multiplication monotonicity failed: ({a}*{c}) <= ({b}*{d})"
                        );
                    }
                }
            }
        }
    }
}

proptest! {
    #![proptest_config(gate1_config(1024))]

    #[test]
    fn prop_qtt_zero_non_promotability_semiring_and_intervals(
        a in arb_grade(),
        b in arb_grade(),
        c in arb_grade(),
        n in 0usize..=12,
        m in 0usize..=12,
    ) {
        // Semiring axioms
        prop_assert_eq!(a.add(b), b.add(a));
        prop_assert_eq!(a.mul(b), b.mul(a));
        prop_assert_eq!(a.add(b).add(c), a.add(b.add(c)));
        prop_assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
        prop_assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
        prop_assert_eq!(Grade::Zero.mul(a), Grade::Zero);

        // Non-promotability of Grade::Zero
        if a != Grade::Zero {
            prop_assert!(!Grade::sub_usage_allows(Grade::Zero, a));
        }

        // Exact interval soundness over N
        if grade_contains_nat(a, n) && grade_contains_nat(b, m) {
            prop_assert!(grade_contains_nat(a.add(b), n + m));
            prop_assert!(grade_contains_nat(a.mul(b), n * m));
        }
    }

    #[test]
    fn prop_qtt_zero_leak_rejected_in_qme_surface(
        use_site in 0u8..8,
        lit in -100i64..=100,
    ) {
        let body = match use_site {
            0 => "return g;".to_string(),
            1 => format!("return g + {lit};"),
            2 => format!("let y: Int = g + {lit}; return y;"),
            3 => "if g > 0 { return 1; } else { return 0; }".to_string(),
            4 => "let z: Int = id(g); return z;".to_string(),
            5 => "return (g, 1);".to_string(),
            6 => "return g.len();".to_string(),
            _ => "return g.0;".to_string(),
        };
        let src = format!(
            "fn id(x: Int) -> Int {{ return x; }}\n\
             fn leak_zero(g: 0 Int) -> Int {{\n  {body}\n}}"
        );
        let report = check_source(&src);
        prop_assert!(
            report.diagnostics.iter().any(|d| d.code == "E-QTT-ZeroLeak"),
            "expected E-QTT-ZeroLeak for use_site={use_site}, src:\n{src}\ndiagnostics: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn bolero_qtt_zero_non_promotability() {
    bolero::check!().with_type::<(u8, u8, u8, u8)>().for_each(|&(a, b, c, d)| {
        let ga = grade_from_u8(a);
        let gb = grade_from_u8(b);
        let gc = grade_from_u8(c);
        let gd = grade_from_u8(d);

        if ga != Grade::Zero {
            assert!(!Grade::sub_usage_allows(Grade::Zero, ga));
        }
        assert_eq!(ga.mul(gb.add(gc)), ga.mul(gb).add(ga.mul(gc)));
        if Grade::sub_usage_allows(gb, ga) && Grade::sub_usage_allows(gd, gc) {
            assert!(Grade::sub_usage_allows(gb.add(gd), ga.add(gc)));
            assert!(Grade::sub_usage_allows(gb.mul(gd), ga.mul(gc)));
        }
    });
}

// ============================================================================
// 4. OxCaml 3-Axis Mode Integrity (`unique`/`once`/`local`) & Skew-Semiring Capture
// ============================================================================

proptest! {
    #![proptest_config(gate1_config(1024))]

    #[test]
    fn prop_mode_integrity_unique_once_local_lattice_laws(
        a in arb_mode(),
        b in arb_mode(),
        c in arb_mode(),
        target_loc in arb_locality(),
        grade in arb_grade(),
    ) {
        // Reflexivity & lattice identities
        prop_assert!(a.can_weaken(a));
        prop_assert_eq!(a.join(a), a);
        prop_assert_eq!(a.meet(a), a);

        // Commutativity & associativity
        prop_assert_eq!(a.join(b), b.join(a));
        prop_assert_eq!(a.meet(b), b.meet(a));
        prop_assert_eq!(a.join(b).join(c), a.join(b.join(c)));
        prop_assert_eq!(a.meet(b).meet(c), a.meet(b.meet(c)));

        // Absorption
        prop_assert_eq!(a.join(a.meet(b)), a);
        prop_assert_eq!(a.meet(a.join(b)), a);

        // Order consistency: a <= b  <=>  a ⊔ b == b  <=>  a ⊓ b == a
        let le = a.can_weaken(b);
        prop_assert_eq!(le, a.join(b) == b);
        prop_assert_eq!(le, a.meet(b) == a);
        prop_assert_eq!(check_mode_weakening("x", a, b).is_ok(), le);

        // Antisymmetry & transitivity
        if a.can_weaken(b) && b.can_weaken(a) {
            prop_assert_eq!(a, b);
        }
        if a.can_weaken(b) && b.can_weaken(c) {
            prop_assert!(a.can_weaken(c));
        }

        // Axis-specific operations
        prop_assert_eq!(check_in_place_mutation("x", a).is_ok(), a.uniqueness == Uniqueness::Unique);
        prop_assert_eq!(check_duplication("x", a).is_ok(), a.linearity == Linearity::Many);
        prop_assert_eq!(
            check_region_escape("x", a, target_loc, "ctx").is_ok(),
            !(a.locality == Locality::Local && target_loc == Locality::Global)
        );
        prop_assert_eq!(
            check_grade_mode_coupling("x", grade, a).is_ok(),
            !(a.linearity == Linearity::Once && matches!(grade, Grade::Rel | Grade::Omega))
        );
    }

    #[test]
    fn prop_mode_integrity_closure_capture_exact_characterization(
        closure_mode in arb_mode(),
        captures in prop::collection::vec((arb_grade(), arb_mode()), 0..=8),
    ) {
        let named: Vec<(String, Grade, Mode)> = captures
            .iter()
            .enumerate()
            .map(|(i, &(g, m))| (format!("c{i}"), g, m))
            .collect();
        let refs: Vec<(&str, Grade, Mode)> = named
            .iter()
            .map(|(n, g, m)| (n.as_str(), *g, *m))
            .collect();

        let expected_ok = captures.iter().all(|&(g, m)| {
            if g.is_erased() {
                return true;
            }
            let many_ok = if closure_mode.linearity == Linearity::Many {
                m.linearity == Linearity::Many
                    && m.uniqueness == Uniqueness::Aliased
                    && g == Grade::Omega
            } else {
                true
            };
            let loc_ok = !(closure_mode.locality == Locality::Global
                && m.locality == Locality::Local);
            many_ok && loc_ok
        });

        prop_assert_eq!(
            check_closure_capture(closure_mode, &refs).is_ok(),
            expected_ok,
            "closure_mode={}, captures={:?}",
            closure_mode,
            captures
        );
    }

    #[test]
    fn prop_mode_integrity_qme_many_closure_and_region_escape(
        grade in arb_grade(),
        mode in arb_mode(),
        escape_kind in 0u8..3,
    ) {
        // Skip invalid grade/mode coupling on the parameter itself (tested separately)
        if check_grade_mode_coupling("x", grade, mode).is_err() {
            return Ok(());
        }

        // Test 1: `fn[many]` closure capturing `x` in `.qme`
        let ty_str = format_param_type(grade, mode, "Int");
        let src = format!(
            "fn test_cap(x: {ty_str}) -> () {{\n\
               let f = fn[many]() => x + 1;\n\
               return ();\n\
             }}"
        );
        let report = check_source(&src);
        let should_reject_capture = !grade.is_erased()
            && (mode.linearity == Linearity::Once
                || mode.uniqueness == Uniqueness::Unique
                || mode.locality == Locality::Local
                || grade != Grade::Omega);
        let has_capture_err = report.diagnostics.iter().any(|d| d.code == "E-Mode-Capture");
        prop_assert_eq!(
            has_capture_err,
            should_reject_capture,
            "many closure capture mismatch for grade={}, mode={}\nsrc:\n{}\ndiagnostics: {:?}",
            grade,
            mode,
            src,
            report.diagnostics
        );

        // Test 2: `local` reference escaping `region r { ... }` (directly, via tuple, or via typed `let` rebinding)
        let region_tail = match escape_kind {
            0 => "view".to_string(),
            1 => "(view, 1)".to_string(),
            _ => "let laundered: Array<Int, 4> = view;\n                 laundered".to_string(),
        };
        let esc_src = format!(
            "fn test_escape(buf: unique Array<Int, 4>) -> Int {{\n\
               let leaked = region r {{\n\
                 let view: local Array<Int, 4> = buf.borrow(r);\n\
                 {region_tail}\n\
               }};\n\
               return 0;\n\
             }}"
        );
        let esc_report = check_source(&esc_src);
        prop_assert!(
            esc_report.diagnostics.iter().any(|d| d.code == "E-Local-Escape"),
            "expected E-Local-Escape for escape_kind={escape_kind}\nsrc:\n{esc_src}\ndiagnostics: {:?}",
            esc_report.diagnostics
        );
    }
}

#[test]
fn bolero_mode_integrity_unique_once_local() {
    bolero::check!()
        .with_type::<(u8, u8, u8, u8)>()
        .for_each(|&(cm, m1, g1, m2)| {
            let clo_mode = mode_from_u8(cm);
            let bind_mode = mode_from_u8(m1);
            let bind_grade = grade_from_u8(g1);
            let other_mode = mode_from_u8(m2);

            // Lattice check
            assert_eq!(bind_mode.can_weaken(other_mode), bind_mode.join(other_mode) == other_mode);

            // Closure capture check
            let res = check_closure_capture(clo_mode, &[("b", bind_grade, bind_mode)]);
            let valid = bind_grade.is_erased()
                || ((clo_mode.linearity != Linearity::Many
                    || (bind_mode.linearity == Linearity::Many
                        && bind_mode.uniqueness == Uniqueness::Aliased
                        && bind_grade == Grade::Omega))
                    && !(clo_mode.locality == Locality::Global
                        && bind_mode.locality == Locality::Local));
            assert_eq!(res.is_ok(), valid);
        });
}

// ============================================================================
// 5. Control-Flow Linearity (`F°_eff`: Multishot & AbortiveOneShot)
// ============================================================================

proptest! {
    #![proptest_config(gate1_config(1024))]

    #[test]
    fn prop_control_flow_linearity_multishot_abortive_algebra(
        cfl in arb_cfl(),
        specs in prop::collection::vec((arb_mode(), arb_grade(), any::<bool>()), 0..=10),
    ) {
        let bindings: Vec<LiveBinding> = specs
            .iter()
            .enumerate()
            .map(|(i, &(mode, grade, deferred))| LiveBinding::new(format!("b{i}"), mode, grade, deferred))
            .collect();

        let expected_ok = match cfl {
            ControlFlowLinearity::LinearOneShot => true,
            ControlFlowLinearity::AbortiveOneShot => bindings.iter().all(|b| {
                if b.grade.is_erased() {
                    return true;
                }
                let must_defer =
                    b.mode.linearity == Linearity::Once || matches!(b.grade, Grade::One | Grade::Rel);
                !must_defer || b.has_lexical_defer
            }),
            ControlFlowLinearity::Multishot => bindings.iter().all(|b| {
                b.grade.is_erased()
                    || (b.mode.linearity == Linearity::Many
                        && b.mode.uniqueness == Uniqueness::Aliased
                        && b.grade == Grade::Omega)
            }),
        };

        prop_assert_eq!(
            check_continuation_capture(cfl, &bindings).is_ok(),
            expected_ok,
            "CFL mismatch for cfl={}, bindings={:?}",
            cfl,
            bindings
        );

        // Specifically assert that setting `has_lexical_defer = true` on EVERY binding
        // NEVER rescues a Multishot violation!
        if cfl == ControlFlowLinearity::Multishot && !expected_ok {
            let all_deferred: Vec<LiveBinding> = bindings
                .iter()
                .map(|b| LiveBinding::new(b.name.clone(), b.mode, b.grade, true))
                .collect();
            prop_assert!(
                check_continuation_capture(ControlFlowLinearity::Multishot, &all_deferred).is_err(),
                "Multishot MUST reject live once/unique/non-omega even when all bindings have defer!"
            );
        }
    }

    #[test]
    fn prop_control_flow_linearity_defer_cleanup_and_row_split(
        cleanup_cfls in prop::collection::vec(arb_cfl(), 0..=6),
        row_a_names in prop::collection::btree_set(0u8..8, 0..=4),
        row_b_names in prop::collection::btree_set(0u8..8, 0..=4),
    ) {
        let labels: Vec<EffectLabel> = cleanup_cfls
            .iter()
            .enumerate()
            .map(|(i, &cfl)| EffectLabel::new(format!("E{i}"), cfl, true))
            .collect();
        let expected_cleanup_ok = cleanup_cfls
            .iter()
            .all(|&c| c == ControlFlowLinearity::LinearOneShot);
        prop_assert_eq!(
            check_defer_cleanup_effects("h", &labels).is_ok(),
            expected_cleanup_ok
        );

        // Monoidal row split disjointness + commutativity + identity
        let mut row_a = EffectRow::empty();
        for id in &row_a_names {
            row_a = row_a
                .split_compose(&EffectRow::singleton(EffectLabel::new(
                    format!("Eff{id}"),
                    ControlFlowLinearity::LinearOneShot,
                    true,
                )))
                .unwrap();
        }
        let mut row_b = EffectRow::empty();
        for id in &row_b_names {
            row_b = row_b
                .split_compose(&EffectRow::singleton(EffectLabel::new(
                    format!("Eff{id}"),
                    ControlFlowLinearity::LinearOneShot,
                    true,
                )))
                .unwrap();
        }
        let disjoint = row_a_names.is_disjoint(&row_b_names);
        let ab = row_a.split_compose(&row_b);
        let ba = row_b.split_compose(&row_a);
        prop_assert_eq!(ab.is_ok(), disjoint);
        prop_assert_eq!(ba.is_ok(), disjoint);
        if disjoint {
            prop_assert_eq!(ab.unwrap(), ba.unwrap());
        }
        prop_assert_eq!(EffectRow::empty().split_compose(&row_a).unwrap(), row_a);
    }

    #[test]
    fn prop_control_flow_linearity_qme_per_binding_defer_and_cleanup(
        cfl in arb_cfl(),
        // Each tuple: (grade, mode, has_defer, cleanup_kind: 0=pure, 1=LinearOneShot, 2=AbortiveOneShot, 3=Multishot, 4=provide-scoped AbortiveOneShot)
        specs in prop::collection::vec((arb_grade(), arb_mode(), any::<bool>(), 0u8..5), 1..=4),
    ) {
        // Filter out invalid parameter grade/mode couplings so we isolate CFL checks
        let valid_specs: Vec<(Grade, Mode, bool, u8)> = specs
            .into_iter()
            .filter(|&(g, m, _, _)| check_grade_mode_coupling("b", g, m).is_ok() && !g.is_erased())
            .collect();
        if valid_specs.is_empty() {
            return Ok(());
        }

        let mut params = Vec::new();
        for (i, &(g, m, _, _)) in valid_specs.iter().enumerate() {
            params.push(format!("b{i}: {}", format_param_type(g, m, "Handle")));
        }
        params.push("c_lin: Cap<LinEff>".to_string());
        params.push("c_ab: Cap<AbEff>".to_string());
        params.push("c_ms: Cap<MsEff>".to_string());

        let perform_stmt = match cfl {
            ControlFlowLinearity::LinearOneShot => "let _ = perform c_lin.step();",
            ControlFlowLinearity::AbortiveOneShot => "let _ = perform c_ab.abort();",
            ControlFlowLinearity::Multishot => "let _ = perform c_ms.flip();",
        };

        // Consume every binding after the perform so normal-path linearity doesn't confuse CFL result
        let mut inner = format!("{perform_stmt}\n");
        for i in 0..valid_specs.len() {
            inner.push_str(&format!("consume(b{i});\n"));
        }
        inner.push_str("return ();");

        // Wrap deferred bindings in nested `defer b_i => cleanup_i { ... }`
        let mut any_unsafe_cleanup = false;
        for (i, &(_, _, has_defer, cleanup_kind)) in valid_specs.iter().enumerate().rev() {
            if has_defer {
                let cleanup_expr = match cleanup_kind {
                    0 => format!("release(b{i})"),
                    1 => "{ let _ = perform c_lin.step(); release(b0) }".replace("b0", &format!("b{i}")),
                    2 => {
                        any_unsafe_cleanup = true;
                        "{ let _ = perform c_ab.abort(); release(b0) }".replace("b0", &format!("b{i}"))
                    }
                    3 => {
                        any_unsafe_cleanup = true;
                        "{ let _ = perform c_ms.flip(); release(b0) }".replace("b0", &format!("b{i}"))
                    }
                    _ => {
                        any_unsafe_cleanup = true;
                        "provide loc_ab : Cap<AbEff> { let _ = perform loc_ab.abort(); release(b0) }"
                            .replace("b0", &format!("b{i}"))
                    }
                };
                inner = format!("defer b{i} => {cleanup_expr} {{\n{inner}\n}}");
            }
        }

        let src = format!(
            "effect LinEff : LinearOneShot {{ op step() -> () }}\n\
             effect AbEff : AbortiveOneShot {{ op abort() -> () }}\n\
             effect MsEff : Multishot {{ op flip() -> Bool }}\n\
             fn test_cfl({}) -> () ! (LinEff + AbEff + MsEff) {{\n\
               {inner}\n\
             }}",
            params.join(", ")
        );

        let report = check_source(&src);
        let expected_capture_err = match cfl {
            ControlFlowLinearity::LinearOneShot => false,
            ControlFlowLinearity::AbortiveOneShot => valid_specs.iter().any(|&(g, m, def, _)| {
                (m.linearity == Linearity::Once || matches!(g, Grade::One | Grade::Rel)) && !def
            }),
            ControlFlowLinearity::Multishot => valid_specs.iter().any(|&(g, m, _, _)| {
                m.linearity == Linearity::Once
                    || m.uniqueness == Uniqueness::Unique
                    || g != Grade::Omega
            }),
        };
        let expected_cfl_err = expected_capture_err || any_unsafe_cleanup;
        let actual_cfl_err = report.diagnostics.iter().any(|d| d.code == "E-CFL-Violation");
        prop_assert_eq!(
            actual_cfl_err,
            expected_cfl_err,
            "qme CFL mismatch for cfl={}, specs={:?}\nsrc:\n{}\ndiagnostics: {:?}",
            cfl,
            valid_specs,
            src,
            report.diagnostics
        );
    }
}

#[test]
fn bolero_control_flow_linearity_multishot_abortive() {
    bolero::check!()
        .with_type::<(u8, u8, u8, bool, u8, u8, bool)>()
        .for_each(|&(cfl_b, m1_b, g1_b, d1, m2_b, g2_b, d2)| {
            let cfl = cfl_from_u8(cfl_b);
            let live = vec![
                LiveBinding::new("a", mode_from_u8(m1_b), grade_from_u8(g1_b), d1),
                LiveBinding::new("b", mode_from_u8(m2_b), grade_from_u8(g2_b), d2),
            ];
            let res = check_continuation_capture(cfl, &live);
            let ok = match cfl {
                ControlFlowLinearity::LinearOneShot => true,
                ControlFlowLinearity::AbortiveOneShot => live.iter().all(|b| {
                    b.grade.is_erased()
                        || !((b.mode.linearity == Linearity::Once
                            || matches!(b.grade, Grade::One | Grade::Rel))
                            && !b.has_lexical_defer)
                }),
                ControlFlowLinearity::Multishot => live.iter().all(|b| {
                    b.grade.is_erased()
                        || (b.mode.linearity == Linearity::Many
                            && b.mode.uniqueness == Uniqueness::Aliased
                            && b.grade == Grade::Omega)
                }),
            };
            assert_eq!(res.is_ok(), ok);
        });
}

// ============================================================================
// 6. CBPV Fire Triangle Safety & `Obs_0` Isolation at Arbitrary AST Depths
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PropTaint {
    Pure,
    EffectPerform,
    EffectThunk,
    EffectClosure,
    EffectProvide,
    ObsProbe,
    ObsDiagram,
    ObsVar,
    ObsBlock,
}

fn arb_prop_taint() -> impl Strategy<Value = PropTaint> {
    prop_oneof![
        Just(PropTaint::Pure),
        Just(PropTaint::EffectPerform),
        Just(PropTaint::EffectThunk),
        Just(PropTaint::EffectClosure),
        Just(PropTaint::EffectProvide),
        Just(PropTaint::ObsProbe),
        Just(PropTaint::ObsDiagram),
        Just(PropTaint::ObsVar),
        Just(PropTaint::ObsBlock),
    ]
}

fn render_taint_leaf(taint: PropTaint) -> &'static str {
    match taint {
        PropTaint::Pure => "x",
        PropTaint::EffectPerform => "perform ch.flip()",
        PropTaint::EffectThunk => "thunk(perform ch.flip())",
        PropTaint::EffectClosure => "fn[many]() => perform ch.flip()",
        PropTaint::EffectProvide => "provide p: Cap<Choice> { perform p.flip() }",
        PropTaint::ObsProbe => "#probe(x)",
        PropTaint::ObsDiagram => "#diagram[mode](x)",
        PropTaint::ObsVar => "v",
        PropTaint::ObsBlock => "{ obs { #probe(x); } x }",
    }
}

/// Wraps `inner` in `wrappers` of arbitrary depth (1..=6) to test deep recursive classification
/// inside `Prop_0` indices, `defeq`, refinements, `proof`, and `zoom` witnesses.
fn wrap_ast_depth(inner: &str, wrappers: &[u8]) -> String {
    let mut expr = inner.to_string();
    for &w in wrappers {
        expr = match w % 9 {
            0 => format!("({expr} + 1)"),
            1 => format!("f({expr}, x)"),
            2 => format!("thunk({expr})"),
            3 => format!("fn[many](z: Int) => {expr}"),
            4 => format!("({expr}, x)"),
            5 => format!("arr[{expr}]"),
            6 => format!("({expr}).0"),
            7 => format!("{{ let tmp: Int = {expr}; tmp }}"),
            _ => format!("({expr} == x)"),
        };
    }
    expr
}

proptest! {
    #![proptest_config(gate1_config(512))]

    #[test]
    fn prop_cbpv_fire_triangle_algebra(
        kind in arb_term_kind(),
        uni in arb_universe(),
        has_eff in any::<bool>(),
        has_obs in any::<bool>(),
        src_u in arb_universe(),
        dst_u in arb_universe(),
    ) {
        let res = check_prop0_value("e", kind, uni, has_eff, has_obs);
        let expected_ok =
            kind == TermKind::PureValue && uni != Universe::Obs0 && !has_eff && !has_obs;
        prop_assert_eq!(res.is_ok(), expected_ok);

        let dep_res = check_dependent_index("e", kind, uni);
        prop_assert_eq!(
            dep_res.is_ok(),
            kind == TermKind::PureValue && uni != Universe::Obs0
        );

        let rank = |u: Universe| match u {
            Universe::Exec => 0u8,
            Universe::Prop0 => 1u8,
            Universe::Obs0 => 2u8,
        };
        prop_assert_eq!(
            check_universe_flow(src_u, dst_u, "flow").is_ok(),
            rank(src_u) <= rank(dst_u)
        );
    }

    #[test]
    fn prop_cbpv_fire_triangle_safety_arbitrary_depth_prop0(
        taint in arb_prop_taint(),
        wrappers in prop::collection::vec(0u8..9, 0..=6),
        prop0_site in 0u8..5,
    ) {
        let nested = wrap_ast_depth(render_taint_leaf(taint), &wrappers);
        let src = match prop0_site {
            0 => format!(
                "effect Choice : Multishot {{ op flip() -> Bool }}\n\
                 fn f(a: Int, b: Int) -> Int {{ return a + b; }}\n\
                 fn check_defeq(x: Int, v: View, ch: Cap<Choice>) -> () ! Choice {{\n\
                   let 0 p = defeq({nested}, x);\n\
                   return ();\n\
                 }}"
            ),
            1 => format!(
                "effect Choice : Multishot {{ op flip() -> Bool }}\n\
                 fn f(a: Int, b: Int) -> Int {{ return a + b; }}\n\
                 fn check_index(x: Int, v: View, ch: Cap<Choice>) -> () ! Choice {{\n\
                   let a: Array<Int, f({nested}, 0)> = Array::fill(1, 0);\n\
                   return ();\n\
                 }}"
            ),
            2 => format!(
                "effect Choice : Multishot {{ op flip() -> Bool }}\n\
                 fn f(a: Int, b: Int) -> Int {{ return a + b; }}\n\
                 fn check_refinement(x: Int, v: View, ch: Cap<Choice>) -> () ! Choice {{\n\
                   let r: {{ y: Int | {nested} }} = x;\n\
                   return ();\n\
                 }}"
            ),
            3 => format!(
                "effect Choice : Multishot {{ op flip() -> Bool }}\n\
                 fn f(a: Int, b: Int) -> Int {{ return a + b; }}\n\
                 fn check_proof_block(x: Int, v: View, ch: Cap<Choice>) -> () ! Choice {{\n\
                   proof {{ assert {nested}; }}\n\
                   return ();\n\
                 }}"
            ),
            _ => {
                // In zoom witness there is no `v: View` binding in scope, so swap ObsVar -> ObsProbe
                let zoom_taint = if taint == PropTaint::ObsVar {
                    PropTaint::ObsProbe
                } else {
                    taint
                };
                let zoom_nested = wrap_ast_depth(render_taint_leaf(zoom_taint), &wrappers);
                format!(
                    "zoom E : L0 <=[TS] L1 {{\n\
                       invariant x == x;\n\
                       witness w := {zoom_nested};\n\
                     }}"
                )
            }
        };

        let report = check_source(&src);
        let has_ft = report.diagnostics.iter().any(|d| d.code == "E-FireTriangle");
        let has_obs = report.diagnostics.iter().any(|d| d.code == "E-Obs0-Isolation");

        match taint {
            PropTaint::Pure => {
                prop_assert!(
                    !has_ft && !has_obs,
                    "pure nested Prop_0 term unexpectedly rejected at site={prop0_site}:\n{src}\ndiagnostics: {:?}",
                    report.diagnostics
                );
            }
            PropTaint::EffectPerform
            | PropTaint::EffectThunk
            | PropTaint::EffectClosure
            | PropTaint::EffectProvide => {
                prop_assert!(
                    has_ft,
                    "effectful term at depth {} MUST emit E-FireTriangle at site={prop0_site}:\n{src}\ndiagnostics: {:?}",
                    wrappers.len(),
                    report.diagnostics
                );
            }
            PropTaint::ObsProbe
            | PropTaint::ObsDiagram
            | PropTaint::ObsVar
            | PropTaint::ObsBlock => {
                prop_assert!(
                    has_obs,
                    "Obs_0 subterm at depth {} MUST emit E-Obs0-Isolation at site={prop0_site}:\n{src}\ndiagnostics: {:?}",
                    wrappers.len(),
                    report.diagnostics
                );
            }
        }
    }

    #[test]
    fn prop_obs0_cannot_leak_into_exec_contexts(
        site in 0u8..12,
        use_var in any::<bool>(),
    ) {
        let obs_expr = if use_var { "v" } else { "#probe(x)" };
        let body = match site {
            0 => format!("return {obs_expr};"),
            1 => format!("let y: Int = {obs_expr}; return y;"),
            2 => format!("if {obs_expr} {{ return 1; }} else {{ return 0; }}"),
            3 => format!("return ({obs_expr}, x);"),
            4 => format!("let z: Int = id({obs_expr}); return z;"),
            5 => format!("let a: Array<Int, 2> = Array::fill(2, 0); return a[{obs_expr}];"),
            6 => format!("let mut y: Int = 0; y = {obs_expr}; return y;"),
            7 => format!("return {obs_expr} + 1;"),
            8 => format!("let _ = perform y.ping({obs_expr}); return 0;"),
            9 => format!("let f = fn[many]() => {obs_expr}; return 0;"),
            10 => format!("return ({obs_expr}).len();"),
            _ => format!("return ({obs_expr}).0;"),
        };
        let src = format!(
            "effect Ping : LinearOneShot {{ op ping(n: Int) -> () }}\n\
             fn id(n: Int) -> Int {{ return n; }}\n\
             fn leak_obs(x: Int, v: View, y: Cap<Ping>) -> Int ! Ping {{\n  {body}\n}}"
        );
        let report = check_source(&src);
        prop_assert!(
            report.diagnostics.iter().any(|d| d.code == "E-Obs0-Isolation"),
            "Obs_0 leak into Exec at site={site} (use_var={use_var}) MUST emit E-Obs0-Isolation:\n{src}\ndiagnostics: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn bolero_cbpv_fire_triangle_safety() {
    bolero::check!()
        .with_type::<(u8, u8, u8, u8)>()
        .for_each(|&(w0, w1, w2, taint_b)| {
            let taint = match taint_b % 5 {
                0 => PropTaint::Pure,
                1 => PropTaint::EffectThunk,
                2 => PropTaint::EffectClosure,
                3 => PropTaint::ObsProbe,
                _ => PropTaint::ObsBlock,
            };
            let nested = wrap_ast_depth(render_taint_leaf(taint), &[w0, w1, w2]);
            let src = format!(
                "effect Choice : Multishot {{ op flip() -> Bool }}\n\
                 fn f(a: Int, b: Int) -> Int {{ return a + b; }}\n\
                 fn check_ft(x: Int, ch: Cap<Choice>) -> () ! Choice {{\n\
                   let 0 p = defeq({nested}, x);\n\
                   return ();\n\
                 }}"
            );
            let report = check_source(&src);
            match taint {
                PropTaint::Pure => assert!(
                    !report
                        .diagnostics
                        .iter()
                        .any(|d| d.code == "E-FireTriangle" || d.code == "E-Obs0-Isolation")
                ),
                PropTaint::EffectThunk | PropTaint::EffectClosure => {
                    assert!(report.diagnostics.iter().any(|d| d.code == "E-FireTriangle"));
                }
                PropTaint::ObsProbe | PropTaint::ObsBlock => {
                    assert!(report.diagnostics.iter().any(|d| d.code == "E-Obs0-Isolation"));
                }
                _ => unreachable!(),
            }
        });
}

// ============================================================================
// 7. Grade-0 / `Obs_0` Erasure Equivalence (CoreExpr + Full `.qme` Pipeline)
// ============================================================================

/// Walks a `.qme` [`FnDecl`] AST and returns `true` iff any Grade-0 / `Obs_0` / `Prop_0` construct
/// remains after [`erase_fn_grade0`].
fn fn_contains_grade0(f: &FnDecl) -> bool {
    if f.params.iter().any(|p| p.grade.is_erased() || p.ty.is_view()) {
        return true;
    }
    block_contains_grade0(&f.body)
}

fn block_contains_grade0(block: &Block) -> bool {
    for stmt in &block.stmts {
        match stmt {
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => return true,
            Stmt::Let {
                grade, ty, value, ..
            }
            | Stmt::LetTuple {
                grade, ty, value, ..
            } => {
                if grade.is_erased()
                    || ty.as_ref().is_some_and(|t| t.is_view())
                    || expr_contains_grade0(value)
                {
                    return true;
                }
            }
            Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. } => {
                if expr_contains_grade0(value) {
                    return true;
                }
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                if expr_contains_grade0(index) || expr_contains_grade0(value) {
                    return true;
                }
            }
            Stmt::Expr { expr, .. } => {
                if expr_contains_grade0(expr) {
                    return true;
                }
            }
            Stmt::Defer { cleanup, body, .. } => {
                if expr_contains_grade0(cleanup) || block_contains_grade0(body) {
                    return true;
                }
            }
            Stmt::For {
                start, end, body, ..
            } => {
                if expr_contains_grade0(start)
                    || expr_contains_grade0(end)
                    || block_contains_grade0(body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_contains_grade0(cond) || block_contains_grade0(body) {
                    return true;
                }
            }
            Stmt::Loop { body, .. } => {
                if block_contains_grade0(body) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                if expr_contains_grade0(cond)
                    || block_contains_grade0(then_block)
                    || else_block.as_ref().is_some_and(block_contains_grade0)
                {
                    return true;
                }
            }
        }
    }
    block
        .tail_expr
        .as_ref()
        .is_some_and(|e| expr_contains_grade0(e))
}

fn expr_contains_grade0(expr: &Expr) -> bool {
    match expr {
        Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. }
        | Expr::DefEq { .. }
        | Expr::Forall { .. }
        | Expr::Exists { .. } => true,
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _) => false,
        Expr::Binary { lhs, rhs, .. } => expr_contains_grade0(lhs) || expr_contains_grade0(rhs),
        Expr::Unary { operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => expr_contains_grade0(operand),
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => args.iter().any(expr_contains_grade0),
        Expr::StructLit { fields, base, .. } => {
            base.as_deref().is_some_and(expr_contains_grade0)
                || fields.iter().any(|(_, v)| expr_contains_grade0(v))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_contains_grade0(scrutinee)
                || arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(expr_contains_grade0)
                        || expr_contains_grade0(&arm.body)
                })
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_contains_grade0(receiver) || args.iter().any(expr_contains_grade0)
        }
        Expr::Field { base, .. } => expr_contains_grade0(base),
        Expr::Index { base, index, .. } => {
            expr_contains_grade0(base) || expr_contains_grade0(index)
        }
        Expr::Region { body, .. } | Expr::Block(body) => block_contains_grade0(body),
        Expr::Provide { clauses, body, .. } => {
            clauses.iter().any(|c| block_contains_grade0(&c.body)) || block_contains_grade0(body)
        }
        Expr::Closure { body, .. } => expr_contains_grade0(body),
    }
}

/// Generated step inside a randomized valid `.qme` program for erasure equivalence & progress/preservation.
#[derive(Debug, Clone)]
enum GenStmt {
    AddAcc(i64),
    SubAcc(i64),
    MulSmall(i64),
    IfBranch {
        threshold: i64,
        then_delta: i64,
        else_delta: i64,
        with_obs: bool,
    },
    ForAccum {
        limit: i64,
        step_val: i64,
        with_obs: bool,
        with_proof: bool,
    },
    ArrayInplaceAndRegion {
        idx: usize,
        val: i64,
        with_obs: bool,
    },
    ObsProbe,
    ObsDiagramBinding,
    ProofAssert,
    GhostLet,
    HelperCall(i64),
}

fn arb_gen_stmt() -> impl Strategy<Value = GenStmt> {
    prop_oneof![
        (-50i64..=50).prop_map(GenStmt::AddAcc),
        (-50i64..=50).prop_map(GenStmt::SubAcc),
        (-3i64..=3).prop_map(GenStmt::MulSmall),
        (-50i64..=50, -30i64..=30, -30i64..=30, any::<bool>()).prop_map(
            |(threshold, then_delta, else_delta, with_obs)| GenStmt::IfBranch {
                threshold,
                then_delta,
                else_delta,
                with_obs,
            }
        ),
        (1i64..=6, -10i64..=10, any::<bool>(), any::<bool>()).prop_map(
            |(limit, step_val, with_obs, with_proof)| GenStmt::ForAccum {
                limit,
                step_val,
                with_obs,
                with_proof,
            }
        ),
        (0usize..4, -40i64..=40, any::<bool>()).prop_map(|(idx, val, with_obs)| {
            GenStmt::ArrayInplaceAndRegion { idx, val, with_obs }
        }),
        Just(GenStmt::ObsProbe),
        Just(GenStmt::ObsDiagramBinding),
        Just(GenStmt::ProofAssert),
        Just(GenStmt::GhostLet),
        (-25i64..=25).prop_map(GenStmt::HelperCall),
    ]
}

fn render_generated_qme_program(init_acc: i64, stmts: &[GenStmt], ret_bool: bool) -> String {
    let mut body = String::new();
    body.push_str(&format!("  let mut acc: Int = {init_acc};\n"));
    body.push_str("  let mut buf: unique Array<Int, 4> = Array::fill(4, 1);\n");
    body.push_str("  obs { #probe(acc, buf); }\n");
    body.push_str("  proof { assert acc == acc; }\n");

    for (idx, st) in stmts.iter().enumerate() {
        match st {
            GenStmt::AddAcc(d) => {
                body.push_str(&format!("  acc = acc + ({d});\n"));
            }
            GenStmt::SubAcc(d) => {
                body.push_str(&format!("  acc = acc - ({d});\n"));
            }
            GenStmt::MulSmall(k) => {
                // Keep accumulator bounded to avoid i64 overflow across chained multiplications
                body.push_str(&format!(
                    "  if acc > -1000 && acc < 1000 {{ acc = acc * ({k}); }}\n"
                ));
            }
            GenStmt::IfBranch {
                threshold,
                then_delta,
                else_delta,
                with_obs,
            } => {
                let obs_line = if *with_obs {
                    "    obs { #probe(acc); }\n"
                } else {
                    ""
                };
                body.push_str(&format!(
                    "  if acc >= ({threshold}) {{\n{obs_line}    acc = acc + ({then_delta});\n  }} else {{\n    proof {{ assert acc < ({threshold}); }}\n    acc = acc + ({else_delta});\n  }}\n"
                ));
            }
            GenStmt::ForAccum {
                limit,
                step_val,
                with_obs,
                with_proof,
            } => {
                let obs_line = if *with_obs {
                    "    obs { #probe(i, acc); }\n"
                } else {
                    ""
                };
                let proof_line = if *with_proof {
                    format!("    proof {{ assert i < {limit}; }}\n")
                } else {
                    String::new()
                };
                body.push_str(&format!(
                    "  for i in 0..{limit} {{\n{obs_line}{proof_line}    acc = acc + ({step_val}) + i;\n  }}\n"
                ));
            }
            GenStmt::ArrayInplaceAndRegion { idx: arr_i, val, with_obs } => {
                let obs_line = if *with_obs {
                    "  obs { #probe(buf, acc); }\n"
                } else {
                    ""
                };
                body.push_str(&format!(
                    "  buf = buf.set_inplace({arr_i}, {val});\n\
                     {obs_line}\
                       let sampled_{idx}: Int = region r {{\n\
                         let view: local Array<Int, 4> = buf.borrow(r);\n\
                         view.get({arr_i})\n\
                       }};\n\
                       acc = acc + sampled_{idx};\n"
                ));
            }
            GenStmt::ObsProbe => {
                body.push_str("  obs { #probe(acc); }\n");
            }
            GenStmt::ObsDiagramBinding => {
                body.push_str(&format!(
                    "  let 0 diag_{idx}: View = #diagram[state_{idx}](acc, buf);\n"
                ));
            }
            GenStmt::ProofAssert => {
                body.push_str(
                    "  proof {\n    assert acc == acc;\n    defeq(acc + 0, acc + 0);\n  }\n",
                );
            }
            GenStmt::GhostLet => {
                body.push_str(&format!("  let 0 ghost_{idx}: Int = acc + {idx};\n"));
            }
            GenStmt::HelperCall(k) => {
                body.push_str(&format!("  acc = helper(acc, {k});\n"));
            }
        }
    }

    let (ret_ty, ret_stmt) = if ret_bool {
        ("Bool", "  return acc >= 0;")
    } else {
        ("Int", "  return acc;")
    };

    format!(
        "fn helper(a: Int, b: Int) -> Int {{\n\
           obs {{ #probe(a, b); }}\n\
           proof {{ assert a == a; }}\n\
           let 0 g: Int = a + b;\n\
           return a + b;\n\
         }}\n\n\
         fn main_entry() -> {ret_ty} {{\n\
         {body}\
         {ret_stmt}\n\
         }}\n"
    )
}

fn check_and_verify_erasure_program(src: &str, expect_bool: bool) {
    let prog = parse_program(src).expect("generated .qme program must parse");
    let report = check_program(&prog);
    assert!(
        report.is_ok(),
        "generated valid .qme program failed check_program:\n{src}\ndiagnostics: {:?}",
        report.diagnostics
    );

    let (orig_fns, erased_fns) = qme_core::lang::build_fn_tables(&prog);
    for (name, erased) in &erased_fns {
        assert!(
            !fn_contains_grade0(erased),
            "erase_fn_grade0 left Grade-0/Obs_0/Prop_0 nodes in `{name}`:\n{erased:?}"
        );
        // Erasure idempotence
        assert_eq!(erase_fn_grade0(erased), *erased);
    }

    let orig_main = &orig_fns["main_entry"];
    let erased_main = &erased_fns["main_entry"];

    // Progress: well-typed closed program evaluates without getting stuck.
    let v_orig = eval_zero_arg_in_program(orig_main, &orig_fns)
        .expect("original valid .qme program must evaluate cleanly");
    let v_erased = eval_zero_arg_in_program(erased_main, &erased_fns)
        .expect("erased .qme program must evaluate cleanly");

    // Grade-0 erasure commutation: eval(orig) == eval(erased)
    assert_eq!(v_orig, v_erased, "erasure altered runtime output for:\n{src}");

    // Preservation: evaluated value matches declared return type
    if expect_bool {
        assert!(
            matches!(v_orig, EvalValue::Bool(_)),
            "expected Bool result, got {v_orig:?}"
        );
    } else {
        assert!(
            matches!(v_orig, EvalValue::Int(_)),
            "expected Int result, got {v_orig:?}"
        );
    }
}

proptest! {
    #![proptest_config(gate1_config(400))]

    #[test]
    fn prop_grade0_obs0_erasure_equivalence_qme_programs(
        init_acc in -100i64..=100,
        stmts in prop::collection::vec(arb_gen_stmt(), 1..=12),
        ret_bool in any::<bool>(),
    ) {
        let src = render_generated_qme_program(init_acc, &stmts, ret_bool);
        check_and_verify_erasure_program(&src, ret_bool);
    }
}

#[test]
fn bolero_grade0_obs0_erasure_equivalence_qme_programs() {
    bolero::check!()
        .with_type::<(i8, [u8; 6], bool)>()
        .for_each(|&(init, ops, ret_bool)| {
            let stmts: Vec<GenStmt> = ops
                .iter()
                .map(|&b| match b % 9 {
                    0 => GenStmt::AddAcc(i64::from(b % 23) - 11),
                    1 => GenStmt::SubAcc(i64::from(b % 19) - 9),
                    2 => GenStmt::IfBranch {
                        threshold: 0,
                        then_delta: 5,
                        else_delta: -3,
                        with_obs: b & 1 == 0,
                    },
                    3 => GenStmt::ForAccum {
                        limit: i64::from((b % 4) + 1),
                        step_val: 2,
                        with_obs: true,
                        with_proof: true,
                    },
                    4 => GenStmt::ArrayInplaceAndRegion {
                        idx: (b as usize) % 4,
                        val: i64::from(b % 17),
                        with_obs: true,
                    },
                    5 => GenStmt::ObsProbe,
                    6 => GenStmt::ObsDiagramBinding,
                    7 => GenStmt::ProofAssert,
                    _ => GenStmt::HelperCall(i64::from(b % 13) - 6),
                })
                .collect();
            let src = render_generated_qme_program(i64::from(init), &stmts, ret_bool);
            check_and_verify_erasure_program(&src, ret_bool);
        });
}

// ============================================================================
// 8. Verified Semantic Zoom Badge Composition & Anti-Laundering Properties
// ============================================================================

#[derive(Debug, Clone)]
struct EdgeSpec {
    proven: LivenessBadge,
    claimed: LivenessBadge,
    seq_bounded: bool,
    hides_private_effect: bool,
    ctx_local_proved: bool,
    drops_external_effect: bool,
    once_collapsed_undischarged: bool,
    once_collapsed_discharged: bool,
    unique_collapsed: bool,
}

fn arb_edge_spec() -> impl Strategy<Value = EdgeSpec> {
    (
        arb_badge(),
        arb_badge(),
        any::<bool>(),
        any::<bool>(),
        any::<bool>(),
        any::<bool>(),
        any::<bool>(),
        any::<bool>(),
        any::<bool>(),
    )
        .prop_map(
            |(
                proven,
                claimed,
                seq_bounded,
                hides_private_effect,
                ctx_local_proved,
                drops_external_effect,
                once_collapsed_undischarged,
                once_collapsed_discharged,
                unique_collapsed,
            )| EdgeSpec {
                proven,
                claimed,
                seq_bounded,
                hides_private_effect,
                ctx_local_proved,
                drops_external_effect,
                once_collapsed_undischarged,
                once_collapsed_discharged,
                unique_collapsed,
            },
        )
}

fn build_zoom_edge(idx: usize, spec: &EdgeSpec) -> ZoomEdge {
    let mut mode_boundaries = Vec::new();
    if spec.unique_collapsed {
        mode_boundaries.push(ModeBoundary {
            name: "ring_buf".to_string(),
            low_mode: Mode::unique_global(),
            high_mode: None,
            lexical_discharge_proved: false,
        });
    }
    if spec.once_collapsed_undischarged {
        mode_boundaries.push(ModeBoundary {
            name: "bad_tx".to_string(),
            low_mode: Mode::linear_handle(),
            high_mode: None,
            lexical_discharge_proved: false,
        });
    }
    if spec.once_collapsed_discharged {
        mode_boundaries.push(ModeBoundary {
            name: "good_tx".to_string(),
            low_mode: Mode::linear_handle(),
            high_mode: None,
            lexical_discharge_proved: true,
        });
    }

    let mut effect_boundaries = Vec::new();
    if spec.hides_private_effect {
        effect_boundaries.push(EffectBoundary {
            name: "Yield".to_string(),
            is_private_provide: true,
            outer_context_cannot_intercept: spec.ctx_local_proved,
            retained_in_high: false,
        });
    }
    if spec.drops_external_effect {
        effect_boundaries.push(EffectBoundary {
            name: "ExtIO".to_string(),
            is_private_provide: false,
            outer_context_cannot_intercept: true,
            retained_in_high: false,
        });
    }

    ZoomEdge {
        name: format!("E{idx}"),
        source_layer: format!("L{idx}"),
        target_layer: format!("L{}", idx + 1),
        proven_badge: spec.proven,
        claimed_badge: spec.claimed,
        gluing_invariant: "state_low == state_high".to_string(),
        event_b_witnesses: vec!["witness w := state_low".to_string()],
        mode_boundaries,
        effect_boundaries,
        sequential_bounded_steps: spec.seq_bounded,
    }
}

proptest! {
    #![proptest_config(gate1_config(1024))]

    #[test]
    fn prop_semantic_zoom_badge_meet_lattice(
        a in arb_badge(),
        b in arb_badge(),
        c in arb_badge(),
    ) {
        prop_assert_eq!(compose_badges(a, b), compose_badges(b, a));
        prop_assert_eq!(compose_badges(compose_badges(a, b), c), compose_badges(a, compose_badges(b, c)));
        prop_assert_eq!(compose_badges(a, a), a);
        prop_assert_eq!(compose_badges(a, LivenessBadge::Live), a);
        prop_assert_eq!(compose_badges(a, LivenessBadge::Ti), LivenessBadge::Ti);
        prop_assert!(compose_badges(a, b) <= a && compose_badges(a, b) <= b);
    }

    #[test]
    fn prop_semantic_zoom_edge_exact_invariants(spec in arb_edge_spec()) {
        let edge = build_zoom_edge(0, &spec);
        let expected_ok = spec.claimed <= spec.proven
            && !spec.once_collapsed_undischarged
            && !spec.drops_external_effect
            && (!spec.hides_private_effect || spec.ctx_local_proved);
        prop_assert_eq!(
            verify_zoom_edge(edge).is_ok(),
            expected_ok,
            "edge verification mismatch for {:?}",
            spec
        );
    }

    #[test]
    fn prop_semantic_zoom_chain_anti_laundering(
        chain_specs in prop::collection::vec((arb_badge(), any::<bool>(), any::<bool>()), 1..=6),
        claimed_composite in arb_badge(),
        allow_lift in any::<bool>(),
    ) {
        let edges: Vec<ZoomEdge> = chain_specs
            .iter()
            .enumerate()
            .map(|(i, &(badge, seq_bounded, hides_eff))| ZoomEdge {
                name: format!("E{i}"),
                source_layer: format!("L{i}"),
                target_layer: format!("L{}", i + 1),
                proven_badge: badge,
                claimed_badge: badge,
                gluing_invariant: "inv".to_string(),
                event_b_witnesses: vec!["witness w := x".to_string()],
                mode_boundaries: vec![ModeBoundary {
                    name: "buf".to_string(),
                    low_mode: Mode::unique_global(),
                    high_mode: None,
                    lexical_discharge_proved: false,
                }],
                effect_boundaries: if hides_eff {
                    vec![EffectBoundary {
                        name: "Yield".to_string(),
                        is_private_provide: true,
                        outer_context_cannot_intercept: true,
                        retained_in_high: false,
                    }]
                } else {
                    vec![]
                },
                sequential_bounded_steps: seq_bounded,
            })
            .collect();

        let raw_meet = chain_specs
            .iter()
            .fold(LivenessBadge::Live, |acc, &(b, _, _)| compose_badges(acc, b));
        let any_ti = chain_specs.iter().any(|&(b, _, _)| b == LivenessBadge::Ti);
        let first_live = chain_specs.iter().position(|&(b, _, _)| b == LivenessBadge::Live);
        let all_ts_lower_prefix = match first_live {
            Some(pos) => chain_specs
                .iter()
                .enumerate()
                .filter(|(_, (b, _, _))| *b == LivenessBadge::Ts)
                .all(|(i, _)| i < pos),
            None => false,
        };
        let all_ts_bounded_no_hidden_eff = chain_specs
            .iter()
            .filter(|&&(b, _, _)| b == LivenessBadge::Ts)
            .all(|&(_, seq_bounded, hides_eff)| seq_bounded && !hides_eff);

        let can_lift = allow_lift
            && !any_ti
            && first_live.is_some()
            && raw_meet == LivenessBadge::Ts
            && all_ts_lower_prefix
            && all_ts_bounded_no_hidden_eff;
        let effective = if can_lift { LivenessBadge::Live } else { raw_meet };

        let res = verify_zoom_chain(edges, claimed_composite, allow_lift);

        // Hard anti-laundering invariants:
        if any_ti && claimed_composite > LivenessBadge::Ti {
            prop_assert!(
                matches!(res, Err(ZoomError::ChainBadgeLaundering { .. })),
                "TI under LIVE/TS laundering MUST be rejected!"
            );
        }
        if !all_ts_lower_prefix && raw_meet == LivenessBadge::Ts && claimed_composite == LivenessBadge::Live {
            prop_assert!(
                matches!(res, Err(ZoomError::ChainBadgeLaundering { .. })),
                "TS above LIVE laundering MUST be rejected!"
            );
        }
        if !all_ts_bounded_no_hidden_eff && raw_meet == LivenessBadge::Ts && claimed_composite == LivenessBadge::Live {
            prop_assert!(
                matches!(res, Err(ZoomError::ChainBadgeLaundering { .. })),
                "TS edge with hidden effect or unbounded steps MUST NOT lift to LIVE!"
            );
        }

        prop_assert_eq!(res.is_ok(), claimed_composite <= effective);
        if let Ok(verified) = res {
            prop_assert_eq!(verified.composite_badge(), claimed_composite);
            prop_assert_eq!(verified.used_ts_lift_under_live(), can_lift);
        }
    }

    #[test]
    fn prop_semantic_zoom_qme_asymmetric_once_and_laundering(
        b0 in arb_badge(),
        b1 in arb_badge(),
        seq0 in any::<bool>(),
        hide_eff0 in any::<bool>(),
        collapse_once_without_defer in any::<bool>(),
    ) {
        let mut e0_lines = vec![
            format!("  sequential_bounded: {seq0};"),
            "  invariant a == b;".to_string(),
            "  witness w := a;".to_string(),
        ];
        if hide_eff0 {
            e0_lines.push("  collapse effect Yield via context_local;".to_string());
        }
        if collapse_once_without_defer {
            e0_lines.push("  collapse mode tx: once -> pure;".to_string());
        } else {
            e0_lines.push("  collapse mode buf: unique -> pure;".to_string());
            e0_lines.push("  preserve mode tx: once -> once;".to_string());
        }

        let src = format!(
            "zoom E0 : L0 <=[{b0}] L1 {{\n{}\n}}\n\
             zoom E1 : L1 <=[{b1}] L2 {{\n\
               invariant b == c;\n\
               witness w := b;\n\
               preserve mode tx: once -> once;\n\
             }}\n\
             zoom_chain C <=[LIVE] {{\n\
               edges: [E0, E1];\n\
               allow_ts_lift: true;\n\
             }}",
            e0_lines.join("\n")
        );

        let report = check_source(&src);
        let codes: BTreeSet<&str> = report.diagnostics.iter().map(|d| d.code.as_str()).collect();

        if collapse_once_without_defer {
            prop_assert!(
                codes.contains("E-Zoom-OnceCollapse"),
                "undischarged once collapse MUST emit E-Zoom-OnceCollapse:\n{src}\ndiagnostics: {:?}",
                report.diagnostics
            );
        } else {
            let valid_live = (b0 == LivenessBadge::Live && b1 == LivenessBadge::Live)
                || (b0 == LivenessBadge::Ts && b1 == LivenessBadge::Live && seq0 && !hide_eff0);
            prop_assert_eq!(
                codes.contains("E-Zoom-NoLaunder"),
                !valid_live,
                "zoom_chain LIVE mismatch for b0={}, b1={}, seq0={}, hide_eff0={}\nsrc:\n{}\ndiagnostics: {:?}",
                b0,
                b1,
                seq0,
                hide_eff0,
                src,
                report.diagnostics
            );
        }
    }
}

#[test]
fn bolero_semantic_zoom_anti_laundering() {
    bolero::check!()
        .with_type::<(u8, u8, u8, bool, bool, bool)>()
        .for_each(|&(b0, b1, claim_b, seq0, hide0, lift)| {
            let badge0 = badge_from_u8(b0);
            let badge1 = badge_from_u8(b1);
            let claimed = badge_from_u8(claim_b);
            let edges = vec![
                ZoomEdge {
                    name: "E0".into(),
                    source_layer: "L0".into(),
                    target_layer: "L1".into(),
                    proven_badge: badge0,
                    claimed_badge: badge0,
                    gluing_invariant: "inv0".into(),
                    event_b_witnesses: vec!["witness w := a".into()],
                    mode_boundaries: vec![],
                    effect_boundaries: if hide0 {
                        vec![EffectBoundary {
                            name: "Yield".into(),
                            is_private_provide: true,
                            outer_context_cannot_intercept: true,
                            retained_in_high: false,
                        }]
                    } else {
                        vec![]
                    },
                    sequential_bounded_steps: seq0,
                },
                ZoomEdge {
                    name: "E1".into(),
                    source_layer: "L1".into(),
                    target_layer: "L2".into(),
                    proven_badge: badge1,
                    claimed_badge: badge1,
                    gluing_invariant: "inv1".into(),
                    event_b_witnesses: vec!["witness w := b".into()],
                    mode_boundaries: vec![],
                    effect_boundaries: vec![],
                    sequential_bounded_steps: false,
                },
            ];
            let res = verify_zoom_chain(edges, claimed, lift);
            if badge0 == LivenessBadge::Ti || badge1 == LivenessBadge::Ti {
                assert_eq!(res.is_ok(), claimed == LivenessBadge::Ti);
            }
            if badge0 == LivenessBadge::Live && badge1 == LivenessBadge::Ts && claimed == LivenessBadge::Live {
                assert!(res.is_err());
            }
        });
}
