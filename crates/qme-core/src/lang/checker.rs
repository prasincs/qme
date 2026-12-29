//! Static Checker for Standalone `.qme` Rust+Sub-DSL Programs (`ADR-011`, `ADR-012`, `ADR-013`).
//!
//! Enforces QTT 5-point semiring linearity, OxCaml 3-axis mode duality & skew-semiring closure
//! capture (Gap 1), CBPV Fire Triangle & `Obs_0` isolation on thunks/indices/witnesses (Gap 2),
//! 3-way Control-Flow Linearity with per-binding `defer` & cleanup purity (Gap 3), and
//! Verified Semantic Zoom with strict lower-prefix `ts_lifts_under_live` (Gap 5).

use crate::cbpv::{TermKind, Universe, check_prop0_value, check_universe_flow};
use crate::effects::{
    ControlFlowLinearity, EffectLabel, EffectRow, LiveBinding, check_continuation_capture,
    check_defer_cleanup_effects,
};
use crate::lang::ast::{
    BinOp, Block, EffectDecl, EnumDecl, Expr, FnDecl, Item, MatchArm, Pattern, Program, ProofStmt,
    Span, SpecDecl, Stmt, StructDecl, TypeExpr, TypeKind, ZoomChainDecl, ZoomDecl,
};
use crate::lang::debug_zoom::{InferredDebugZoom, infer_debug_zoom};
use crate::lang::parser::parse_program;
use crate::modes::{
    Linearity, Locality, Mode, Uniqueness, check_closure_capture, check_grade_mode_coupling,
    check_in_place_mutation, check_region_escape,
};
use crate::qtt::Grade;
use crate::zoom::{
    EffectBoundary, ModeBoundary, VerifiedZoomChain, VerifiedZoomEdge, ZoomEdge, ZoomError,
    verify_zoom_chain, verify_zoom_edge,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Structured static diagnostic with stable error code and source span.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    pub span: Span,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}: {}", self.code, self.span, self.message)
    }
}

/// Summary of a checked `.qme` function (feeds `qme-viz` and `qme-harness`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckedFn {
    pub name: String,
    pub params: Vec<(String, Grade, Mode)>,
    pub effects: Vec<String>,
    pub bindings: Vec<(String, Grade, Mode)>,
}

/// Complete outcome of checking a `.qme` module.
#[derive(Debug, Clone, Serialize)]
pub struct CheckReport {
    pub diagnostics: Vec<Diagnostic>,
    pub expected_errors: Vec<String>,
    pub effects: Vec<EffectLabel>,
    pub functions: Vec<CheckedFn>,
    pub verified_edges: Vec<VerifiedZoomEdge>,
    pub verified_chains: Vec<VerifiedZoomChain>,
    pub debug_zooms: Vec<InferredDebugZoom>,
}

impl CheckReport {
    pub fn is_ok(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// Parses and statically checks a `.qme` source string.
pub fn check_source(source: &str) -> CheckReport {
    match parse_program(source) {
        Ok(program) => check_program(&program),
        Err(err) => CheckReport {
            diagnostics: vec![Diagnostic {
                code: "E-Parse".to_string(),
                message: err.message,
                span: err.span,
            }],
            expected_errors: Vec::new(),
            effects: Vec::new(),
            functions: Vec::new(),
            verified_edges: Vec::new(),
            verified_chains: Vec::new(),
            debug_zooms: Vec::new(),
        },
    }
}

/// Statically checks a parsed [`Program`].
pub fn check_program(program: &Program) -> CheckReport {
    let mut checker = Checker {
        expected_errors: program.expected_errors.clone(),
        ..Default::default()
    };

    // Pass 1: register effect, struct, enum, and function signature declarations
    for item in &program.items {
        match item {
            Item::Effect(eff) => checker.register_effect(eff),
            Item::Struct(st) => checker.register_struct(st),
            Item::Enum(en) => checker.register_enum(en),
            Item::Fn(func) => {
                checker
                    .fn_ret_secret
                    .insert(func.name.clone(), func.ret_ty.is_secret);
            }
            _ => {}
        }
    }

    // Pass 2: check specs, structs, enums, functions, and zoom edges
    for item in &program.items {
        match item {
            Item::Effect(_) => {}
            Item::Struct(st) => checker.check_struct(st),
            Item::Enum(en) => checker.check_enum(en),
            Item::Spec(spec) => checker.check_spec(spec),
            Item::Fn(func) => checker.check_fn(func),
            Item::Zoom(zoom) => checker.check_zoom(zoom),
            Item::ZoomChain(_) => {}
        }
    }

    // Pass 3: check zoom chains referencing named zoom edges
    for item in &program.items {
        if let Item::ZoomChain(chain) = item {
            checker.check_zoom_chain(chain);
        }
    }

    CheckReport {
        diagnostics: checker.diagnostics,
        expected_errors: checker.expected_errors,
        effects: checker.effects.values().cloned().collect(),
        functions: checker.functions,
        verified_edges: checker.verified_edges,
        verified_chains: checker.verified_chains,
        debug_zooms: checker.debug_zooms,
    }
}

#[derive(Debug, Clone)]
struct Binding {
    name: String,
    grade: Grade,
    mode: Mode,
    universe: Universe,
    cap_effect: Option<String>,
    has_lexical_defer: bool,
    frozen_by_region: usize,
    runtime_uses: usize,
    is_consumed: bool,
    is_secret: bool,
    declared_secret: bool,
}

#[derive(Default)]
struct Checker {
    effects: BTreeMap<String, EffectLabel>,
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
    fn_ret_secret: BTreeMap<String, bool>,
    zoom_edge_defs: BTreeMap<String, ZoomEdge>,
    diagnostics: Vec<Diagnostic>,
    expected_errors: Vec<String>,
    functions: Vec<CheckedFn>,
    verified_edges: Vec<VerifiedZoomEdge>,
    verified_chains: Vec<VerifiedZoomChain>,
    debug_zooms: Vec<InferredDebugZoom>,
    region_freeze_stack: Vec<Vec<String>>,
}

impl Checker {
    fn emit(&mut self, code: &str, message: impl Into<String>, span: Span) {
        self.diagnostics.push(Diagnostic {
            code: code.to_string(),
            message: message.into(),
            span,
        });
    }

    fn register_effect(&mut self, decl: &EffectDecl) {
        let label = EffectLabel::new(decl.name.clone(), decl.cfl, true);
        if self.effects.insert(decl.name.clone(), label).is_some() {
            self.emit(
                "E-Effect-Duplicate",
                format!("duplicate effect declaration `{}`", decl.name),
                decl.span,
            );
        }
    }

    fn register_struct(&mut self, decl: &StructDecl) {
        if self
            .structs
            .insert(decl.name.clone(), decl.clone())
            .is_some()
        {
            self.emit(
                "E-Struct-Duplicate",
                format!("duplicate struct declaration `{}`", decl.name),
                decl.span,
            );
        }
    }

    fn register_enum(&mut self, decl: &EnumDecl) {
        if self.enums.insert(decl.name.clone(), decl.clone()).is_some() {
            self.emit(
                "E-Enum-Duplicate",
                format!("duplicate enum declaration `{}`", decl.name),
                decl.span,
            );
        }
    }

    fn check_struct(&mut self, decl: &StructDecl) {
        let empty_env = BTreeMap::new();
        let mut seen = BTreeSet::new();
        for f in &decl.fields {
            if !seen.insert(f.name.clone()) {
                self.emit(
                    "E-Struct-Field",
                    format!("duplicate field `{}` in struct `{}`", f.name, decl.name),
                    f.span,
                );
            }
            self.check_type_expr(&f.ty, &empty_env, f.span);
        }
    }

    fn check_enum(&mut self, decl: &EnumDecl) {
        let empty_env = BTreeMap::new();
        let mut seen = BTreeSet::new();
        for v in &decl.variants {
            if !seen.insert(v.name.clone()) {
                self.emit(
                    "E-Enum-Variant",
                    format!("duplicate variant `{}` in enum `{}`", v.name, decl.name),
                    v.span,
                );
            }
            for fty in &v.fields {
                self.check_type_expr(fty, &empty_env, v.span);
            }
            if let Some(ref pred) = v.refinement {
                self.check_prop0_expr(
                    pred,
                    &empty_env,
                    &format!("enum variant `{}::{}` refinement", decl.name, v.name),
                );
            }
        }
    }

    fn check_spec(&mut self, spec: &SpecDecl) {
        let empty_env = BTreeMap::new();
        for inv in &spec.invariants {
            self.check_prop0_expr(inv, &empty_env, "spec invariant");
        }
        for pred in &spec.predicates {
            let mut env = BTreeMap::new();
            for p in &pred.params {
                self.check_type_expr(&p.ty, &env, p.span);
                env.insert(
                    p.name.clone(),
                    Binding {
                        name: p.name.clone(),
                        grade: p.grade,
                        mode: p.mode,
                        universe: if p.ty.is_view() {
                            Universe::Obs0
                        } else {
                            Universe::Prop0
                        },
                        cap_effect: p.ty.cap_effect_name().map(str::to_string),
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        is_consumed: false,
                        is_secret: p.is_secret || p.ty.is_secret,
                        declared_secret: p.is_secret || p.ty.is_secret,
                    },
                );
            }
            self.check_prop0_expr(&pred.body, &env, "spec predicate");
        }
        for op in &spec.ops {
            let mut env = BTreeMap::new();
            for p in &op.params {
                if let Err(err) = check_grade_mode_coupling(&p.name, p.grade, p.mode) {
                    self.emit("E-QTT-ModeCoupling", err.to_string(), p.span);
                }
                self.check_type_expr(&p.ty, &env, p.span);
                env.insert(
                    p.name.clone(),
                    Binding {
                        name: p.name.clone(),
                        grade: p.grade,
                        mode: p.mode,
                        universe: if p.ty.is_view() {
                            Universe::Obs0
                        } else {
                            Universe::Exec
                        },
                        cap_effect: p.ty.cap_effect_name().map(str::to_string),
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        is_consumed: false,
                        is_secret: p.is_secret || p.ty.is_secret,
                        declared_secret: p.is_secret || p.ty.is_secret,
                    },
                );
            }
            self.check_type_expr(&op.ret_ty, &env, op.span);
            if let Some(ens) = &op.ensures {
                self.check_prop0_expr(ens, &env, "spec ensures");
            }
        }
    }

    fn check_fn(&mut self, func: &FnDecl) {
        // Validate declared monoidal effect row
        let mut row = EffectRow::empty();
        let mut allowed_effects = BTreeSet::new();
        for eff_name in &func.effects {
            match self.effects.get(eff_name) {
                Some(label) => match row.split_compose(&EffectRow::singleton(label.clone())) {
                    Ok(next) => {
                        row = next;
                        allowed_effects.insert(eff_name.clone());
                    }
                    Err(err) => {
                        self.emit("E-Effect-Row", err.to_string(), func.span);
                    }
                },
                None => {
                    self.emit(
                        "E-Effect-Unknown",
                        format!("unknown effect `{eff_name}` in function `{}`", func.name),
                        func.span,
                    );
                }
            }
        }

        if func.is_comptime {
            if !func.effects.is_empty() {
                self.emit(
                    "E-Comptime-Pure",
                    format!(
                        "`comptime fn {}` must be pure (effect row ζ = ∅), found !({})",
                        func.name,
                        func.effects.join(" + ")
                    ),
                    func.span,
                );
            }
            let dz = infer_debug_zoom(func);
            if dz.obs_probe_count > 0 || func.ret_ty.is_view() {
                self.emit(
                    "E-Comptime-Pure",
                    format!(
                        "`comptime fn {}` cannot contain or return `Obs_0` views/probes (Fire Triangle isolation)",
                        func.name
                    ),
                    func.span,
                );
            }
            if dz.unbounded_loop_count > 0 {
                self.emit(
                    "E-Comptime-Termination",
                    format!(
                        "`comptime fn {}` must satisfy `TS` termination ({} unbounded loop(s) found)",
                        func.name, dz.unbounded_loop_count
                    ),
                    func.span,
                );
            }
        }

        let mut env: BTreeMap<String, Binding> = BTreeMap::new();
        let mut checked_params = Vec::new();
        let mut all_bindings = Vec::new();

        for p in &func.params {
            if let Err(err) = check_grade_mode_coupling(&p.name, p.grade, p.mode) {
                self.emit("E-QTT-ModeCoupling", err.to_string(), p.span);
            }
            self.check_type_expr(&p.ty, &env, p.span);
            let universe = if p.ty.is_view() {
                Universe::Obs0
            } else if p.grade.is_erased() {
                Universe::Prop0
            } else {
                Universe::Exec
            };
            let param_secret = p.is_secret || p.ty.is_secret;
            env.insert(
                p.name.clone(),
                Binding {
                    name: p.name.clone(),
                    grade: p.grade,
                    mode: p.mode,
                    universe,
                    cap_effect: p.ty.cap_effect_name().map(str::to_string),
                    has_lexical_defer: false,
                    frozen_by_region: 0,
                    runtime_uses: 0,
                    is_consumed: false,
                    is_secret: param_secret,
                    declared_secret: param_secret,
                },
            );
            checked_params.push((p.name.clone(), p.grade, p.mode));
            all_bindings.push((p.name.clone(), p.grade, p.mode));
        }

        self.check_type_expr(&func.ret_ty, &env, func.span);

        let ret_universe = if func.ret_ty.is_view() {
            Universe::Obs0
        } else {
            Universe::Exec
        };

        let block_res = self.check_block(
            &func.body,
            &mut env,
            &allowed_effects,
            ret_universe,
            func.ret_ty.mode.locality,
            &mut all_bindings,
            &func.name,
        );

        // Enforce return universe isolation (`Obs_0 -/-> Exec`)
        if let Err(err) = check_universe_flow(
            block_res.universe,
            ret_universe,
            &format!("return value of `{}`", func.name),
        ) {
            self.emit("E-Obs0-Isolation", err.to_string(), func.span);
        }

        // Enforce no `local` escape from function returning `global`
        if let Err(err) = check_region_escape(
            &func.name,
            block_res.mode,
            func.ret_ty.mode.locality,
            &format!("return from `{}`", func.name),
        ) {
            self.emit("E-Local-Escape", err.to_string(), func.span);
        }

        // Enforce QTT linear/once consumption on function exit (must not leak unconsumed `1` / `once` / `Rel`)
        for p in &func.params {
            if let Some(b) = env.get(&p.name) {
                self.check_binding_exit(b, func.span);
            }
        }

        self.functions.push(CheckedFn {
            name: func.name.clone(),
            params: checked_params,
            effects: func.effects.clone(),
            bindings: all_bindings,
        });
        self.debug_zooms.push(infer_debug_zoom(func));
    }

    fn check_binding_exit(&mut self, b: &Binding, span: Span) {
        if b.grade.is_erased() || b.cap_effect.is_some() {
            return;
        }
        let requires_use =
            b.mode.linearity == Linearity::Once || matches!(b.grade, Grade::One | Grade::Rel);
        if requires_use && b.runtime_uses == 0 {
            self.emit(
                "E-QTT-Linearity",
                format!(
                    "linear/once binding `{}` (grade {}, mode {}) was never consumed before scope exit",
                    b.name, b.grade, b.mode
                ),
                span,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_block(
        &mut self,
        block: &Block,
        env: &mut BTreeMap<String, Binding>,
        allowed_effects: &BTreeSet<String>,
        target_universe: Universe,
        target_locality: Locality,
        recorded_bindings: &mut Vec<(String, Grade, Mode)>,
        context_name: &str,
    ) -> ExprInfo {
        let mut local_names = Vec::new();
        let mut last_info = ExprInfo::pure_exec();

        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    name,
                    grade,
                    mode,
                    is_secret,
                    ty,
                    value,
                    span,
                    ..
                } => {
                    if let Err(err) = check_grade_mode_coupling(name, *grade, *mode) {
                        self.emit("E-QTT-ModeCoupling", err.to_string(), *span);
                    }
                    if let Some(t) = ty {
                        self.check_type_expr(t, env, *span);
                    }
                    let binding_universe = if ty.as_ref().is_some_and(|t| t.is_view()) {
                        Universe::Obs0
                    } else if grade.is_erased() {
                        Universe::Prop0
                    } else {
                        Universe::Exec
                    };
                    let val_info = self.check_expr(
                        value,
                        env,
                        allowed_effects,
                        binding_universe,
                        recorded_bindings,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        binding_universe,
                        &format!("let binding `{name}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    // If no explicit type annotation was given, inherit mode/locality from value;
                    // otherwise enforce region locality so a `local` value cannot be laundered as `global`.
                    let mut eff_mode = if ty.is_none() && *mode == Mode::global_shared() {
                        val_info.mode
                    } else {
                        *mode
                    };
                    if let Err(err) = check_region_escape(
                        name,
                        val_info.mode,
                        eff_mode.locality,
                        &format!("let binding `{name}`"),
                    ) {
                        self.emit("E-Local-Escape", err.to_string(), *span);
                        eff_mode.locality = Locality::Local;
                    }
                    let cap_effect = ty
                        .as_ref()
                        .and_then(|t| t.cap_effect_name().map(str::to_string))
                        .or(val_info.cap_effect);
                    let declared_secret = *is_secret || ty.as_ref().is_some_and(|t| t.is_secret);
                    let eff_secret = declared_secret || val_info.is_secret;
                    let binding = Binding {
                        name: name.clone(),
                        grade: *grade,
                        mode: eff_mode,
                        universe: binding_universe,
                        cap_effect,
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        is_consumed: false,
                        is_secret: eff_secret,
                        declared_secret,
                    };
                    env.insert(name.clone(), binding);
                    local_names.push((name.clone(), *span));
                    recorded_bindings.push((name.clone(), *grade, eff_mode));
                }
                Stmt::LetTuple {
                    bindings,
                    grade,
                    mode,
                    is_secret,
                    ty,
                    value,
                    span,
                    ..
                } => {
                    if let Some(t) = ty {
                        self.check_type_expr(t, env, *span);
                    }
                    let binding_universe = if ty.as_ref().is_some_and(|t| t.is_view()) {
                        Universe::Obs0
                    } else if grade.is_erased() {
                        Universe::Prop0
                    } else {
                        Universe::Exec
                    };
                    let val_info = self.check_expr(
                        value,
                        env,
                        allowed_effects,
                        binding_universe,
                        recorded_bindings,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        binding_universe,
                        "tuple destructuring binding",
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    let mut eff_mode = if ty.is_none() && *mode == Mode::global_shared() {
                        val_info.mode
                    } else {
                        *mode
                    };
                    if let Err(err) = check_region_escape(
                        "tuple",
                        val_info.mode,
                        eff_mode.locality,
                        "tuple destructuring binding",
                    ) {
                        self.emit("E-Local-Escape", err.to_string(), *span);
                        eff_mode.locality = Locality::Local;
                    }
                    let declared_secret = *is_secret || ty.as_ref().is_some_and(|t| t.is_secret);
                    let eff_secret = declared_secret || val_info.is_secret;
                    for tb in bindings {
                        if tb.name == "_" {
                            continue;
                        }
                        if let Err(err) = check_grade_mode_coupling(&tb.name, *grade, eff_mode) {
                            self.emit("E-QTT-ModeCoupling", err.to_string(), tb.span);
                        }
                        env.insert(
                            tb.name.clone(),
                            Binding {
                                name: tb.name.clone(),
                                grade: *grade,
                                mode: eff_mode,
                                universe: binding_universe,
                                cap_effect: None,
                                has_lexical_defer: false,
                                frozen_by_region: 0,
                                runtime_uses: 0,
                                is_consumed: false,
                                is_secret: eff_secret,
                                declared_secret,
                            },
                        );
                        local_names.push((tb.name.clone(), tb.span));
                        recorded_bindings.push((tb.name.clone(), *grade, eff_mode));
                    }
                }
                Stmt::Assign { name, value, span } => {
                    if env.get(name).is_some_and(|b| b.frozen_by_region > 0) {
                        self.emit(
                            "E-Mode-BorrowFrozen",
                            format!(
                                "cannot mutate `{name}` while it is borrowed inside an active `region`"
                            ),
                            *span,
                        );
                    }
                    let val_info = self.check_expr(
                        value,
                        env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        Universe::Exec,
                        &format!("assignment to `{name}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let Some(b) = env.get_mut(name) {
                        b.is_consumed = false;
                        b.is_secret = b.declared_secret || val_info.is_secret;
                    }
                }
                Stmt::IndexAssign {
                    target,
                    index,
                    value,
                    span,
                } => {
                    if let Some(b) = env.get(target).cloned() {
                        if b.frozen_by_region > 0 {
                            self.emit(
                                "E-Mode-BorrowFrozen",
                                format!(
                                    "cannot mutate `{target}[...]` while `{target}` is borrowed inside an active `region`"
                                ),
                                *span,
                            );
                        }
                        if b.universe == Universe::Obs0 {
                            if let Err(err) = check_universe_flow(
                                b.universe,
                                Universe::Exec,
                                &format!("index assignment on `{target}`"),
                            ) {
                                self.emit("E-Obs0-Isolation", err.to_string(), *span);
                            }
                        } else if b.grade.is_erased() {
                            self.emit(
                                "E-QTT-ZeroLeak",
                                format!(
                                    "grade-0 binding `{target}` cannot be mutated in runtime `Exec` context"
                                ),
                                *span,
                            );
                        }
                        if let Err(err) = check_in_place_mutation(target, b.mode) {
                            self.emit("E-Mode-AliasedMutation", err.to_string(), *span);
                        }
                    }
                    let idx_info = self.check_expr(
                        index,
                        env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                    );
                    if let Err(err) =
                        check_universe_flow(idx_info.universe, Universe::Exec, "index assignment subscript")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if idx_info.is_secret {
                        self.emit(
                            "E-CT-SecretIndex",
                            format!(
                                "cannot index-assign `{target}[...]` using a `secret` index (cache-timing side-channel leak)"
                            ),
                            index.span(),
                        );
                    }
                    let val_info = self.check_expr(
                        value,
                        env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        Universe::Exec,
                        &format!("index assignment value into `{target}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let Some(b) = env.get_mut(target) {
                        b.runtime_uses += 1;
                        b.is_consumed = false;
                        if val_info.is_secret {
                            b.is_secret = true;
                        }
                    }
                }
                Stmt::Return { value, span } => {
                    let info = self.check_expr(
                        value,
                        env,
                        allowed_effects,
                        target_universe,
                        recorded_bindings,
                    );
                    if let Err(err) = check_universe_flow(
                        info.universe,
                        target_universe,
                        &format!("return inside `{context_name}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let Err(err) = check_region_escape(
                        &value.to_string(),
                        info.mode,
                        target_locality,
                        &format!("return inside `{context_name}`"),
                    ) {
                        self.emit("E-Local-Escape", err.to_string(), *span);
                    }
                    last_info = info;
                }
                Stmt::Defer {
                    binding,
                    cleanup,
                    body,
                    span,
                } => {
                    if !env.contains_key(binding) {
                        self.emit(
                            "E-Scope-Unknown",
                            format!("`defer` references unknown binding `{binding}`"),
                            *span,
                        );
                    }

                    // Gap 3: verify cleanup body performs ONLY pure (∅) or LinearOneShot effects
                    let cleanup_effects = self.collect_expr_effects(cleanup, env);
                    if let Err(err) = check_defer_cleanup_effects(binding, &cleanup_effects) {
                        self.emit("E-CFL-Violation", err.to_string(), *span);
                    }

                    // Typecheck cleanup expression in a cloned snapshot so normal-path linearity is checked independently
                    let mut cleanup_env = env.clone();
                    let _ = self.check_expr(
                        cleanup,
                        &mut cleanup_env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                    );

                    // Mark ONLY this specific binding as lexically deferred inside `body` (no coarse scope flag!)
                    let prev_defer = env.get(binding).map(|b| b.has_lexical_defer);
                    if let Some(b) = env.get_mut(binding) {
                        b.has_lexical_defer = true;
                    }
                    last_info = self.check_block(
                        body,
                        env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        recorded_bindings,
                        context_name,
                    );
                    if let (Some(b), Some(old)) = (env.get_mut(binding), prev_defer) {
                        b.has_lexical_defer = old;
                    }
                }
                Stmt::For {
                    var,
                    start,
                    end,
                    body,
                    span,
                    ..
                } => {
                    for (label, expr) in [("for range start", start), ("for range end", end)] {
                        let info = self.check_expr(
                            expr,
                            env,
                            allowed_effects,
                            Universe::Exec,
                            recorded_bindings,
                        );
                        if let Err(err) = check_universe_flow(info.universe, Universe::Exec, label)
                        {
                            self.emit("E-Obs0-Isolation", err.to_string(), *span);
                        }
                        if info.is_secret {
                            self.emit(
                                "E-CT-SecretBranch",
                                format!(
                                    "cannot use a `secret` value in {label} (timing side-channel leak)"
                                ),
                                *span,
                            );
                        }
                    }
                    let prev = env.insert(
                        var.clone(),
                        Binding {
                            name: var.clone(),
                            grade: Grade::Omega,
                            mode: Mode::global_shared(),
                            universe: Universe::Exec,
                            cap_effect: None,
                            has_lexical_defer: false,
                            frozen_by_region: 0,
                            runtime_uses: 0,
                            is_consumed: false,
                            is_secret: false,
                            declared_secret: false,
                        },
                    );
                    recorded_bindings.push((var.clone(), Grade::Omega, Mode::global_shared()));
                    let _ = self.check_block(
                        body,
                        env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        recorded_bindings,
                        context_name,
                    );
                    match prev {
                        Some(old) => {
                            env.insert(var.clone(), old);
                        }
                        None => {
                            env.remove(var);
                        }
                    }
                }
                Stmt::While { cond, body, span } => {
                    let cond_info = self.check_expr(
                        cond,
                        env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                    );
                    if let Err(err) = check_universe_flow(
                        cond_info.universe,
                        Universe::Exec,
                        "while loop condition",
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if cond_info.is_secret {
                        self.emit(
                            "E-CT-SecretBranch",
                            "cannot loop (`while`) on a `secret` condition (timing side-channel leak)",
                            *span,
                        );
                    }
                    let _ = self.check_block(
                        body,
                        env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        recorded_bindings,
                        context_name,
                    );
                }
                Stmt::Loop { body, .. } => {
                    let _ = self.check_block(
                        body,
                        env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        recorded_bindings,
                        context_name,
                    );
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_block,
                    span,
                } => {
                    let cond_info = self.check_expr(
                        cond,
                        env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                    );
                    if let Err(err) =
                        check_universe_flow(cond_info.universe, Universe::Exec, "if condition")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if cond_info.is_secret {
                        self.emit(
                            "E-CT-SecretBranch",
                            "cannot branch (`if`) on a `secret` condition (timing side-channel leak; use branchless masks or `declassify_ct`)",
                            *span,
                        );
                    }
                    let mut then_env = env.clone();
                    let _ = self.check_block(
                        then_block,
                        &mut then_env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        recorded_bindings,
                        context_name,
                    );
                    if let Some(eb) = else_block {
                        let mut else_env = env.clone();
                        let _ = self.check_block(
                            eb,
                            &mut else_env,
                            allowed_effects,
                            target_universe,
                            target_locality,
                            recorded_bindings,
                            context_name,
                        );
                        // Merge usage counts and secret taint conservatively across branches
                        for (k, b) in env.iter_mut() {
                            let tu = then_env.get(k).map_or(b.runtime_uses, |x| x.runtime_uses);
                            let eu = else_env.get(k).map_or(b.runtime_uses, |x| x.runtime_uses);
                            b.runtime_uses = tu.max(eu);
                            let tc = then_env.get(k).is_some_and(|x| x.is_consumed);
                            let ec = else_env.get(k).is_some_and(|x| x.is_consumed);
                            b.is_consumed = tc && ec;
                            let ts = then_env.get(k).is_some_and(|x| x.is_secret);
                            let es = else_env.get(k).is_some_and(|x| x.is_secret);
                            b.is_secret = b.is_secret || ts || es;
                        }
                    } else {
                        for (k, b) in env.iter_mut() {
                            if let Some(tb) = then_env.get(k) {
                                b.runtime_uses = b.runtime_uses.max(tb.runtime_uses);
                                b.is_secret = b.is_secret || tb.is_secret;
                            }
                        }
                    }
                }
                Stmt::ProofBlock { stmts, .. } => {
                    for ps in stmts {
                        match ps {
                            ProofStmt::Decreases(expr, _) => {
                                self.check_prop0_expr(expr, env, "proof decreases measure");
                            }
                            ProofStmt::Assert(expr, _) => {
                                self.check_prop0_expr(expr, env, "proof assert");
                            }
                            ProofStmt::DefEq { lhs, rhs, .. } => {
                                self.check_prop0_expr(lhs, env, "proof defeq lhs");
                                self.check_prop0_expr(rhs, env, "proof defeq rhs");
                            }
                        }
                    }
                }
                Stmt::ObsBlock { exprs, .. } => {
                    // Obs_0 observational block: reads bindings at Grade 0 without consuming them
                    let mut obs_env = env.clone();
                    for expr in exprs {
                        let _ = self.check_expr(
                            expr,
                            &mut obs_env,
                            allowed_effects,
                            Universe::Obs0,
                            recorded_bindings,
                        );
                    }
                }
                Stmt::Expr { expr, .. } => {
                    last_info = self.check_expr(
                        expr,
                        env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                    );
                }
            }
        }

        if let Some(tail) = &block.tail_expr {
            last_info =
                self.check_expr(tail, env, allowed_effects, target_universe, recorded_bindings);
        }

        for (name, span) in local_names.into_iter().rev() {
            if let Some(b) = env.remove(&name) {
                self.check_binding_exit(&b, span);
            }
        }

        last_info
    }

    fn check_expr(
        &mut self,
        expr: &Expr,
        env: &mut BTreeMap<String, Binding>,
        allowed_effects: &BTreeSet<String>,
        ctx_universe: Universe,
        recorded_bindings: &mut Vec<(String, Grade, Mode)>,
    ) -> ExprInfo {
        match expr {
            Expr::Unit(_) | Expr::Int(_, _) | Expr::Bool(_, _) => ExprInfo::pure_exec(),
            Expr::Var(name, span) => {
                if let Some(b) = env.get_mut(name) {
                    if ctx_universe == Universe::Exec {
                        if b.universe == Universe::Obs0 {
                            return ExprInfo {
                                universe: Universe::Obs0,
                                mode: b.mode,
                                cap_effect: b.cap_effect.clone(),
                                is_secret: b.is_secret,
                            };
                        }
                        if b.grade.is_erased() {
                            self.emit(
                                "E-QTT-ZeroLeak",
                                format!(
                                    "grade-0 binding `{name}` cannot be used in runtime `Exec` context (0 <= 1 is FALSE)"
                                ),
                                *span,
                            );
                        } else if b.cap_effect.is_none() {
                            let single_use = b.mode.linearity == Linearity::Once
                                || matches!(b.grade, Grade::One | Grade::Aff);
                            if single_use && b.is_consumed {
                                self.emit(
                                    "E-QTT-Linearity",
                                    format!(
                                        "linear/once binding `{name}` (grade {}, mode {}) used more than once",
                                        b.grade, b.mode
                                    ),
                                    *span,
                                );
                            }
                            b.runtime_uses += 1;
                            if single_use {
                                b.is_consumed = true;
                            }
                        }
                    }
                    ExprInfo {
                        universe: b.universe,
                        mode: b.mode,
                        cap_effect: b.cap_effect.clone(),
                        is_secret: b.is_secret,
                    }
                } else {
                    ExprInfo::pure_exec()
                }
            }
            Expr::Binary { op, lhs, rhs, span } => {
                let l = self.check_expr(lhs, env, allowed_effects, ctx_universe, recorded_bindings);
                let r = self.check_expr(rhs, env, allowed_effects, ctx_universe, recorded_bindings);
                if ctx_universe == Universe::Exec {
                    for (side, u) in [("lhs", l.universe), ("rhs", r.universe)] {
                        if let Err(err) = check_universe_flow(u, Universe::Exec, side) {
                            self.emit("E-Obs0-Isolation", err.to_string(), *span);
                        }
                    }
                    if matches!(op, BinOp::Div | BinOp::Rem) && (l.is_secret || r.is_secret) {
                        self.emit(
                            "E-CT-VarTimeOp",
                            format!(
                                "variable-time operator `{op}` cannot be applied to a `secret` operand (timing side-channel leak)"
                            ),
                            *span,
                        );
                    }
                }
                ExprInfo {
                    universe: Universe::Exec,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: l.is_secret || r.is_secret,
                }
            }
            Expr::Unary { operand, span, .. } => {
                let info =
                    self.check_expr(operand, env, allowed_effects, ctx_universe, recorded_bindings);
                if ctx_universe == Universe::Exec
                    && let Err(err) = check_universe_flow(info.universe, Universe::Exec, "unary op")
                {
                    self.emit("E-Obs0-Isolation", err.to_string(), *span);
                }
                ExprInfo {
                    universe: Universe::Exec,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: info.is_secret,
                }
            }
            Expr::Call { callee, args, span } => {
                let mut seen_unique_args: BTreeSet<String> = BTreeSet::new();
                let mut any_arg_secret = false;
                for arg in args {
                    if ctx_universe == Universe::Exec
                        && let Expr::Var(name, arg_span) = arg
                        && let Some(b) = env.get(name)
                        && b.mode.uniqueness == Uniqueness::Unique
                        && b.cap_effect.is_none()
                        && !b.grade.is_erased()
                        && !seen_unique_args.insert(name.clone())
                    {
                        self.emit(
                            "E-Mode-UniqueAlias",
                            format!(
                                "unique binding `{name}` cannot be passed multiple times in the same call (simultaneous unique aliasing)"
                            ),
                            *arg_span,
                        );
                    }
                    let a_info = self.check_expr(
                        arg,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                    );
                    if a_info.is_secret {
                        any_arg_secret = true;
                    }
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(a_info.universe, Universe::Exec, "call argument")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                }
                // `declassify_ct(expr)` is the ONLY way to clear `is_secret` back to public (`false`).
                let is_secret = if callee == "declassify_ct" {
                    false
                } else {
                    any_arg_secret || self.fn_ret_secret.get(callee).copied().unwrap_or(false)
                };
                ExprInfo {
                    universe: Universe::Exec,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret,
                }
            }
            Expr::MethodCall {
                receiver,
                method,
                args,
                span,
            } => {
                let recv_info = if let Expr::Var(rname, rspan) = receiver.as_ref() {
                    if matches!(method.as_str(), "borrow" | "borrow_head" | "read" | "get" | "len")
                    {
                        // Non-consuming borrow/read inspection — still MUST enforce Grade-0 non-promotability & Obs_0 isolation!
                        let info = if let Some(b) = env.get(rname) {
                            if ctx_universe == Universe::Exec {
                                if b.universe == Universe::Obs0 {
                                    if let Err(err) = check_universe_flow(
                                        b.universe,
                                        Universe::Exec,
                                        &format!("method receiver `{rname}`"),
                                    ) {
                                        self.emit("E-Obs0-Isolation", err.to_string(), *rspan);
                                    }
                                } else if b.grade.is_erased() {
                                    self.emit(
                                        "E-QTT-ZeroLeak",
                                        format!(
                                            "grade-0 binding `{rname}` cannot be used in runtime `Exec` context (0 <= 1 is FALSE)"
                                        ),
                                        *rspan,
                                    );
                                }
                            }
                            ExprInfo {
                                universe: b.universe,
                                mode: b.mode,
                                cap_effect: b.cap_effect.clone(),
                                is_secret: b.is_secret,
                            }
                        } else {
                            ExprInfo::pure_exec()
                        };
                        if matches!(method.as_str(), "borrow" | "borrow_head")
                            && ctx_universe == Universe::Exec
                            && let Some(frame) = self.region_freeze_stack.last_mut()
                            && let Some(b) = env.get_mut(rname)
                        {
                            b.frozen_by_region += 1;
                            frame.push(rname.clone());
                        }
                        info
                    } else {
                        if matches!(
                            method.as_str(),
                            "set_inplace" | "write_inplace" | "push_inplace"
                        ) && env.get(rname).is_some_and(|b| b.frozen_by_region > 0)
                        {
                            self.emit(
                                "E-Mode-BorrowFrozen",
                                format!(
                                    "cannot mutate `{rname}` via `.{method}` while it is borrowed inside an active `region`"
                                ),
                                *span,
                            );
                        }
                        self.check_expr(
                            receiver,
                            env,
                            allowed_effects,
                            ctx_universe,
                            recorded_bindings,
                        )
                    }
                } else {
                    self.check_expr(
                        receiver,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                    )
                };

                if ctx_universe == Universe::Exec
                    && let Err(err) =
                        check_universe_flow(recv_info.universe, Universe::Exec, "method receiver")
                {
                    self.emit("E-Obs0-Isolation", err.to_string(), *span);
                }

                // In-place mutation / Perceus reuse requires `unique` mode!
                if matches!(
                    method.as_str(),
                    "set_inplace" | "write_inplace" | "push_inplace"
                ) && let Err(err) = check_in_place_mutation(&receiver.to_string(), recv_info.mode)
                {
                    self.emit("E-Mode-AliasedMutation", err.to_string(), *span);
                }

                let mut any_arg_secret = false;
                for (arg_idx, arg) in args.iter().enumerate() {
                    let a_info = self.check_expr(
                        arg,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                    );
                    if a_info.is_secret {
                        any_arg_secret = true;
                        if ctx_universe == Universe::Exec
                            && arg_idx == 0
                            && matches!(method.as_str(), "get" | "set_inplace" | "write_inplace")
                        {
                            self.emit(
                                "E-CT-SecretIndex",
                                format!(
                                    "cannot call `.{method}` with a `secret` index (cache-timing side-channel leak)"
                                ),
                                arg.span(),
                            );
                        }
                    }
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(a_info.universe, Universe::Exec, "method argument")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                }

                let out_secret = if method == "len" {
                    false
                } else {
                    recv_info.is_secret || any_arg_secret
                };

                if matches!(method.as_str(), "borrow" | "borrow_head") {
                    ExprInfo {
                        universe: Universe::Exec,
                        mode: Mode::new(Uniqueness::Aliased, Linearity::Many, Locality::Local),
                        cap_effect: None,
                        is_secret: recv_info.is_secret,
                    }
                } else if matches!(
                    method.as_str(),
                    "set_inplace" | "write_inplace" | "push_inplace"
                ) {
                    ExprInfo {
                        universe: Universe::Exec,
                        mode: recv_info.mode,
                        cap_effect: None,
                        is_secret: out_secret,
                    }
                } else {
                    ExprInfo {
                        universe: Universe::Exec,
                        mode: Mode::global_shared(),
                        cap_effect: None,
                        is_secret: out_secret,
                    }
                }
            }
            Expr::Field { base, span, .. } => {
                if let Expr::Var(bname, bspan) = base.as_ref() {
                    if let Some(b) = env.get(bname) {
                        if ctx_universe == Universe::Exec {
                            if b.universe == Universe::Obs0 {
                                if let Err(err) = check_universe_flow(
                                    b.universe,
                                    Universe::Exec,
                                    &format!("field access on `{bname}`"),
                                ) {
                                    self.emit("E-Obs0-Isolation", err.to_string(), *bspan);
                                }
                            } else if b.grade.is_erased() {
                                self.emit(
                                    "E-QTT-ZeroLeak",
                                    format!(
                                        "grade-0 binding `{bname}` cannot be used in runtime `Exec` context (0 <= 1 is FALSE)"
                                    ),
                                    *bspan,
                                );
                            }
                        }
                        ExprInfo {
                            universe: b.universe,
                            mode: Mode::global_shared(),
                            cap_effect: None,
                            is_secret: b.is_secret,
                        }
                    } else {
                        ExprInfo::pure_exec()
                    }
                } else {
                    let info =
                        self.check_expr(base, env, allowed_effects, ctx_universe, recorded_bindings);
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(info.universe, Universe::Exec, "field base")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    info
                }
            }
            Expr::Index { base, index, span } => {
                let b_info =
                    self.check_expr(base, env, allowed_effects, ctx_universe, recorded_bindings);
                let i_info =
                    self.check_expr(index, env, allowed_effects, ctx_universe, recorded_bindings);
                if ctx_universe == Universe::Exec {
                    for (side, u) in [
                        ("index base", b_info.universe),
                        ("index subscript", i_info.universe),
                    ] {
                        if let Err(err) = check_universe_flow(u, Universe::Exec, side) {
                            self.emit("E-Obs0-Isolation", err.to_string(), *span);
                        }
                    }
                    if i_info.is_secret {
                        self.emit(
                            "E-CT-SecretIndex",
                            "cannot index array using a `secret` index (cache-timing side-channel leak)",
                            index.span(),
                        );
                    }
                }
                let max_u = if matches!(b_info.universe, Universe::Obs0)
                    || matches!(i_info.universe, Universe::Obs0)
                {
                    Universe::Obs0
                } else {
                    Universe::Exec
                };
                ExprInfo {
                    universe: max_u,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: b_info.is_secret || i_info.is_secret,
                }
            }
            Expr::Tuple(elems, span) => {
                let mut joined_mode =
                    Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global);
                let mut joined_universe = ctx_universe;
                let mut any_secret = false;
                for e in elems {
                    let info =
                        self.check_expr(e, env, allowed_effects, ctx_universe, recorded_bindings);
                    joined_mode = joined_mode.join(info.mode);
                    any_secret |= info.is_secret;
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(info.universe, Universe::Exec, "tuple element")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if matches!(info.universe, Universe::Obs0) {
                        joined_universe = Universe::Obs0;
                    } else if matches!(info.universe, Universe::Prop0)
                        && matches!(joined_universe, Universe::Exec)
                    {
                        joined_universe = Universe::Prop0;
                    }
                }
                ExprInfo {
                    universe: joined_universe,
                    mode: joined_mode,
                    cap_effect: None,
                    is_secret: any_secret,
                }
            }
            Expr::ArrayLit(elems, span) => {
                let mut joined_locality = Locality::Global;
                let mut joined_universe = ctx_universe;
                let mut any_secret = false;
                for e in elems {
                    let info =
                        self.check_expr(e, env, allowed_effects, ctx_universe, recorded_bindings);
                    if info.mode.locality == Locality::Local {
                        joined_locality = Locality::Local;
                    }
                    any_secret |= info.is_secret;
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(info.universe, Universe::Exec, "array literal element")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if matches!(info.universe, Universe::Obs0) {
                        joined_universe = Universe::Obs0;
                    } else if matches!(info.universe, Universe::Prop0)
                        && matches!(joined_universe, Universe::Exec)
                    {
                        joined_universe = Universe::Prop0;
                    }
                }
                ExprInfo {
                    universe: joined_universe,
                    mode: Mode::new(Uniqueness::Aliased, Linearity::Many, joined_locality),
                    cap_effect: None,
                    is_secret: any_secret,
                }
            }
            Expr::StructLit { name, fields, span } => {
                if let Some(decl) = self.structs.get(name).cloned() {
                    let expected: BTreeSet<&str> =
                        decl.fields.iter().map(|f| f.name.as_str()).collect();
                    let mut provided = BTreeSet::new();
                    for (fname, _) in fields {
                        if !expected.contains(fname.as_str()) {
                            self.emit(
                                "E-Struct-Field",
                                format!("unknown field `{fname}` in struct literal `{name}`"),
                                *span,
                            );
                        }
                        if !provided.insert(fname.as_str()) {
                            self.emit(
                                "E-Struct-Field",
                                format!("duplicate field `{fname}` in struct literal `{name}`"),
                                *span,
                            );
                        }
                    }
                    for req in &expected {
                        if !provided.contains(req) {
                            self.emit(
                                "E-Struct-Field",
                                format!("missing field `{req}` in struct literal `{name}`"),
                                *span,
                            );
                        }
                    }
                }
                let mut seen_unique: BTreeSet<String> = BTreeSet::new();
                let mut joined_locality = Locality::Global;
                let mut joined_universe = ctx_universe;
                let mut any_secret = false;
                for (_, fexpr) in fields {
                    if ctx_universe == Universe::Exec
                        && let Expr::Var(vname, vspan) = fexpr
                        && let Some(b) = env.get(vname)
                        && b.mode.uniqueness == Uniqueness::Unique
                        && b.cap_effect.is_none()
                        && !b.grade.is_erased()
                        && !seen_unique.insert(vname.clone())
                    {
                        self.emit(
                            "E-Mode-UniqueAlias",
                            format!(
                                "unique binding `{vname}` cannot be placed into multiple fields of `{name}`"
                            ),
                            *vspan,
                        );
                    }
                    let info = self.check_expr(
                        fexpr,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                    );
                    if info.mode.locality == Locality::Local {
                        joined_locality = Locality::Local;
                    }
                    any_secret |= info.is_secret;
                    if ctx_universe == Universe::Exec
                        && let Err(err) = check_universe_flow(
                            info.universe,
                            Universe::Exec,
                            &format!("struct `{name}` field"),
                        )
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if matches!(info.universe, Universe::Obs0) {
                        joined_universe = Universe::Obs0;
                    }
                }
                ExprInfo {
                    universe: joined_universe,
                    mode: Mode::new(Uniqueness::Aliased, Linearity::Many, joined_locality),
                    cap_effect: None,
                    is_secret: any_secret,
                }
            }
            Expr::Match {
                scrutinee,
                arms,
                span,
            } => {
                let scrut_info = self.check_expr(
                    scrutinee,
                    env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                );
                if ctx_universe == Universe::Exec {
                    if let Err(err) =
                        check_universe_flow(scrut_info.universe, Universe::Exec, "match scrutinee")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if scrut_info.is_secret {
                        self.emit(
                            "E-CT-SecretBranch",
                            "cannot `match` on a `secret` value (timing side-channel leak; use branchless masks or `declassify_ct`)",
                            *span,
                        );
                    }
                }
                self.check_match_exhaustiveness(arms, *span);

                let mut joined_universe = Universe::Exec;
                let mut joined_locality = Locality::Global;
                let mut any_secret = false;
                let mut arm_envs = Vec::with_capacity(arms.len());

                for arm in arms {
                    let mut arm_env = env.clone();
                    bind_pattern_vars(
                        &arm.pattern,
                        &mut arm_env,
                        scrut_info.is_secret,
                        scrut_info.mode.locality,
                        recorded_bindings,
                    );
                    if let Some(guard) = &arm.guard {
                        let g_info = self.check_expr(
                            guard,
                            &mut arm_env,
                            allowed_effects,
                            ctx_universe,
                            recorded_bindings,
                        );
                        if ctx_universe == Universe::Exec {
                            if let Err(err) = check_universe_flow(
                                g_info.universe,
                                Universe::Exec,
                                "match guard",
                            ) {
                                self.emit("E-Obs0-Isolation", err.to_string(), guard.span());
                            }
                            if g_info.is_secret {
                                self.emit(
                                    "E-CT-SecretBranch",
                                    "cannot use a `secret` value in a `match` guard (timing side-channel leak)",
                                    guard.span(),
                                );
                            }
                        }
                    }
                    let body_info = self.check_expr(
                        &arm.body,
                        &mut arm_env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                    );
                    if matches!(body_info.universe, Universe::Obs0) {
                        joined_universe = Universe::Obs0;
                    } else if matches!(body_info.universe, Universe::Prop0)
                        && matches!(joined_universe, Universe::Exec)
                    {
                        joined_universe = Universe::Prop0;
                    }
                    if body_info.mode.locality == Locality::Local {
                        joined_locality = Locality::Local;
                    }
                    any_secret |= body_info.is_secret;
                    arm_envs.push(arm_env);
                }

                if !arm_envs.is_empty() {
                    for (k, b) in env.iter_mut() {
                        let max_uses = arm_envs
                            .iter()
                            .filter_map(|ae| ae.get(k).map(|x| x.runtime_uses))
                            .max()
                            .unwrap_or(b.runtime_uses);
                        b.runtime_uses = b.runtime_uses.max(max_uses);
                        let all_consumed = arm_envs
                            .iter()
                            .all(|ae| ae.get(k).is_some_and(|x| x.is_consumed));
                        b.is_consumed = all_consumed;
                        let any_arm_secret = arm_envs
                            .iter()
                            .any(|ae| ae.get(k).is_some_and(|x| x.is_secret));
                        b.is_secret = b.is_secret || any_arm_secret;
                    }
                }

                ExprInfo {
                    universe: joined_universe,
                    mode: Mode::new(Uniqueness::Aliased, Linearity::Many, joined_locality),
                    cap_effect: None,
                    is_secret: any_secret,
                }
            }
            Expr::Region { name, body, span } => {
                self.region_freeze_stack.push(Vec::new());
                let info = self.check_block(
                    body,
                    env,
                    allowed_effects,
                    ctx_universe,
                    Locality::Global,
                    recorded_bindings,
                    &format!("region `{name}`"),
                );
                if let Some(frozen_names) = self.region_freeze_stack.pop() {
                    for fname in frozen_names {
                        if let Some(b) = env.get_mut(&fname) {
                            b.frozen_by_region = b.frozen_by_region.saturating_sub(1);
                        }
                    }
                }
                if let Err(err) = check_region_escape(
                    name,
                    info.mode,
                    Locality::Global,
                    &format!("exiting region `{name}`"),
                ) {
                    self.emit("E-Local-Escape", err.to_string(), *span);
                }
                ExprInfo {
                    universe: info.universe,
                    mode: Mode::new(info.mode.uniqueness, info.mode.linearity, Locality::Global),
                    cap_effect: None,
                    is_secret: info.is_secret,
                }
            }
            Expr::Provide {
                cap_name,
                effect_name,
                body,
                span,
            } => {
                if !self.effects.contains_key(effect_name) {
                    self.emit(
                        "E-Effect-Unknown",
                        format!("`provide` references unknown effect `{effect_name}`"),
                        *span,
                    );
                }
                let mut inner_allowed = allowed_effects.clone();
                inner_allowed.insert(effect_name.clone());
                let prev = env.insert(
                    cap_name.clone(),
                    Binding {
                        name: cap_name.clone(),
                        grade: Grade::Omega,
                        mode: Mode::global_shared(),
                        universe: Universe::Exec,
                        cap_effect: Some(effect_name.clone()),
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        is_consumed: false,
                        is_secret: false,
                        declared_secret: false,
                    },
                );
                let info = self.check_block(
                    body,
                    env,
                    &inner_allowed,
                    ctx_universe,
                    Locality::Global,
                    recorded_bindings,
                    &format!("provide {effect_name}"),
                );
                match prev {
                    Some(old) => {
                        env.insert(cap_name.clone(), old);
                    }
                    None => {
                        env.remove(cap_name);
                    }
                }
                info
            }
            Expr::Perform {
                cap,
                op: _,
                args,
                span,
            } => {
                for arg in args {
                    let a_info =
                        self.check_expr(arg, env, allowed_effects, ctx_universe, recorded_bindings);
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(a_info.universe, Universe::Exec, "perform argument")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                }
                let eff_name = env.get(cap).and_then(|b| b.cap_effect.clone());
                match eff_name {
                    Some(eff) => {
                        if !allowed_effects.contains(&eff) {
                            self.emit(
                                "E-Effect-Unhandled",
                                format!(
                                    "effect `{eff}` performed via `{cap}` is not in function effect row or enclosing `provide`"
                                ),
                                *span,
                            );
                        }
                        if let Some(label) = self.effects.get(&eff).cloned() {
                            // Live Crack A: aborting after consuming a `defer`-protected linear/once binding
                            // would double-consume it when the deferred cleanup fires.
                            if label.cfl == ControlFlowLinearity::AbortiveOneShot {
                                for b in env.values() {
                                    if b.has_lexical_defer && b.is_consumed {
                                        self.emit(
                                            "E-CFL-Violation",
                                            format!(
                                                "deferred linear/once binding `{}` was already consumed before abortive effect `{eff}` (firing `defer` would double-consume it)",
                                                b.name
                                            ),
                                            *span,
                                        );
                                    }
                                }
                            }
                            // Build Δ_live: all non-consumed, non-capability live bindings in scope
                            let live: Vec<LiveBinding> = env
                                .values()
                                .filter(|b| b.name != *cap && b.cap_effect.is_none() && !b.is_consumed)
                                .map(|b| {
                                    LiveBinding::new(
                                        b.name.clone(),
                                        b.mode,
                                        b.grade,
                                        b.has_lexical_defer,
                                    )
                                })
                                .collect();
                            if let Err(err) = check_continuation_capture(label.cfl, &live) {
                                self.emit("E-CFL-Violation", err.to_string(), *span);
                            }
                        }
                    }
                    None => {
                        self.emit(
                            "E-Effect-BadCap",
                            format!("`perform {cap}...` requires a `Cap<Effect>` capability binding"),
                            *span,
                        );
                    }
                }
                ExprInfo::pure_exec()
            }
            Expr::Closure {
                mode,
                params,
                body,
                span,
            } => {
                let mut bound: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
                let mut free_vars = BTreeSet::new();
                collect_free_vars(body, &mut bound, &mut free_vars);

                let captured_owned: Vec<(String, Grade, Mode)> = free_vars
                    .iter()
                    .filter_map(|v| {
                        env.get(v)
                            .filter(|b| b.cap_effect.is_none() && !b.is_consumed)
                            .map(|b| (b.name.clone(), b.grade, b.mode))
                    })
                    .collect();
                let captured_refs: Vec<(&str, Grade, Mode)> = captured_owned
                    .iter()
                    .map(|(n, g, m)| (n.as_str(), *g, *m))
                    .collect();

                // Gap 1: hardened skew-semiring closure capture (`many` rejects once, unique, AND non-omega grades!)
                if let Err(err) = check_closure_capture(*mode, &captured_refs) {
                    self.emit("E-Mode-Capture", err.to_string(), *span);
                }

                // Mark captured single-use bindings as consumed by the closure
                for (n, _, _) in &captured_owned {
                    if let Some(b) = env.get_mut(n)
                        && (b.mode.linearity == Linearity::Once
                            || matches!(b.grade, Grade::One | Grade::Aff))
                    {
                        b.runtime_uses += 1;
                        b.is_consumed = true;
                    }
                }

                let mut body_env = env.clone();
                for p in params {
                    let p_secret = p.is_secret || p.ty.is_secret;
                    body_env.insert(
                        p.name.clone(),
                        Binding {
                            name: p.name.clone(),
                            grade: p.grade,
                            mode: p.mode,
                            universe: if p.ty.is_view() {
                                Universe::Obs0
                            } else {
                                Universe::Exec
                            },
                            cap_effect: p.ty.cap_effect_name().map(str::to_string),
                            has_lexical_defer: false,
                            frozen_by_region: 0,
                            runtime_uses: 0,
                            is_consumed: false,
                            is_secret: p_secret,
                            declared_secret: p_secret,
                        },
                    );
                }
                let body_info = self.check_expr(
                    body,
                    &mut body_env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                );
                if ctx_universe == Universe::Exec
                    && let Err(err) =
                        check_universe_flow(body_info.universe, Universe::Exec, "closure body")
                {
                    self.emit("E-Obs0-Isolation", err.to_string(), *span);
                }
                ExprInfo {
                    universe: Universe::Exec,
                    mode: *mode,
                    cap_effect: None,
                    is_secret: body_info.is_secret,
                }
            }
            Expr::Thunk { body, .. } => {
                let mut thunk_env = env.clone();
                let info = self.check_expr(
                    body,
                    &mut thunk_env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                );
                ExprInfo {
                    universe: info.universe,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: info.is_secret,
                }
            }
            Expr::ObsProbe { args, .. } | Expr::ObsDiagram { args, .. } => {
                let mut obs_env = env.clone();
                for arg in args {
                    let _ = self.check_expr(
                        arg,
                        &mut obs_env,
                        allowed_effects,
                        Universe::Obs0,
                        recorded_bindings,
                    );
                }
                ExprInfo {
                    universe: Universe::Obs0,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: false,
                }
            }
            Expr::DefEq { lhs, rhs, .. } => {
                // Gap 2: T-DefEq-Pure forbids effectful terms, effectful thunks, and Obs_0 subterms!
                self.check_prop0_expr(lhs, env, "defeq lhs");
                self.check_prop0_expr(rhs, env, "defeq rhs");
                ExprInfo {
                    universe: Universe::Prop0,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: false,
                }
            }
            Expr::Forall { body, .. } | Expr::Exists { body, .. } => {
                self.check_prop0_expr(body, env, "quantifier body");
                ExprInfo {
                    universe: Universe::Prop0,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: false,
                }
            }
            Expr::Block(b) => self.check_block(
                b,
                env,
                allowed_effects,
                ctx_universe,
                Locality::Global,
                recorded_bindings,
                "block",
            ),
        }
    }

    fn check_match_exhaustiveness(&mut self, arms: &[MatchArm], span: Span) {
        if arms.is_empty() {
            self.emit(
                "E-Match-NonExhaustive",
                "empty `match` expression has no arms",
                span,
            );
            return;
        }
        let unguarded: Vec<&Pattern> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .map(|a| &a.pattern)
            .collect();
        if unguarded.iter().any(|p| pattern_is_irrefutable(p)) {
            return;
        }

        // Check enum variant exhaustiveness when matching an enum
        let mut matched_enum: Option<String> = None;
        let mut covered_variants: BTreeSet<String> = BTreeSet::new();
        let mut has_bool_true = false;
        let mut has_bool_false = false;
        let mut has_int = false;

        for p in &unguarded {
            match p {
                Pattern::Enum {
                    enum_name,
                    variant,
                    fields,
                    ..
                } => {
                    if let Some(en) = enum_name {
                        matched_enum = Some(en.clone());
                    } else if matched_enum.is_none() {
                        // Try finding unique enum containing this variant
                        for (ename, edecl) in &self.enums {
                            if edecl.variants.iter().any(|v| v.name == *variant) {
                                matched_enum = Some(ename.clone());
                                break;
                            }
                        }
                    }
                    if fields.iter().all(pattern_is_irrefutable) {
                        covered_variants.insert(variant.clone());
                    }
                }
                Pattern::Bool(true, _) => has_bool_true = true,
                Pattern::Bool(false, _) => has_bool_false = true,
                Pattern::Int(_, _) => has_int = true,
                _ => {}
            }
        }

        if let Some(ename) = matched_enum {
            if let Some(edecl) = self.enums.get(&ename) {
                let missing: Vec<&str> = edecl
                    .variants
                    .iter()
                    .map(|v| v.name.as_str())
                    .filter(|v| !covered_variants.contains(*v))
                    .collect();
                if !missing.is_empty() {
                    self.emit(
                        "E-Match-NonExhaustive",
                        format!(
                            "non-exhaustive `match` on enum `{ename}`: missing variant(s) {}",
                            missing.join(", ")
                        ),
                        span,
                    );
                }
            }
            return;
        }
        if (has_bool_true || has_bool_false) && !(has_bool_true && has_bool_false) {
            self.emit(
                "E-Match-NonExhaustive",
                "non-exhaustive `match` on `Bool`: missing `true` or `false` arm",
                span,
            );
            return;
        }
        if has_int {
            self.emit(
                "E-Match-NonExhaustive",
                "non-exhaustive `match` on `Int`: add a wildcard `_` arm",
                span,
            );
        }
    }

    fn check_type_expr(&mut self, ty: &TypeExpr, env: &BTreeMap<String, Binding>, _span: Span) {
        match &ty.kind {
            TypeKind::Named {
                type_args,
                value_indices,
                ..
            } => {
                for ta in type_args {
                    self.check_type_expr(ta, env, _span);
                }
                for idx in value_indices {
                    self.check_prop0_expr(idx, env, "dependent type index");
                }
            }
            TypeKind::Refined { var, base, pred } => {
                self.check_type_expr(base, env, _span);
                let mut r_env = env.clone();
                r_env.insert(
                    var.clone(),
                    Binding {
                        name: var.clone(),
                        grade: Grade::Omega,
                        mode: Mode::global_shared(),
                        universe: Universe::Exec,
                        cap_effect: None,
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        is_consumed: false,
                        is_secret: false,
                        declared_secret: false,
                    },
                );
                self.check_prop0_expr(pred, &r_env, "refinement predicate");
            }
            TypeKind::Tuple(elems) => {
                for e in elems {
                    self.check_type_expr(e, env, _span);
                }
            }
            TypeKind::Fn { params, ret, .. } => {
                for p in params {
                    self.check_type_expr(p, env, _span);
                }
                self.check_type_expr(ret, env, _span);
            }
            _ => {}
        }
    }

    /// Enforces `T-DependentIndex-Pure` & `T-DefEq-Pure` (`ADR-013` Gap 2) on any `Prop_0` expression
    /// (dependent type index, refinement predicate, `defeq`, `decreases`, `spec` invariant, `zoom` witness).
    fn check_prop0_expr(&mut self, expr: &Expr, env: &BTreeMap<String, Binding>, context: &str) {
        let (term_kind, universe, has_thunk_effects, has_obs_subterm) =
            classify_for_prop0(expr, env);
        if let Err(err) = check_prop0_value(
            &format!("{context}: `{expr}`"),
            term_kind,
            universe,
            has_thunk_effects,
            has_obs_subterm,
        ) {
            let code = if matches!(
                err,
                crate::cbpv::FireTriangleError::ObsInDependentIndex { .. }
                    | crate::cbpv::FireTriangleError::ObsSubtermInProp0 { .. }
            ) {
                "E-Obs0-Isolation"
            } else {
                "E-FireTriangle"
            };
            self.emit(code, err.to_string(), expr.span());
        }
    }

    fn collect_expr_effects(&self, expr: &Expr, env: &BTreeMap<String, Binding>) -> Vec<EffectLabel> {
        let mut out = Vec::new();
        self.collect_expr_effects_inner(expr, env, &mut out);
        out
    }

    fn collect_expr_effects_inner(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
        out: &mut Vec<EffectLabel>,
    ) {
        match expr {
            Expr::Perform { cap, args, .. } => {
                if let Some(eff_name) = env.get(cap).and_then(|b| b.cap_effect.as_deref())
                    && let Some(label) = self.effects.get(eff_name)
                {
                    out.push(label.clone());
                }
                for a in args {
                    self.collect_expr_effects_inner(a, env, out);
                }
            }
            Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
                self.collect_expr_effects_inner(lhs, env, out);
                self.collect_expr_effects_inner(rhs, env, out);
            }
            Expr::Unary { operand, .. } => self.collect_expr_effects_inner(operand, env, out),
            Expr::Call { args, .. }
            | Expr::Tuple(args, _)
            | Expr::ArrayLit(args, _)
            | Expr::ObsProbe { args, .. }
            | Expr::ObsDiagram { args, .. } => {
                for a in args {
                    self.collect_expr_effects_inner(a, env, out);
                }
            }
            Expr::StructLit { fields, .. } => {
                for (_, v) in fields {
                    self.collect_expr_effects_inner(v, env, out);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.collect_expr_effects_inner(scrutinee, env, out);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.collect_expr_effects_inner(g, env, out);
                    }
                    self.collect_expr_effects_inner(&arm.body, env, out);
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.collect_expr_effects_inner(receiver, env, out);
                for a in args {
                    self.collect_expr_effects_inner(a, env, out);
                }
            }
            Expr::Field { base, .. } => self.collect_expr_effects_inner(base, env, out),
            Expr::Index { base, index, .. } => {
                self.collect_expr_effects_inner(base, env, out);
                self.collect_expr_effects_inner(index, env, out);
            }
            Expr::Provide {
                cap_name,
                effect_name,
                body,
                ..
            } => {
                let mut inner_env = env.clone();
                inner_env.insert(
                    cap_name.clone(),
                    Binding {
                        name: cap_name.clone(),
                        grade: Grade::Omega,
                        mode: Mode::global_shared(),
                        universe: Universe::Exec,
                        cap_effect: Some(effect_name.clone()),
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        is_consumed: false,
                        is_secret: false,
                        declared_secret: false,
                    },
                );
                self.collect_expr_effects_inner(&Expr::Block(body.clone()), &inner_env, out);
            }
            Expr::Region { body, .. } | Expr::Block(body) => {
                for s in &body.stmts {
                    match s {
                        Stmt::Let { value, .. }
                        | Stmt::LetTuple { value, .. }
                        | Stmt::Assign { value, .. }
                        | Stmt::Return { value, .. } => {
                            self.collect_expr_effects_inner(value, env, out);
                        }
                        Stmt::IndexAssign { index, value, .. } => {
                            self.collect_expr_effects_inner(index, env, out);
                            self.collect_expr_effects_inner(value, env, out);
                        }
                        Stmt::Expr { expr, .. } => self.collect_expr_effects_inner(expr, env, out),
                        Stmt::If {
                            cond,
                            then_block,
                            else_block,
                            ..
                        } => {
                            self.collect_expr_effects_inner(cond, env, out);
                            self.collect_expr_effects_inner(&Expr::Block(then_block.clone()), env, out);
                            if let Some(eb) = else_block {
                                self.collect_expr_effects_inner(&Expr::Block(eb.clone()), env, out);
                            }
                        }
                        Stmt::For {
                            start, end, body, ..
                        } => {
                            self.collect_expr_effects_inner(start, env, out);
                            self.collect_expr_effects_inner(end, env, out);
                            self.collect_expr_effects_inner(&Expr::Block(body.clone()), env, out);
                        }
                        Stmt::While { cond, body, .. } => {
                            self.collect_expr_effects_inner(cond, env, out);
                            self.collect_expr_effects_inner(&Expr::Block(body.clone()), env, out);
                        }
                        Stmt::Loop { body, .. } => {
                            self.collect_expr_effects_inner(&Expr::Block(body.clone()), env, out);
                        }
                        Stmt::Defer { cleanup, body, .. } => {
                            self.collect_expr_effects_inner(cleanup, env, out);
                            self.collect_expr_effects_inner(&Expr::Block(body.clone()), env, out);
                        }
                        Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => {}
                    }
                }
                if let Some(tail) = &body.tail_expr {
                    self.collect_expr_effects_inner(tail, env, out);
                }
            }
            Expr::Closure { .. } | Expr::Thunk { .. } | Expr::Forall { .. } | Expr::Exists { .. } => {}
            Expr::Unit(_) | Expr::Int(_, _) | Expr::Bool(_, _) | Expr::Var(_, _) => {}
        }
    }

    fn check_zoom(&mut self, zoom: &ZoomDecl) {
        let empty_env = BTreeMap::new();
        for inv in &zoom.invariants {
            self.check_prop0_expr(inv, &empty_env, "zoom invariant");
        }
        for w in &zoom.witnesses {
            self.check_prop0_expr(&w.expr, &empty_env, &format!("zoom witness `{}`", w.name));
        }

        let gluing_invariant = zoom
            .invariants
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(" && ");
        let event_b_witnesses = zoom
            .witnesses
            .iter()
            .map(|w| format!("witness {} := {}", w.name, w.expr))
            .collect();
        let mode_boundaries = zoom
            .mode_rules
            .iter()
            .map(|m| ModeBoundary {
                name: m.binding.clone(),
                low_mode: m.low_mode,
                high_mode: m.high_mode,
                lexical_discharge_proved: m.lexical_discharge_proved,
            })
            .collect();
        let effect_boundaries = zoom
            .effect_rules
            .iter()
            .map(|e| EffectBoundary {
                name: e.effect.clone(),
                is_private_provide: e.is_private_provide,
                outer_context_cannot_intercept: e.outer_context_cannot_intercept,
                retained_in_high: e.retained_in_high,
            })
            .collect();

        let edge = ZoomEdge {
            name: zoom.name.clone(),
            source_layer: zoom.source_layer.clone(),
            target_layer: zoom.target_layer.clone(),
            proven_badge: zoom.proven_badge,
            claimed_badge: zoom.claimed_badge,
            gluing_invariant,
            event_b_witnesses,
            mode_boundaries,
            effect_boundaries,
            sequential_bounded_steps: zoom.sequential_bounded,
        };
        self.zoom_edge_defs.insert(zoom.name.clone(), edge.clone());

        match verify_zoom_edge(edge) {
            Ok(verified) => self.verified_edges.push(verified),
            Err(err) => self.emit(zoom_error_code(&err), err.to_string(), zoom.span),
        }
    }

    fn check_zoom_chain(&mut self, chain: &ZoomChainDecl) {
        let mut edges = Vec::new();
        for edge_name in &chain.edges {
            match self.zoom_edge_defs.get(edge_name) {
                Some(e) => edges.push(e.clone()),
                None => {
                    self.emit(
                        "E-Zoom-UnknownEdge",
                        format!(
                            "zoom_chain `{}` references unknown zoom edge `{edge_name}`",
                            chain.name
                        ),
                        chain.span,
                    );
                    return;
                }
            }
        }
        match verify_zoom_chain(edges, chain.claimed_badge, chain.allow_ts_lift) {
            Ok(verified) => self.verified_chains.push(verified),
            Err(err) => self.emit(zoom_error_code(&err), err.to_string(), chain.span),
        }
    }
}

fn pattern_is_irrefutable(pat: &Pattern) -> bool {
    match pat {
        Pattern::Wildcard(_) | Pattern::Var(_, _) | Pattern::Unit(_) => true,
        Pattern::Tuple(pats, _) => pats.iter().all(pattern_is_irrefutable),
        Pattern::Struct { fields, .. } => fields.iter().all(|(_, p)| pattern_is_irrefutable(p)),
        Pattern::Int(_, _) | Pattern::Bool(_, _) | Pattern::Enum { .. } => false,
    }
}

fn bind_pattern_vars(
    pat: &Pattern,
    env: &mut BTreeMap<String, Binding>,
    is_secret: bool,
    locality: Locality,
    recorded_bindings: &mut Vec<(String, Grade, Mode)>,
) {
    match pat {
        Pattern::Var(name, _) if name != "_" => {
            let mode = Mode::new(Uniqueness::Aliased, Linearity::Many, locality);
            env.insert(
                name.clone(),
                Binding {
                    name: name.clone(),
                    grade: Grade::Omega,
                    mode,
                    universe: Universe::Exec,
                    cap_effect: None,
                    has_lexical_defer: false,
                    frozen_by_region: 0,
                    runtime_uses: 0,
                    is_consumed: false,
                    is_secret,
                    declared_secret: is_secret,
                },
            );
            recorded_bindings.push((name.clone(), Grade::Omega, mode));
        }
        Pattern::Tuple(pats, _) => {
            for p in pats {
                bind_pattern_vars(p, env, is_secret, locality, recorded_bindings);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                bind_pattern_vars(p, env, is_secret, locality, recorded_bindings);
            }
        }
        Pattern::Enum { fields, .. } => {
            for p in fields {
                bind_pattern_vars(p, env, is_secret, locality, recorded_bindings);
            }
        }
        Pattern::Wildcard(_)
        | Pattern::Unit(_)
        | Pattern::Int(_, _)
        | Pattern::Bool(_, _)
        | Pattern::Var(_, _) => {}
    }
}

fn collect_pattern_bound_vars(pat: &Pattern, bound: &mut BTreeSet<String>) {
    match pat {
        Pattern::Var(name, _) if name != "_" => {
            bound.insert(name.clone());
        }
        Pattern::Tuple(pats, _) => {
            for p in pats {
                collect_pattern_bound_vars(p, bound);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                collect_pattern_bound_vars(p, bound);
            }
        }
        Pattern::Enum { fields, .. } => {
            for p in fields {
                collect_pattern_bound_vars(p, bound);
            }
        }
        Pattern::Wildcard(_)
        | Pattern::Unit(_)
        | Pattern::Int(_, _)
        | Pattern::Bool(_, _)
        | Pattern::Var(_, _) => {}
    }
}

fn zoom_error_code(err: &ZoomError) -> &'static str {
    match err {
        ZoomError::DivergenceLaundering { .. } | ZoomError::ChainBadgeLaundering { .. } => {
            "E-Zoom-NoLaunder"
        }
        ZoomError::AsymmetricOnceCollapseViolation { .. } => "E-Zoom-OnceCollapse",
        ZoomError::ContextLocalExclusionMissing { .. }
        | ZoomError::ExternalEffectSilentlyDropped { .. } => "E-Zoom-EffectCollapse",
        ZoomError::MissingGluingInvariant { .. } => "E-Zoom-Glue",
        ZoomError::MissingEventBWitness { .. } => "E-Zoom-Witness",
        ZoomError::EmptyChain | ZoomError::DiscontinuousChain { .. } => "E-Zoom-Chain",
    }
}

#[derive(Debug, Clone)]
struct ExprInfo {
    universe: Universe,
    mode: Mode,
    cap_effect: Option<String>,
    is_secret: bool,
}

impl ExprInfo {
    fn pure_exec() -> Self {
        Self {
            universe: Universe::Exec,
            mode: Mode::global_shared(),
            cap_effect: None,
            is_secret: false,
        }
    }
}

/// Classifies an expression appearing in a `Prop_0` position (`T-DependentIndex-Pure` / `T-DefEq-Pure`).
/// Returns `(term_kind, universe, has_effectful_thunk, contains_obs0_subterm)`.
fn classify_for_prop0(
    expr: &Expr,
    env: &BTreeMap<String, Binding>,
) -> (TermKind, Universe, bool, bool) {
    match expr {
        Expr::ObsProbe { .. } | Expr::ObsDiagram { .. } => {
            (TermKind::ObsView, Universe::Obs0, false, true)
        }
        Expr::Perform { .. } | Expr::Provide { .. } => {
            (TermKind::EffectfulComp, Universe::Exec, false, false)
        }
        Expr::Var(name, _) => {
            if let Some(b) = env.get(name)
                && b.universe == Universe::Obs0
            {
                return (TermKind::ObsView, Universe::Obs0, false, true);
            }
            (TermKind::PureValue, Universe::Exec, false, false)
        }
        Expr::Thunk { body, .. } | Expr::Closure { body, .. } => {
            let (inner_kind, inner_u, inner_te, inner_obs) = classify_for_prop0(body, env);
            let effectful = inner_te || matches!(inner_kind, TermKind::EffectfulComp);
            let obs = inner_obs || matches!(inner_u, Universe::Obs0);
            (TermKind::PureValue, Universe::Exec, effectful, obs)
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            merge_prop0(classify_for_prop0(lhs, env), classify_for_prop0(rhs, env))
        }
        Expr::Unary { operand, .. } => classify_for_prop0(operand, env),
        Expr::Call { args, .. } | Expr::Tuple(args, _) | Expr::ArrayLit(args, _) => args
            .iter()
            .map(|a| classify_for_prop0(a, env))
            .fold((TermKind::PureValue, Universe::Exec, false, false), merge_prop0),
        Expr::StructLit { fields, .. } => fields
            .iter()
            .map(|(_, v)| classify_for_prop0(v, env))
            .fold((TermKind::PureValue, Universe::Exec, false, false), merge_prop0),
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let mut acc = classify_for_prop0(scrutinee, env);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    acc = merge_prop0(acc, classify_for_prop0(g, env));
                }
                acc = merge_prop0(acc, classify_for_prop0(&arm.body, env));
            }
            acc
        }
        Expr::MethodCall { receiver, args, .. } => {
            let base = classify_for_prop0(receiver, env);
            args.iter()
                .map(|a| classify_for_prop0(a, env))
                .fold(base, merge_prop0)
        }
        Expr::Field { base, .. } => classify_for_prop0(base, env),
        Expr::Index { base, index, .. } => {
            merge_prop0(classify_for_prop0(base, env), classify_for_prop0(index, env))
        }
        Expr::Forall { body, .. } | Expr::Exists { body, .. } => classify_for_prop0(body, env),
        Expr::Region { body, .. } | Expr::Block(body) => {
            let mut acc = (TermKind::PureValue, Universe::Exec, false, false);
            for s in &body.stmts {
                let st_res = match s {
                    Stmt::ObsBlock { .. } => (TermKind::ObsView, Universe::Obs0, false, true),
                    Stmt::ProofBlock { .. } => (TermKind::PureValue, Universe::Exec, false, false),
                    Stmt::Let { value, .. }
                    | Stmt::LetTuple { value, .. }
                    | Stmt::Assign { value, .. }
                    | Stmt::Return { value, .. } => classify_for_prop0(value, env),
                    Stmt::IndexAssign { index, value, .. } => merge_prop0(
                        classify_for_prop0(index, env),
                        classify_for_prop0(value, env),
                    ),
                    Stmt::Expr { expr, .. } => classify_for_prop0(expr, env),
                    Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. } => {
                        (TermKind::EffectfulComp, Universe::Exec, false, false)
                    }
                    Stmt::If {
                        cond,
                        then_block,
                        else_block,
                        ..
                    } => {
                        let c = classify_for_prop0(cond, env);
                        let t = classify_for_prop0(&Expr::Block(then_block.clone()), env);
                        let m = merge_prop0(c, t);
                        if let Some(eb) = else_block {
                            merge_prop0(m, classify_for_prop0(&Expr::Block(eb.clone()), env))
                        } else {
                            m
                        }
                    }
                    Stmt::Defer { cleanup, body, .. } => merge_prop0(
                        classify_for_prop0(cleanup, env),
                        classify_for_prop0(&Expr::Block(body.clone()), env),
                    ),
                };
                acc = merge_prop0(acc, st_res);
            }
            if let Some(tail) = &body.tail_expr {
                acc = merge_prop0(acc, classify_for_prop0(tail, env));
            }
            acc
        }
        Expr::Unit(_) | Expr::Int(_, _) | Expr::Bool(_, _) => {
            (TermKind::PureValue, Universe::Exec, false, false)
        }
    }
}

fn merge_prop0(
    a: (TermKind, Universe, bool, bool),
    b: (TermKind, Universe, bool, bool),
) -> (TermKind, Universe, bool, bool) {
    let kind = if matches!(a.0, TermKind::ObsView) || matches!(b.0, TermKind::ObsView) {
        TermKind::ObsView
    } else if matches!(a.0, TermKind::EffectfulComp) || matches!(b.0, TermKind::EffectfulComp) {
        TermKind::EffectfulComp
    } else {
        TermKind::PureValue
    };
    let u = if matches!(a.1, Universe::Obs0) || matches!(b.1, Universe::Obs0) {
        Universe::Obs0
    } else {
        Universe::Exec
    };
    (kind, u, a.2 || b.2, a.3 || b.3)
}

fn collect_free_vars(expr: &Expr, bound: &mut BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Var(name, _) => {
            if !bound.contains(name) {
                out.insert(name.clone());
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_free_vars(lhs, bound, out);
            collect_free_vars(rhs, bound, out);
        }
        Expr::Unary { operand, .. } | Expr::Thunk { body: operand, .. } => {
            collect_free_vars(operand, bound, out);
        }
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::ObsProbe { args, .. }
        | Expr::ObsDiagram { args, .. } => {
            for a in args {
                collect_free_vars(a, bound, out);
            }
        }
        Expr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_free_vars(v, bound, out);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_free_vars(scrutinee, bound, out);
            for arm in arms {
                let mut arm_bound = bound.clone();
                collect_pattern_bound_vars(&arm.pattern, &mut arm_bound);
                if let Some(g) = &arm.guard {
                    collect_free_vars(g, &mut arm_bound, out);
                }
                collect_free_vars(&arm.body, &mut arm_bound, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_free_vars(receiver, bound, out);
            for a in args {
                collect_free_vars(a, bound, out);
            }
        }
        Expr::Field { base, .. } => collect_free_vars(base, bound, out),
        Expr::Index { base, index, .. } => {
            collect_free_vars(base, bound, out);
            collect_free_vars(index, bound, out);
        }
        Expr::Perform { cap, args, .. } => {
            if !bound.contains(cap) {
                out.insert(cap.clone());
            }
            for a in args {
                collect_free_vars(a, bound, out);
            }
        }
        Expr::Closure { params, body, .. } => {
            let mut inner_bound = bound.clone();
            for p in params {
                inner_bound.insert(p.name.clone());
            }
            collect_free_vars(body, &mut inner_bound, out);
        }
        Expr::Forall { var, body, .. } | Expr::Exists { var, body, .. } => {
            let mut inner_bound = bound.clone();
            inner_bound.insert(var.clone());
            collect_free_vars(body, &mut inner_bound, out);
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            collect_free_vars_block(body, bound, out);
        }
        Expr::Provide { cap_name, body, .. } => {
            let mut inner_bound = bound.clone();
            inner_bound.insert(cap_name.clone());
            collect_free_vars_block(body, &mut inner_bound, out);
        }
        Expr::Unit(_) | Expr::Int(_, _) | Expr::Bool(_, _) => {}
    }
}

fn collect_free_vars_block(
    block: &Block,
    bound: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut inner_bound = bound.clone();
    for s in &block.stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_free_vars(value, &mut inner_bound, out);
                inner_bound.insert(name.clone());
            }
            Stmt::LetTuple {
                bindings, value, ..
            } => {
                collect_free_vars(value, &mut inner_bound, out);
                for b in bindings {
                    if b.name != "_" {
                        inner_bound.insert(b.name.clone());
                    }
                }
            }
            Stmt::Assign { name, value, .. } => {
                if !inner_bound.contains(name) {
                    out.insert(name.clone());
                }
                collect_free_vars(value, &mut inner_bound, out);
            }
            Stmt::IndexAssign {
                target,
                index,
                value,
                ..
            } => {
                if !inner_bound.contains(target) {
                    out.insert(target.clone());
                }
                collect_free_vars(index, &mut inner_bound, out);
                collect_free_vars(value, &mut inner_bound, out);
            }
            Stmt::Return { value, .. } => collect_free_vars(value, &mut inner_bound, out),
            Stmt::Expr { expr, .. } => collect_free_vars(expr, &mut inner_bound, out),
            Stmt::Defer {
                binding,
                cleanup,
                body,
                ..
            } => {
                if !inner_bound.contains(binding) {
                    out.insert(binding.clone());
                }
                collect_free_vars(cleanup, &mut inner_bound, out);
                collect_free_vars_block(body, &mut inner_bound, out);
            }
            Stmt::For {
                var,
                start,
                end,
                body,
                ..
            } => {
                collect_free_vars(start, &mut inner_bound, out);
                collect_free_vars(end, &mut inner_bound, out);
                let mut loop_bound = inner_bound.clone();
                loop_bound.insert(var.clone());
                collect_free_vars_block(body, &mut loop_bound, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_free_vars(cond, &mut inner_bound, out);
                collect_free_vars_block(body, &mut inner_bound, out);
            }
            Stmt::Loop { body, .. } => collect_free_vars_block(body, &mut inner_bound, out),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_free_vars(cond, &mut inner_bound, out);
                collect_free_vars_block(then_block, &mut inner_bound, out);
                if let Some(eb) = else_block {
                    collect_free_vars_block(eb, &mut inner_bound, out);
                }
            }
            Stmt::ObsBlock { .. } | Stmt::ProofBlock { .. } => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_free_vars(tail, &mut inner_bound, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::eval::{EvalValue, erase_fn_grade0, eval_zero_arg_fn};

    #[test]
    fn checks_valid_rust_dsl_and_erases_obs0_preserving_eval() {
        let src = r#"
            fn compute_answer() -> Int {
                let x: Int = 20;
                obs { #probe(x); }
                let 0 diag: View = #diagram[ring](x);
                return x + 22;
            }
        "#;
        let prog = parse_program(src).expect("parse ok");
        let report = check_program(&prog);
        assert!(report.is_ok(), "unexpected errors: {:?}", report.diagnostics);
        assert_eq!(report.debug_zooms.len(), 1);
        assert_eq!(report.debug_zooms[0].obs_probe_count, 2);

        let Item::Fn(ref f) = prog.items[0] else {
            panic!("expected fn");
        };
        let erased = erase_fn_grade0(f);
        assert_eq!(eval_zero_arg_fn(f), Ok(EvalValue::Int(42)));
        assert_eq!(eval_zero_arg_fn(&erased), Ok(EvalValue::Int(42)));
    }

    #[test]
    fn rejects_all_six_grill_me_soundness_attacks_in_qme() {
        // Gap 1: many closure capturing grade-1 binding
        let g1 = r#"
            fn bad_capture(x: 1 Int) -> () {
                let f = fn[many]() => x + 1;
                return ();
            }
        "#;
        let r1 = check_source(g1);
        assert!(r1.diagnostics.iter().any(|d| d.code == "E-Mode-Capture"));

        // Gap 2: effectful thunk inside defeq (Prop_0)
        let g2 = r#"
            effect Choice : Multishot { op flip() -> Bool }
            fn bad_defeq(ch: Cap<Choice>) -> () ! Choice {
                let 0 p = defeq(thunk(perform ch.flip()), thunk(true));
                return ();
            }
        "#;
        let r2 = check_source(g2);
        assert!(r2.diagnostics.iter().any(|d| d.code == "E-FireTriangle"));

        // Gap 2b: Obs_0 probe inside zoom witness
        let g2b = r#"
            zoom BadObs <=[TS] Spec {
                invariant x == x;
                witness w := #probe(x);
            }
        "#;
        let r2b = check_source(g2b);
        assert!(r2b.diagnostics.iter().any(|d| d.code == "E-Obs0-Isolation"));

        // Gap 3: per-binding defer (covering tx does NOT cover rx)
        let g3 = r#"
            effect Cancel : AbortiveOneShot { op abort() -> () }
            fn partial_defer(tx: 1 once Sender, rx: 1 once Receiver, c: Cap<Cancel>) -> () ! Cancel {
                defer tx => close_tx(tx) {
                    let _ = perform c.abort();
                    close_tx(tx);
                    close_rx(rx);
                    return ();
                }
            }
        "#;
        let r3 = check_source(g3);
        assert!(r3.diagnostics.iter().any(|d| d.code == "E-CFL-Violation"));

        // Gap 3b: abortive effect inside defer cleanup body
        let g3b = r#"
            effect Cancel : AbortiveOneShot { op abort() -> () }
            fn unsafe_cleanup(tx: 1 once Sender, c: Cap<Cancel>) -> () ! Cancel {
                defer tx => perform c.abort() {
                    close_tx(tx);
                    return ();
                }
            }
        "#;
        let r3b = check_source(g3b);
        assert!(r3b.diagnostics.iter().any(|d| d.code == "E-CFL-Violation"));

        // Gap 5: upper TS edge above LIVE edge attempting ts_lifts_under_live
        let g5 = r#"
            zoom E01 : L0 <=[LIVE] L1 {
                invariant a == b;
                witness w := a;
            }
            zoom E12 : L1 <=[TS] L2 {
                sequential_bounded: true;
                invariant b == c;
                witness w := b;
            }
            zoom_chain BadLift <=[LIVE] {
                edges: [E01, E12];
                allow_ts_lift: true;
            }
        "#;
        let r5 = check_source(g5);
        assert!(r5.diagnostics.iter().any(|d| d.code == "E-Zoom-NoLaunder"));
    }
}
