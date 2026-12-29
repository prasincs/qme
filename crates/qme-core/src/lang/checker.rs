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
    BinOp, Block, EffectDecl, EnumDecl, Expr, ExternFnDecl, FnDecl, Item, MatchArm, Pattern,
    Program, ProofStmt, Span, SpecDecl, Stmt, StructDecl, TypeExpr, TypeKind, UnOp, ZoomChainDecl,
    ZoomDecl,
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
use qme_smt::{ArithAtom, LinearExpr, OxizSolver, RefinementVc, SmtVerdict};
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
    pub smt_discharged: usize,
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
            smt_discharged: 0,
        },
    }
}

/// Statically checks a parsed [`Program`].
pub fn check_program(program: &Program) -> CheckReport {
    let mut checker = Checker {
        expected_errors: program.expected_errors.clone(),
        ..Default::default()
    };

    // Pass 1: register effect, spec, struct, enum, extern fn, and function signature declarations
    for item in &program.items {
        match item {
            Item::Effect(eff) => checker.register_effect(eff),
            Item::Spec(spec) => {
                checker.specs.insert(spec.name.clone(), spec.clone());
            }
            Item::Struct(st) => checker.register_struct(st),
            Item::Enum(en) => checker.register_enum(en),
            Item::ExternFn(ef) => {
                checker
                    .fn_ret_secret
                    .insert(ef.name.clone(), ef.ret_ty.is_secret);
                checker.fn_sigs.insert(
                    ef.name.clone(),
                    FnSig {
                        type_params: Vec::new(),
                        params: ef.params.iter().map(|p| p.ty.clone()).collect(),
                        ret_ty: ef.ret_ty.clone(),
                        effects: ef.effects.clone(),
                        is_extern: true,
                    },
                );
            }
            Item::Fn(func) => {
                checker
                    .fn_ret_secret
                    .insert(func.name.clone(), func.ret_ty.is_secret);
                checker.fn_sigs.insert(
                    func.name.clone(),
                    FnSig {
                        type_params: func.type_params.clone(),
                        params: func.params.iter().map(|p| p.ty.clone()).collect(),
                        ret_ty: func.ret_ty.clone(),
                        effects: func.effects.clone(),
                        is_extern: false,
                    },
                );
            }
            _ => {}
        }
    }

    // Pass 2: check specs, structs, enums, extern fns, and functions (so zoom has full fn metadata!)
    for item in &program.items {
        match item {
            Item::Effect(_) => {}
            Item::Struct(st) => checker.check_struct(st),
            Item::Enum(en) => checker.check_enum(en),
            Item::Spec(spec) => checker.check_spec(spec),
            Item::ExternFn(ef) => checker.check_extern_fn(ef),
            Item::Fn(func) => checker.check_fn(func),
            Item::Zoom(_) | Item::ZoomChain(_) => {}
        }
    }

    // Pass 3: check zoom edges using recorded function environments, defers, and local provides
    for item in &program.items {
        if let Item::Zoom(zoom) = item {
            checker.check_zoom(zoom);
        }
    }

    // Pass 4: check zoom chains referencing named zoom edges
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
        smt_discharged: checker.smt_discharged,
    }
}

#[derive(Debug, Clone)]
struct FnSig {
    type_params: Vec<String>,
    params: Vec<TypeExpr>,
    ret_ty: TypeExpr,
    #[allow(dead_code)]
    effects: Vec<String>,
    #[allow(dead_code)]
    is_extern: bool,
}

#[derive(Debug, Clone, Default)]
struct FnZoomMeta {
    bindings: BTreeMap<String, Binding>,
    deferred_bindings: BTreeSet<String>,
    provided_effects: BTreeSet<String>,
    outer_effects: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
struct SmtFactEnv {
    nat_vars: BTreeSet<String>,
    float_vars: BTreeSet<String>,
    atoms: Vec<ArithAtom>,
    var_init: BTreeMap<String, LinearExpr>,
}

impl SmtFactEnv {
    fn build_assumptions(&self) -> Vec<ArithAtom> {
        let mut out = Vec::new();
        for v in &self.nat_vars {
            out.push(ArithAtom::ge(LinearExpr::var(v), LinearExpr::constant(0)));
        }
        for (v, expr) in &self.var_init {
            out.push(ArithAtom::eq(LinearExpr::var(v), expr.clone()));
        }
        out.extend(self.atoms.iter().cloned());
        out
    }

    fn mentions_float(&self, lin: &LinearExpr) -> bool {
        lin.coeffs.keys().any(|k| self.float_vars.contains(k))
    }

    fn atom_mentions_float(&self, atom: &ArithAtom) -> bool {
        self.mentions_float(&atom.lhs) || self.mentions_float(&atom.rhs)
    }

    fn invalidate_var(&mut self, name: &str) {
        self.var_init.remove(name);
        self.var_init.retain(|_, expr| !expr.coeffs.contains_key(name));
        self.atoms.retain(|a| {
            !a.lhs.coeffs.contains_key(name) && !a.rhs.coeffs.contains_key(name)
        });
    }
}

#[derive(Debug, Clone)]
struct Binding {
    name: String,
    ty: Option<TypeExpr>,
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
    effect_decls: BTreeMap<String, EffectDecl>,
    specs: BTreeMap<String, SpecDecl>,
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
    fn_ret_secret: BTreeMap<String, bool>,
    fn_sigs: BTreeMap<String, FnSig>,
    fn_zoom_meta: BTreeMap<String, FnZoomMeta>,
    zoom_edge_defs: BTreeMap<String, ZoomEdge>,
    diagnostics: Vec<Diagnostic>,
    expected_errors: Vec<String>,
    functions: Vec<CheckedFn>,
    verified_edges: Vec<VerifiedZoomEdge>,
    verified_chains: Vec<VerifiedZoomChain>,
    debug_zooms: Vec<InferredDebugZoom>,
    region_freeze_stack: Vec<Vec<String>>,
    smt_discharged: usize,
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
        self.effect_decls.insert(decl.name.clone(), decl.clone());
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

    fn check_extern_fn(&mut self, decl: &ExternFnDecl) {
        let mut row = EffectRow::empty();
        for eff_name in &decl.effects {
            match self.effects.get(eff_name) {
                Some(label) => match row.split_compose(&EffectRow::singleton(label.clone())) {
                    Ok(next) => row = next,
                    Err(err) => self.emit("E-Effect-Row", err.to_string(), decl.span),
                },
                None => self.emit(
                    "E-Effect-Unknown",
                    format!("unknown effect `{eff_name}` in extern fn `{}`", decl.name),
                    decl.span,
                ),
            }
        }
        let mut env: BTreeMap<String, Binding> = BTreeMap::new();
        for p in &decl.params {
            if let Err(err) = check_grade_mode_coupling(&p.name, p.grade, p.mode) {
                self.emit("E-QTT-ModeCoupling", err.to_string(), p.span);
            }
            self.check_type_expr(&p.ty, &env, p.span);
            let param_secret = p.is_secret || p.ty.is_secret;
            if param_secret && is_float_ty(&p.ty) {
                self.emit(
                    "E-CT-VarTimeOp",
                    format!(
                        "parameter `{}` cannot combine `secret` with IEEE-754 `Float` (variable-time floating-point timing side-channel; ADR-019)",
                        p.name
                    ),
                    p.span,
                );
            }
            env.insert(
                p.name.clone(),
                Binding {
                    name: p.name.clone(),
                    ty: Some(p.ty.clone()),
                    grade: p.grade,
                    mode: p.mode,
                    universe: if p.ty.is_view() {
                        Universe::Obs0
                    } else if p.grade.is_erased() {
                        Universe::Prop0
                    } else {
                        Universe::Exec
                    },
                    cap_effect: p.ty.cap_effect_name().map(str::to_string),
                    has_lexical_defer: false,
                    frozen_by_region: 0,
                    runtime_uses: 0,
                    is_consumed: false,
                    is_secret: param_secret,
                    declared_secret: param_secret,
                },
            );
        }
        self.check_type_expr(&decl.ret_ty, &env, decl.span);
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
                        ty: Some(p.ty.clone()),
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
                        ty: Some(p.ty.clone()),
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
        let mut fn_meta = FnZoomMeta {
            outer_effects: allowed_effects.clone(),
            ..Default::default()
        };
        let mut smt_facts = SmtFactEnv::default();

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
            if param_secret && is_float_ty(&p.ty) {
                self.emit(
                    "E-CT-VarTimeOp",
                    format!(
                        "parameter `{}` cannot combine `secret` with IEEE-754 `Float` (variable-time floating-point timing side-channel; ADR-019)",
                        p.name
                    ),
                    p.span,
                );
            }
            record_type_smt_facts(&p.name, &p.ty, &mut smt_facts);
            let binding = Binding {
                name: p.name.clone(),
                ty: Some(p.ty.clone()),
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
            };
            fn_meta.bindings.insert(p.name.clone(), binding.clone());
            env.insert(p.name.clone(), binding);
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
            Some(&func.ret_ty),
            &mut all_bindings,
            &mut fn_meta,
            &mut smt_facts,
            &func.name,
        );

        // Enforce tail-expression return type compatibility when the function body yields a tail expression
        if func.body.tail_expr.is_some()
            && let Some(actual_ty) = &block_res.ty
            && !self.types_compatible(&func.ret_ty, actual_ty)
        {
            self.emit(
                "E-Type-Mismatch",
                format!(
                    "function `{}` expects return type `{}`, found `{}`",
                    func.name,
                    format_type_expr(&func.ret_ty),
                    format_type_expr(actual_ty)
                ),
                func.body
                    .tail_expr
                    .as_ref()
                    .map_or(func.span, |e| e.span()),
            );
        }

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

        self.fn_zoom_meta.insert(func.name.clone(), fn_meta);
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
        expected_ret_ty: Option<&TypeExpr>,
        recorded_bindings: &mut Vec<(String, Grade, Mode)>,
        fn_meta: &mut FnZoomMeta,
        smt_facts: &mut SmtFactEnv,
        context_name: &str,
    ) -> ExprInfo {
        let mut local_names = Vec::new();
        let mut last_info = ExprInfo::pure_exec();

        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    name,
                    mutable,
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        binding_universe,
                        &format!("let binding `{name}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let (Some(ann), Some(actual)) = (ty.as_ref(), val_info.ty.as_ref())
                        && !self.types_compatible(ann, actual)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "let binding `{name}` annotated as `{}`, but initializer has type `{}`",
                                format_type_expr(ann),
                                format_type_expr(actual)
                            ),
                            *span,
                        );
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
                    let resolved_ty = ty.clone().or(val_info.ty);

                    if eff_secret && resolved_ty.as_ref().is_some_and(is_float_ty) {
                        self.emit(
                            "E-CT-VarTimeOp",
                            format!(
                                "binding `{name}` cannot combine `secret` with IEEE-754 `Float` (variable-time floating-point timing side-channel; ADR-019)"
                            ),
                            *span,
                        );
                    }

                    smt_facts.invalidate_var(name);
                    if resolved_ty.as_ref().is_some_and(is_float_ty) {
                        smt_facts.float_vars.insert(name.clone());
                    } else {
                        smt_facts.float_vars.remove(name);
                        if let Some(ref rt) = resolved_ty {
                            record_type_smt_facts(name, rt, smt_facts);
                        }
                        if name != "_"
                            && let Some(lin) = lower_linear_expr(value)
                            && !smt_facts.mentions_float(&lin)
                        {
                            // Even for `let mut`, record initial value until mutated or loop-widened.
                            let _ = mutable;
                            smt_facts.var_init.insert(name.clone(), lin);
                        }
                    }

                    let binding = Binding {
                        name: name.clone(),
                        ty: resolved_ty,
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
                    if name != "_" {
                        fn_meta.bindings.insert(name.clone(), binding.clone());
                    }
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        binding_universe,
                        "tuple destructuring binding",
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let (Some(ann), Some(actual)) = (ty.as_ref(), val_info.ty.as_ref())
                        && !self.types_compatible(ann, actual)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "tuple destructuring annotated as `{}`, but initializer has type `{}`",
                                format_type_expr(ann),
                                format_type_expr(actual)
                            ),
                            *span,
                        );
                    }
                    let tuple_elem_tys: Vec<Option<TypeExpr>> =
                        match ty.as_ref().or(val_info.ty.as_ref()).map(unwrap_refined) {
                            Some(TypeExpr {
                                kind: TypeKind::Tuple(elems),
                                ..
                            }) => {
                                if elems.len() != bindings.len() {
                                    self.emit(
                                        "E-Type-Mismatch",
                                        format!(
                                            "tuple destructuring binds {} element(s), but tuple has {} element(s)",
                                            bindings.len(),
                                            elems.len()
                                        ),
                                        *span,
                                    );
                                }
                                elems.iter().cloned().map(Some).collect()
                            }
                            _ => vec![None; bindings.len()],
                        };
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
                    for (idx, tb) in bindings.iter().enumerate() {
                        if tb.name == "_" {
                            continue;
                        }
                        if let Err(err) = check_grade_mode_coupling(&tb.name, *grade, eff_mode) {
                            self.emit("E-QTT-ModeCoupling", err.to_string(), tb.span);
                        }
                        let elem_ty = tuple_elem_tys.get(idx).cloned().flatten();
                        smt_facts.invalidate_var(&tb.name);
                        if let Some(ref et) = elem_ty {
                            record_type_smt_facts(&tb.name, et, smt_facts);
                        }
                        let binding = Binding {
                            name: tb.name.clone(),
                            ty: elem_ty,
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
                        };
                        fn_meta.bindings.insert(tb.name.clone(), binding.clone());
                        env.insert(tb.name.clone(), binding);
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        Universe::Exec,
                        &format!("assignment to `{name}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let Some(expected_ty) = env.get(name).and_then(|b| b.ty.clone())
                        && let Some(actual_ty) = &val_info.ty
                        && !self.types_compatible(&expected_ty, actual_ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "cannot assign `{}` to `{name}` of type `{}`",
                                format_type_expr(actual_ty),
                                format_type_expr(&expected_ty)
                            ),
                            *span,
                        );
                    }
                    smt_facts.invalidate_var(name);
                    if !smt_facts.float_vars.contains(name)
                        && let Some(lin) = lower_linear_expr(value)
                        && !lin.coeffs.contains_key(name)
                        && !smt_facts.mentions_float(&lin)
                    {
                        smt_facts.var_init.insert(name.clone(), lin);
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
                    let target_elem_ty = env
                        .get(target)
                        .and_then(|b| b.ty.as_ref())
                        .and_then(array_elem_type);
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Err(err) = check_universe_flow(
                        idx_info.universe,
                        Universe::Exec,
                        "index assignment subscript",
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let Some(ref idx_ty) = idx_info.ty
                        && !is_int_family(idx_ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "array index must be `Int`/`Nat`, found `{}`",
                                format_type_expr(idx_ty)
                            ),
                            index.span(),
                        );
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        Universe::Exec,
                        &format!("index assignment value into `{target}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let (Some(elem_ty), Some(val_ty)) =
                        (target_elem_ty.as_ref(), val_info.ty.as_ref())
                        && !self.types_compatible(elem_ty, val_ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "cannot assign `{}` into `{target}[...]` expecting element type `{}`",
                                format_type_expr(val_ty),
                                format_type_expr(elem_ty)
                            ),
                            *span,
                        );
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
                        fn_meta,
                        smt_facts,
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
                    if let (Some(exp_ty), Some(act_ty)) = (expected_ret_ty, info.ty.as_ref())
                        && !self.types_compatible(exp_ty, act_ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "return inside `{context_name}` expects `{}`, found `{}`",
                                format_type_expr(exp_ty),
                                format_type_expr(act_ty)
                            ),
                            *span,
                        );
                    }
                    last_info = info;
                }
                Stmt::Defer {
                    binding,
                    cleanup,
                    body,
                    span,
                } => {
                    let has_binding = env.contains_key(binding);
                    if !has_binding {
                        self.emit(
                            "E-Scope-Unknown",
                            format!("`defer` references unknown binding `{binding}`"),
                            *span,
                        );
                    }

                    // Gap 3: verify cleanup body performs ONLY pure (∅) or LinearOneShot effects
                    let cleanup_effects = self.collect_expr_effects(cleanup, env);
                    let cleanup_cfl_ok =
                        match check_defer_cleanup_effects(binding, &cleanup_effects) {
                            Ok(()) => true,
                            Err(err) => {
                                self.emit("E-CFL-Violation", err.to_string(), *span);
                                false
                            }
                        };

                    // Typecheck cleanup expression in a cloned snapshot so normal-path linearity is checked independently
                    let mut cleanup_env = env.clone();
                    let mut cleanup_smt = smt_facts.clone();
                    let _ = self.check_expr(
                        cleanup,
                        &mut cleanup_env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                        fn_meta,
                        &mut cleanup_smt,
                    );

                    // Record verified lexical defer for non-honor-system `zoom` verification
                    if has_binding && cleanup_cfl_ok {
                        fn_meta.deferred_bindings.insert(binding.clone());
                    }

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
                        expected_ret_ty,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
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
                    inclusive,
                    body,
                    span,
                } => {
                    for (label, expr) in [("for range start", start), ("for range end", end)] {
                        let info = self.check_expr(
                            expr,
                            env,
                            allowed_effects,
                            Universe::Exec,
                            recorded_bindings,
                            fn_meta,
                            smt_facts,
                        );
                        if let Err(err) = check_universe_flow(info.universe, Universe::Exec, label)
                        {
                            self.emit("E-Obs0-Isolation", err.to_string(), *span);
                        }
                        if let Some(ref ty) = info.ty
                            && !is_int_family(ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "{label} must be `Int`/`Nat`, found `{}`",
                                    format_type_expr(ty)
                                ),
                                expr.span(),
                            );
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
                    let loop_binding = Binding {
                        name: var.clone(),
                        ty: Some(TypeExpr::int()),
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
                    };
                    fn_meta.bindings.insert(var.clone(), loop_binding.clone());
                    let prev = env.insert(var.clone(), loop_binding);
                    recorded_bindings.push((var.clone(), Grade::Omega, Mode::global_shared()));

                    let assigned_in_loop = collect_assigned_vars_block(body);
                    let mut loop_smt = widen_smt_for_loop(smt_facts, None, body, &assigned_in_loop);
                    loop_smt.invalidate_var(var);
                    if let Some(s_lin) = lower_linear_expr(start) {
                        loop_smt
                            .atoms
                            .push(ArithAtom::ge(LinearExpr::var(var), s_lin));
                    }
                    if let Some(e_lin) = lower_linear_expr(end) {
                        let upper = if *inclusive {
                            ArithAtom::le(LinearExpr::var(var), e_lin)
                        } else {
                            ArithAtom::lt(LinearExpr::var(var), e_lin)
                        };
                        loop_smt.atoms.push(upper);
                    }

                    let _ = self.check_block(
                        body,
                        env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        expected_ret_ty,
                        recorded_bindings,
                        fn_meta,
                        &mut loop_smt,
                        context_name,
                    );
                    for v in &assigned_in_loop {
                        smt_facts.invalidate_var(v);
                    }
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Err(err) = check_universe_flow(
                        cond_info.universe,
                        Universe::Exec,
                        "while loop condition",
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let Some(ref cty) = cond_info.ty
                        && !is_bool_ty(cty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "`while` condition must be `Bool`, found `{}`",
                                format_type_expr(cty)
                            ),
                            cond.span(),
                        );
                    }
                    if cond_info.is_secret {
                        self.emit(
                            "E-CT-SecretBranch",
                            "cannot loop (`while`) on a `secret` condition (timing side-channel leak)",
                            *span,
                        );
                    }
                    let assigned_in_loop = collect_assigned_vars_block(body);
                    let mut loop_smt =
                        widen_smt_for_loop(smt_facts, Some(cond), body, &assigned_in_loop);
                    extract_linear_conjuncts(cond, &mut loop_smt.atoms);
                    let _ = self.check_block(
                        body,
                        env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        expected_ret_ty,
                        recorded_bindings,
                        fn_meta,
                        &mut loop_smt,
                        context_name,
                    );
                    for v in &assigned_in_loop {
                        smt_facts.invalidate_var(v);
                    }
                }
                Stmt::Loop { body, .. } => {
                    let assigned_in_loop = collect_assigned_vars_block(body);
                    let mut loop_smt = widen_smt_for_loop(smt_facts, None, body, &assigned_in_loop);
                    let _ = self.check_block(
                        body,
                        env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        expected_ret_ty,
                        recorded_bindings,
                        fn_meta,
                        &mut loop_smt,
                        context_name,
                    );
                    for v in &assigned_in_loop {
                        smt_facts.invalidate_var(v);
                    }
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Err(err) =
                        check_universe_flow(cond_info.universe, Universe::Exec, "if condition")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let Some(ref cty) = cond_info.ty
                        && !is_bool_ty(cty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "`if` condition must be `Bool`, found `{}`",
                                format_type_expr(cty)
                            ),
                            cond.span(),
                        );
                    }
                    if cond_info.is_secret {
                        self.emit(
                            "E-CT-SecretBranch",
                            "cannot branch (`if`) on a `secret` condition (timing side-channel leak; use branchless masks or `declassify_ct`)",
                            *span,
                        );
                    }
                    let mut then_env = env.clone();
                    let mut then_smt = smt_facts.clone();
                    let float_vars_snap = then_smt.float_vars.clone();
                    extract_linear_conjuncts(cond, &mut then_smt.atoms);
                    then_smt.atoms.retain(|a| {
                        !a.lhs.coeffs.keys().any(|k| float_vars_snap.contains(k))
                            && !a.rhs.coeffs.keys().any(|k| float_vars_snap.contains(k))
                    });
                    let assigned_then = collect_assigned_vars_block(then_block);
                    let _ = self.check_block(
                        then_block,
                        &mut then_env,
                        allowed_effects,
                        target_universe,
                        target_locality,
                        expected_ret_ty,
                        recorded_bindings,
                        fn_meta,
                        &mut then_smt,
                        context_name,
                    );
                    if let Some(eb) = else_block {
                        let mut else_env = env.clone();
                        let mut else_smt = smt_facts.clone();
                        if let Some(neg_atom) = negate_linear_atom(cond)
                            && !else_smt.atom_mentions_float(&neg_atom)
                        {
                            else_smt.atoms.push(neg_atom);
                        }
                        let assigned_else = collect_assigned_vars_block(eb);
                        let _ = self.check_block(
                            eb,
                            &mut else_env,
                            allowed_effects,
                            target_universe,
                            target_locality,
                            expected_ret_ty,
                            recorded_bindings,
                            fn_meta,
                            &mut else_smt,
                            context_name,
                        );
                        for v in assigned_then.union(&assigned_else) {
                            smt_facts.invalidate_var(v);
                        }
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
                        for v in &assigned_then {
                            smt_facts.invalidate_var(v);
                        }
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
                            ProofStmt::Assert(expr, span) => {
                                self.check_prop0_expr(expr, env, "proof assert");
                                self.check_smt_assert(expr, smt_facts, *span);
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
                    let mut obs_smt = smt_facts.clone();
                    for expr in exprs {
                        let _ = self.check_expr(
                            expr,
                            &mut obs_env,
                            allowed_effects,
                            Universe::Obs0,
                            recorded_bindings,
                            fn_meta,
                            &mut obs_smt,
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
                        fn_meta,
                        smt_facts,
                    );
                }
            }
        }

        if let Some(tail) = &block.tail_expr {
            last_info = self.check_expr(
                tail,
                env,
                allowed_effects,
                target_universe,
                recorded_bindings,
                fn_meta,
                smt_facts,
            );
        }

        for (name, span) in local_names.into_iter().rev() {
            if let Some(b) = env.remove(&name) {
                self.check_binding_exit(&b, span);
            }
        }

        last_info
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr(
        &mut self,
        expr: &Expr,
        env: &mut BTreeMap<String, Binding>,
        allowed_effects: &BTreeSet<String>,
        ctx_universe: Universe,
        recorded_bindings: &mut Vec<(String, Grade, Mode)>,
        fn_meta: &mut FnZoomMeta,
        smt_facts: &mut SmtFactEnv,
    ) -> ExprInfo {
        match expr {
            Expr::Unit(_) => ExprInfo::pure_exec_ty(TypeExpr::unit()),
            Expr::Int(_, _) => ExprInfo::pure_exec_ty(TypeExpr::int()),
            Expr::Float(_, _) => ExprInfo::pure_exec_ty(TypeExpr::float()),
            Expr::Bool(_, _) => ExprInfo::pure_exec_ty(TypeExpr::bool_ty()),
            Expr::Str(_, _) => ExprInfo::pure_exec_ty(TypeExpr::string()),
            Expr::Var(name, span) => {
                if let Some(b) = env.get_mut(name) {
                    if ctx_universe == Universe::Exec {
                        if b.universe == Universe::Obs0 {
                            return ExprInfo {
                                ty: b.ty.clone(),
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
                        ty: b.ty.clone(),
                        universe: b.universe,
                        mode: b.mode,
                        cap_effect: b.cap_effect.clone(),
                        is_secret: b.is_secret,
                    }
                } else if let Some((enum_name, variant)) = name.rsplit_once("::")
                    && let Some(edecl) = self.enums.get(enum_name)
                    && edecl.variants.iter().any(|v| v.name == variant)
                {
                    ExprInfo::pure_exec_ty(TypeExpr::named(enum_name))
                } else {
                    ExprInfo::pure_exec()
                }
            }
            Expr::Binary { op, lhs, rhs, span } => {
                let l = self.check_expr(
                    lhs,
                    env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
                );
                let r = self.check_expr(
                    rhs,
                    env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
                );
                let l_is_float = l.ty.as_ref().is_some_and(is_float_ty);
                let r_is_float = r.ty.as_ref().is_some_and(is_float_ty);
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
                    } else if (l_is_float || r_is_float) && (l.is_secret || r.is_secret) {
                        self.emit(
                            "E-CT-VarTimeOp",
                            format!(
                                "IEEE-754 `Float` operator `{op}` cannot be applied to a `secret` operand (floating-point timing side-channel; ADR-019)"
                            ),
                            *span,
                        );
                    }
                }
                let result_ty = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                        if l_is_float || r_is_float {
                            if let Some(lt) = l.ty.as_ref()
                                && !is_float_ty(lt)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "operator `{op}` cannot mix `{}` with `Float` (use explicit `int_to_float(x)` or `float_to_int(x)`)",
                                        format_type_expr(lt)
                                    ),
                                    *span,
                                );
                            }
                            if let Some(rt) = r.ty.as_ref()
                                && !is_float_ty(rt)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "operator `{op}` cannot mix `Float` with `{}` (use explicit `int_to_float(x)` or `float_to_int(x)`)",
                                        format_type_expr(rt)
                                    ),
                                    *span,
                                );
                            }
                            Some(TypeExpr::float())
                        } else {
                            for (side, ty_opt) in [("lhs", l.ty.as_ref()), ("rhs", r.ty.as_ref())] {
                                if let Some(ty) = ty_opt
                                    && !is_int_family(ty)
                                {
                                    self.emit(
                                        "E-Type-Mismatch",
                                        format!(
                                            "operator `{op}` expects `Int`/`Nat` or `Float` on {side}, found `{}`",
                                            format_type_expr(ty)
                                        ),
                                        *span,
                                    );
                                }
                            }
                            if let (Some(lt), Some(rt)) = (l.ty.as_ref(), r.ty.as_ref())
                                && is_int_family(lt)
                                && is_int_family(rt)
                                && !self.types_compatible(lt, rt)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "operator `{op}` cannot mix `{}` with `{}`",
                                        format_type_expr(lt),
                                        format_type_expr(rt)
                                    ),
                                    *span,
                                );
                            }
                            Some(merge_int_result_ty(l.ty.as_ref(), r.ty.as_ref()))
                        }
                    }
                    BinOp::Rem
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::Shl
                    | BinOp::Shr => {
                        for (side, ty_opt) in [("lhs", l.ty.as_ref()), ("rhs", r.ty.as_ref())] {
                            if let Some(ty) = ty_opt
                                && !is_int_family(ty)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "operator `{op}` expects integer type on {side}, found `{}`",
                                        format_type_expr(ty)
                                    ),
                                    *span,
                                );
                            }
                        }
                        Some(merge_int_result_ty(l.ty.as_ref(), r.ty.as_ref()))
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        if l_is_float || r_is_float {
                            if let Some(lt) = l.ty.as_ref()
                                && !is_float_ty(lt)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "comparison `{op}` cannot mix `{}` with `Float` (use explicit `int_to_float(x)`)",
                                        format_type_expr(lt)
                                    ),
                                    *span,
                                );
                            }
                            if let Some(rt) = r.ty.as_ref()
                                && !is_float_ty(rt)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "comparison `{op}` cannot mix `Float` with `{}` (use explicit `int_to_float(x)`)",
                                        format_type_expr(rt)
                                    ),
                                    *span,
                                );
                            }
                        } else {
                            for (side, ty_opt) in [("lhs", l.ty.as_ref()), ("rhs", r.ty.as_ref())] {
                                if let Some(ty) = ty_opt
                                    && !is_int_family(ty)
                                {
                                    self.emit(
                                        "E-Type-Mismatch",
                                        format!(
                                            "comparison `{op}` expects integer or `Float` on {side}, found `{}`",
                                            format_type_expr(ty)
                                        ),
                                        *span,
                                    );
                                }
                            }
                        }
                        Some(TypeExpr::bool_ty())
                    }
                    BinOp::And | BinOp::Or | BinOp::Implies => {
                        for (side, ty_opt) in [("lhs", l.ty.as_ref()), ("rhs", r.ty.as_ref())] {
                            if let Some(ty) = ty_opt
                                && !is_bool_ty(ty)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "logical operator `{op}` expects `Bool` on {side}, found `{}`",
                                        format_type_expr(ty)
                                    ),
                                    *span,
                                );
                            }
                        }
                        Some(TypeExpr::bool_ty())
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if let (Some(lt), Some(rt)) = (l.ty.as_ref(), r.ty.as_ref())
                            && !self.types_compatible(lt, rt)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "equality `{op}` cannot compare `{}` with `{}`",
                                    format_type_expr(lt),
                                    format_type_expr(rt)
                                ),
                                *span,
                            );
                        }
                        Some(TypeExpr::bool_ty())
                    }
                };
                ExprInfo {
                    ty: result_ty,
                    universe: Universe::Exec,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: l.is_secret || r.is_secret,
                }
            }
            Expr::Unary { op, operand, span } => {
                let info = self.check_expr(
                    operand,
                    env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
                );
                if ctx_universe == Universe::Exec {
                    if let Err(err) = check_universe_flow(info.universe, Universe::Exec, "unary op")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if info.is_secret && info.ty.as_ref().is_some_and(is_float_ty) {
                        self.emit(
                            "E-CT-VarTimeOp",
                            format!(
                                "IEEE-754 `Float` unary `{op}` cannot be applied to a `secret` operand (floating-point timing side-channel; ADR-019)"
                            ),
                            *span,
                        );
                    }
                }
                let result_ty = match op {
                    UnOp::Not => {
                        if let Some(ref ty) = info.ty
                            && !is_bool_ty(ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "unary `!` expects `Bool`, found `{}`",
                                    format_type_expr(ty)
                                ),
                                *span,
                            );
                        }
                        Some(TypeExpr::bool_ty())
                    }
                    UnOp::Neg => {
                        if let Some(ref ty) = info.ty {
                            if is_float_ty(ty) {
                                Some(TypeExpr::float())
                            } else if is_int_family(ty) {
                                Some(merge_int_result_ty(Some(ty), None))
                            } else {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "unary `-` expects integer or `Float`, found `{}`",
                                        format_type_expr(ty)
                                    ),
                                    *span,
                                );
                                Some(TypeExpr::int())
                            }
                        } else {
                            Some(TypeExpr::int())
                        }
                    }
                };
                ExprInfo {
                    ty: result_ty,
                    universe: Universe::Exec,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: info.is_secret,
                }
            }
            Expr::Call { callee, args, span } => {
                let mut seen_unique_args: BTreeSet<String> = BTreeSet::new();
                let mut any_arg_secret = false;
                let mut arg_infos = Vec::with_capacity(args.len());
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
                        fn_meta,
                        smt_facts,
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
                    arg_infos.push(a_info);
                }

                // Resolve callee & check arity + argument types
                let (ret_ty, ret_mode) = self.resolve_call(callee, args, &arg_infos, env, ctx_universe, *span);

                // `declassify_ct(expr)` is the ONLY way to clear `is_secret` back to public (`false`).
                let is_secret = if callee == "declassify_ct" {
                    false
                } else {
                    any_arg_secret || self.fn_ret_secret.get(callee).copied().unwrap_or(false)
                };
                ExprInfo {
                    ty: ret_ty,
                    universe: Universe::Exec,
                    mode: ret_mode,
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
                                ty: b.ty.clone(),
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
                            fn_meta,
                            smt_facts,
                        )
                    }
                } else {
                    self.check_expr(
                        receiver,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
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
                let mut arg_infos = Vec::with_capacity(args.len());
                for (arg_idx, arg) in args.iter().enumerate() {
                    let a_info = self.check_expr(
                        arg,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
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
                    arg_infos.push(a_info);
                }

                let recv_elem_ty = recv_info.ty.as_ref().and_then(array_elem_type);
                let out_ty = match method.as_str() {
                    "len" => Some(TypeExpr::int()),
                    "get" => {
                        if let Some(idx_ty) = arg_infos.first().and_then(|a| a.ty.as_ref())
                            && !is_int_family(idx_ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "`.get(...)` index must be `Int`/`Nat`, found `{}`",
                                    format_type_expr(idx_ty)
                                ),
                                *span,
                            );
                        }
                        recv_elem_ty
                    }
                    "set_inplace" => {
                        if let Some(idx_ty) = arg_infos.first().and_then(|a| a.ty.as_ref())
                            && !is_int_family(idx_ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "`.set_inplace(...)` index must be `Int`/`Nat`, found `{}`",
                                    format_type_expr(idx_ty)
                                ),
                                *span,
                            );
                        }
                        if let (Some(elem_ty), Some(val_ty)) = (
                            recv_elem_ty.as_ref(),
                            arg_infos.get(1).and_then(|a| a.ty.as_ref()),
                        ) && !self.types_compatible(elem_ty, val_ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "`.set_inplace(...)` expects element type `{}`, found `{}`",
                                    format_type_expr(elem_ty),
                                    format_type_expr(val_ty)
                                ),
                                *span,
                            );
                        }
                        recv_info.ty.clone()
                    }
                    "borrow" | "write_inplace" | "push_inplace" => recv_info.ty.clone(),
                    _ => None,
                };

                let out_secret = if method == "len" {
                    false
                } else {
                    recv_info.is_secret || any_arg_secret
                };

                if matches!(method.as_str(), "borrow" | "borrow_head") {
                    ExprInfo {
                        ty: out_ty,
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
                        ty: out_ty,
                        universe: Universe::Exec,
                        mode: recv_info.mode,
                        cap_effect: None,
                        is_secret: out_secret,
                    }
                } else {
                    ExprInfo {
                        ty: out_ty,
                        universe: Universe::Exec,
                        mode: Mode::global_shared(),
                        cap_effect: None,
                        is_secret: out_secret,
                    }
                }
            }
            Expr::Field { base, field, span } => {
                if let Expr::Var(bname, bspan) = base.as_ref() {
                    if let Some(b) = env.get(bname) {
                        let b_ty = b.ty.clone();
                        let b_universe = b.universe;
                        let b_secret = b.is_secret;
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
                        let field_ty = b_ty
                            .as_ref()
                            .and_then(|t| self.lookup_field_type(t, field));
                        ExprInfo {
                            ty: field_ty,
                            universe: b_universe,
                            mode: Mode::global_shared(),
                            cap_effect: None,
                            is_secret: b_secret,
                        }
                    } else {
                        ExprInfo::pure_exec()
                    }
                } else {
                    let info = self.check_expr(
                        base,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(info.universe, Universe::Exec, "field base")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    let field_ty = info
                        .ty
                        .as_ref()
                        .and_then(|t| self.lookup_field_type(t, field));
                    ExprInfo {
                        ty: field_ty,
                        ..info
                    }
                }
            }
            Expr::Index { base, index, span } => {
                let b_info = self.check_expr(
                    base,
                    env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
                );
                let i_info = self.check_expr(
                    index,
                    env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
                );
                if ctx_universe == Universe::Exec {
                    for (side, u) in [
                        ("index base", b_info.universe),
                        ("index subscript", i_info.universe),
                    ] {
                        if let Err(err) = check_universe_flow(u, Universe::Exec, side) {
                            self.emit("E-Obs0-Isolation", err.to_string(), *span);
                        }
                    }
                    if let Some(ref it) = i_info.ty
                        && !is_int_family(it)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "array subscript must be `Int`/`Nat`, found `{}`",
                                format_type_expr(it)
                            ),
                            index.span(),
                        );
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
                let elem_ty = b_info.ty.as_ref().and_then(array_elem_type);
                ExprInfo {
                    ty: elem_ty,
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
                let mut elem_tys = Vec::with_capacity(elems.len());
                let mut all_known = true;
                for e in elems {
                    let info = self.check_expr(
                        e,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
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
                    match info.ty {
                        Some(t) => elem_tys.push(t),
                        None => all_known = false,
                    }
                }
                ExprInfo {
                    ty: if all_known {
                        Some(TypeExpr::tuple(elem_tys))
                    } else {
                        None
                    },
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
                let mut first_elem_ty: Option<TypeExpr> = None;
                for e in elems {
                    let info = self.check_expr(
                        e,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    if info.mode.locality == Locality::Local {
                        joined_locality = Locality::Local;
                    }
                    any_secret |= info.is_secret;
                    if ctx_universe == Universe::Exec
                        && let Err(err) = check_universe_flow(
                            info.universe,
                            Universe::Exec,
                            "array literal element",
                        )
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
                    if let Some(et) = info.ty {
                        if let Some(ref expected) = first_elem_ty {
                            if !self.types_compatible(expected, &et) {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "array literal element has type `{}`, expected `{}`",
                                        format_type_expr(&et),
                                        format_type_expr(expected)
                                    ),
                                    e.span(),
                                );
                            }
                        } else {
                            first_elem_ty = Some(et);
                        }
                    }
                }
                ExprInfo {
                    ty: Some(TypeExpr::array(first_elem_ty)),
                    universe: joined_universe,
                    mode: Mode::new(Uniqueness::Aliased, Linearity::Many, joined_locality),
                    cap_effect: None,
                    is_secret: any_secret,
                }
            }
            Expr::StructLit { name, fields, span } => {
                let struct_decl = self.structs.get(name).cloned();
                if let Some(ref decl) = struct_decl {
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
                let tp_set: BTreeSet<String> = struct_decl
                    .as_ref()
                    .map(|d| d.type_params.iter().cloned().collect())
                    .unwrap_or_default();
                let mut subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                for (fname, fexpr) in fields {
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
                        fn_meta,
                        smt_facts,
                    );
                    if let Some(ref decl) = struct_decl
                        && let Some(sf) = decl.fields.iter().find(|f| f.name == *fname)
                        && let Some(ref actual) = info.ty
                        && !self.unify_type_params(&sf.ty, actual, &tp_set, &mut subst)
                    {
                        let expected_shown = subst_type(&sf.ty, &subst);
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "field `{fname}` of struct `{name}` expects `{}`, found `{}`",
                                format_type_expr(&expected_shown),
                                format_type_expr(actual)
                            ),
                            fexpr.span(),
                        );
                    }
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
                let resolved_args: Vec<TypeExpr> = struct_decl
                    .as_ref()
                    .map(|d| {
                        if d.type_params.iter().all(|tp| subst.contains_key(tp)) {
                            d.type_params
                                .iter()
                                .filter_map(|tp| subst.get(tp).cloned())
                                .collect()
                        } else {
                            Vec::new()
                        }
                    })
                    .unwrap_or_default();
                ExprInfo {
                    ty: Some(TypeExpr::named_with_args(name, resolved_args)),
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
                    fn_meta,
                    smt_facts,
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
                let mut arm_ty: Option<TypeExpr> = None;

                for arm in arms {
                    let mut arm_env = env.clone();
                    let mut arm_smt = smt_facts.clone();
                    self.bind_pattern_vars(
                        &arm.pattern,
                        scrut_info.ty.as_ref(),
                        &mut arm_env,
                        scrut_info.is_secret,
                        scrut_info.mode.locality,
                        recorded_bindings,
                        fn_meta,
                    );
                    if let Some(guard) = &arm.guard {
                        let g_info = self.check_expr(
                            guard,
                            &mut arm_env,
                            allowed_effects,
                            ctx_universe,
                            recorded_bindings,
                            fn_meta,
                            &mut arm_smt,
                        );
                        if ctx_universe == Universe::Exec {
                            if let Err(err) = check_universe_flow(
                                g_info.universe,
                                Universe::Exec,
                                "match guard",
                            ) {
                                self.emit("E-Obs0-Isolation", err.to_string(), guard.span());
                            }
                            if let Some(ref gty) = g_info.ty
                                && !is_bool_ty(gty)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "`match` guard must be `Bool`, found `{}`",
                                        format_type_expr(gty)
                                    ),
                                    guard.span(),
                                );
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
                        fn_meta,
                        &mut arm_smt,
                    );
                    if let Some(bty) = body_info.ty {
                        if let Some(ref first_ty) = arm_ty {
                            if !self.types_compatible(first_ty, &bty) {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "`match` arm returns `{}`, incompatible with earlier arm type `{}`",
                                        format_type_expr(&bty),
                                        format_type_expr(first_ty)
                                    ),
                                    arm.body.span(),
                                );
                            }
                        } else {
                            arm_ty = Some(bty);
                        }
                    }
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
                    ty: arm_ty,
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
                    None,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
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
                    ty: info.ty,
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
                } else {
                    fn_meta.provided_effects.insert(effect_name.clone());
                }
                let mut inner_allowed = allowed_effects.clone();
                inner_allowed.insert(effect_name.clone());
                let cap_ty = TypeExpr {
                    grade: Grade::Omega,
                    mode: Mode::global_shared(),
                    is_secret: false,
                    kind: TypeKind::Cap(effect_name.clone()),
                };
                let cap_binding = Binding {
                    name: cap_name.clone(),
                    ty: Some(cap_ty),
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
                };
                fn_meta
                    .bindings
                    .insert(cap_name.clone(), cap_binding.clone());
                let prev = env.insert(cap_name.clone(), cap_binding);
                let info = self.check_block(
                    body,
                    env,
                    &inner_allowed,
                    ctx_universe,
                    Locality::Global,
                    None,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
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
                op,
                args,
                span,
            } => {
                let mut arg_infos = Vec::with_capacity(args.len());
                for arg in args {
                    let a_info = self.check_expr(
                        arg,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(a_info.universe, Universe::Exec, "perform argument")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    arg_infos.push(a_info);
                }
                let eff_name = env.get(cap).and_then(|b| b.cap_effect.clone());
                let mut op_ret_ty: Option<TypeExpr> = None;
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
                        if let Some(edecl) = self.effect_decls.get(&eff).cloned()
                            && let Some(op_decl) = edecl.ops.iter().find(|o| o.name == *op)
                        {
                            op_ret_ty = Some(op_decl.ret_ty.clone());
                            if op_decl.params.len() != args.len() {
                                self.emit(
                                    "E-Arity-Mismatch",
                                    format!(
                                        "effect op `{eff}.{op}` expects {} arg(s), got {}",
                                        op_decl.params.len(),
                                        args.len()
                                    ),
                                    *span,
                                );
                            } else {
                                for (p, ai) in op_decl.params.iter().zip(arg_infos.iter()) {
                                    if let Some(ref aty) = ai.ty
                                        && !self.types_compatible(&p.ty, aty)
                                    {
                                        self.emit(
                                            "E-Type-Mismatch",
                                            format!(
                                                "effect op `{eff}.{op}` parameter `{}` expects `{}`, found `{}`",
                                                p.name,
                                                format_type_expr(&p.ty),
                                                format_type_expr(aty)
                                            ),
                                            *span,
                                        );
                                    }
                                }
                            }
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
                                .filter(|b| {
                                    b.name != *cap && b.cap_effect.is_none() && !b.is_consumed
                                })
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
                            format!(
                                "`perform {cap}...` requires a `Cap<Effect>` capability binding"
                            ),
                            *span,
                        );
                    }
                }
                ExprInfo {
                    ty: op_ret_ty,
                    universe: Universe::Exec,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: false,
                }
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
                let mut body_smt = smt_facts.clone();
                for p in params {
                    let p_secret = p.is_secret || p.ty.is_secret;
                    body_env.insert(
                        p.name.clone(),
                        Binding {
                            name: p.name.clone(),
                            ty: Some(p.ty.clone()),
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
                    fn_meta,
                    &mut body_smt,
                );
                if ctx_universe == Universe::Exec
                    && let Err(err) =
                        check_universe_flow(body_info.universe, Universe::Exec, "closure body")
                {
                    self.emit("E-Obs0-Isolation", err.to_string(), *span);
                }
                let closure_ty = TypeExpr {
                    grade: Grade::Omega,
                    mode: *mode,
                    is_secret: body_info.is_secret,
                    kind: TypeKind::Fn {
                        closure_mode: *mode,
                        params: params.iter().map(|p| p.ty.clone()).collect(),
                        ret: Box::new(body_info.ty.unwrap_or_else(TypeExpr::unit)),
                        effects: Vec::new(),
                    },
                };
                ExprInfo {
                    ty: Some(closure_ty),
                    universe: Universe::Exec,
                    mode: *mode,
                    cap_effect: None,
                    is_secret: body_info.is_secret,
                }
            }
            Expr::Thunk { body, .. } => {
                let mut thunk_env = env.clone();
                let mut thunk_smt = smt_facts.clone();
                let info = self.check_expr(
                    body,
                    &mut thunk_env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    &mut thunk_smt,
                );
                ExprInfo {
                    ty: info.ty,
                    universe: info.universe,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: info.is_secret,
                }
            }
            Expr::ObsProbe { args, .. } | Expr::ObsDiagram { args, .. } => {
                let mut obs_env = env.clone();
                let mut obs_smt = smt_facts.clone();
                for arg in args {
                    let _ = self.check_expr(
                        arg,
                        &mut obs_env,
                        allowed_effects,
                        Universe::Obs0,
                        recorded_bindings,
                        fn_meta,
                        &mut obs_smt,
                    );
                }
                ExprInfo {
                    ty: Some(TypeExpr::view()),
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
                    ty: Some(TypeExpr::bool_ty()),
                    universe: Universe::Prop0,
                    mode: Mode::global_shared(),
                    cap_effect: None,
                    is_secret: false,
                }
            }
            Expr::Forall { body, .. } | Expr::Exists { body, .. } => {
                self.check_prop0_expr(body, env, "quantifier body");
                ExprInfo {
                    ty: Some(TypeExpr::bool_ty()),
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
                None,
                recorded_bindings,
                fn_meta,
                smt_facts,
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

    fn resolve_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        arg_infos: &[ExprInfo],
        env: &BTreeMap<String, Binding>,
        ctx_universe: Universe,
        span: Span,
    ) -> (Option<TypeExpr>, Mode) {
        // 1. Built-in function table
        match callee {
            "Array::fill" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `Array::fill` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else if let Some(ref len_ty) = arg_infos[0].ty
                    && !is_int_family(len_ty)
                {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `Array::fill` length must be `Int`/`Nat`, found `{}`",
                            format_type_expr(len_ty)
                        ),
                        args[0].span(),
                    );
                }
                let elem_ty = arg_infos.get(1).and_then(|a| a.ty.clone());
                return (
                    Some(TypeExpr::array(elem_ty)),
                    Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global),
                );
            }
            "Array::clone" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `Array::clone` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                }
                let ret_ty = arg_infos.first().and_then(|a| a.ty.clone());
                return (
                    ret_ty,
                    Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global),
                );
            }
            "carry_split" | "carry_split_signed" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `{callee}` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    for (idx, a) in arg_infos.iter().enumerate() {
                        if let Some(ref ty) = a.ty
                            && !is_int_family(ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `{callee}` arg {} expects `Int`/`Nat`, found `{}`",
                                    idx + 1,
                                    format_type_expr(ty)
                                ),
                                args[idx].span(),
                            );
                        }
                    }
                }
                return (
                    Some(TypeExpr::tuple(vec![TypeExpr::int(), TypeExpr::int()])),
                    Mode::global_shared(),
                );
            }
            "declassify_ct" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `declassify_ct` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                }
                let ret_ty = arg_infos.first().and_then(|a| a.ty.clone());
                return (ret_ty, Mode::global_shared());
            }
            "print_str" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `print_str` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                } else if let Some(ref ty) = arg_infos[0].ty
                    && !is_string_ty(ty)
                {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `print_str` expects `String`, found `{}`",
                            format_type_expr(ty)
                        ),
                        args[0].span(),
                    );
                }
                return (Some(TypeExpr::unit()), Mode::global_shared());
            }
            "print_int" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `print_int` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                } else if let Some(ref ty) = arg_infos[0].ty
                    && !is_int_family(ty)
                {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `print_int` expects `Int`/`Nat`, found `{}`",
                            format_type_expr(ty)
                        ),
                        args[0].span(),
                    );
                }
                return (Some(TypeExpr::unit()), Mode::global_shared());
            }
            "sqrt_f64" | "abs_f64" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `{callee}` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    if ctx_universe == Universe::Exec && arg_infos[0].is_secret {
                        self.emit(
                            "E-CT-VarTimeOp",
                            format!(
                                "IEEE-754 `Float` builtin `{callee}` cannot operate on a `secret` operand (ADR-019)"
                            ),
                            args[0].span(),
                        );
                    }
                    if let Some(ref ty) = arg_infos[0].ty
                        && !is_float_ty(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `{callee}` expects `Float`, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[0].span(),
                        );
                    }
                }
                return (Some(TypeExpr::float()), Mode::global_shared());
            }
            "int_to_float" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!(
                            "builtin `int_to_float` expects 1 arg(s), got {}",
                            args.len()
                        ),
                        span,
                    );
                } else {
                    if ctx_universe == Universe::Exec && arg_infos[0].is_secret {
                        self.emit(
                            "E-CT-VarTimeOp",
                            "builtin `int_to_float` cannot convert a `secret` value to IEEE-754 `Float` (ADR-019)",
                            args[0].span(),
                        );
                    }
                    if let Some(ref ty) = arg_infos[0].ty
                        && !is_int_family(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `int_to_float` expects integer type, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[0].span(),
                        );
                    }
                }
                return (Some(TypeExpr::float()), Mode::global_shared());
            }
            "float_to_int" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!(
                            "builtin `float_to_int` expects 1 arg(s), got {}",
                            args.len()
                        ),
                        span,
                    );
                } else {
                    if ctx_universe == Universe::Exec && arg_infos[0].is_secret {
                        self.emit(
                            "E-CT-VarTimeOp",
                            "builtin `float_to_int` cannot operate on a `secret` `Float` (ADR-019)",
                            args[0].span(),
                        );
                    }
                    if let Some(ref ty) = arg_infos[0].ty
                        && !is_float_ty(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `float_to_int` expects `Float`, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[0].span(),
                        );
                    }
                }
                return (Some(TypeExpr::int()), Mode::global_shared());
            }
            "print_float" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!(
                            "builtin `print_float` expects 1 arg(s), got {}",
                            args.len()
                        ),
                        span,
                    );
                } else if let Some(ref ty) = arg_infos[0].ty
                    && !is_float_ty(ty)
                {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `print_float` expects `Float`, found `{}`",
                            format_type_expr(ty)
                        ),
                        args[0].span(),
                    );
                }
                return (Some(TypeExpr::unit()), Mode::global_shared());
            }
            _ => {}
        }

        // 2. Declared `fn`, `comptime fn`, or `extern fn`
        if let Some(sig) = self.fn_sigs.get(callee).cloned() {
            let tp_set: BTreeSet<String> = sig.type_params.iter().cloned().collect();
            let mut subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
            if args.len() != sig.params.len() {
                self.emit(
                    "E-Arity-Mismatch",
                    format!(
                        "function `{callee}` expects {} arg(s), got {}",
                        sig.params.len(),
                        args.len()
                    ),
                    span,
                );
            } else {
                for (i, (param_ty, arg_info)) in sig.params.iter().zip(arg_infos.iter()).enumerate()
                {
                    if let Some(ref act_ty) = arg_info.ty {
                        let ok = if tp_set.is_empty() {
                            self.types_compatible(param_ty, act_ty)
                        } else {
                            self.unify_type_params(param_ty, act_ty, &tp_set, &mut subst)
                        };
                        if !ok {
                            let expected_shown = if subst.is_empty() {
                                param_ty.clone()
                            } else {
                                subst_type(param_ty, &subst)
                            };
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "call to `{callee}` arg {} expects `{}`, found `{}`",
                                    i + 1,
                                    format_type_expr(&expected_shown),
                                    format_type_expr(act_ty)
                                ),
                                args[i].span(),
                            );
                        }
                    }
                }
            }
            let instantiated_ret = if subst.is_empty() {
                sig.ret_ty
            } else {
                subst_type(&sig.ret_ty, &subst)
            };
            let ret_mode = instantiated_ret.mode;
            return (Some(instantiated_ret), ret_mode);
        }

        // 3. Enum constructor `Enum::Variant(...)`
        if let Some((enum_name, variant_name)) = callee.rsplit_once("::")
            && let Some(edecl) = self.enums.get(enum_name).cloned()
        {
            if let Some(variant) = edecl.variants.iter().find(|v| v.name == variant_name) {
                let tp_set: BTreeSet<String> = edecl.type_params.iter().cloned().collect();
                let mut subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                if args.len() != variant.fields.len() {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!(
                            "enum constructor `{callee}` expects {} field(s), got {}",
                            variant.fields.len(),
                            args.len()
                        ),
                        span,
                    );
                } else {
                    for (i, (fty, arg_info)) in
                        variant.fields.iter().zip(arg_infos.iter()).enumerate()
                    {
                        if let Some(ref act_ty) = arg_info.ty {
                            let ok = if tp_set.is_empty() {
                                self.types_compatible(fty, act_ty)
                            } else {
                                self.unify_type_params(fty, act_ty, &tp_set, &mut subst)
                            };
                            if !ok {
                                let expected_shown = if subst.is_empty() {
                                    fty.clone()
                                } else {
                                    subst_type(fty, &subst)
                                };
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "enum constructor `{callee}` field {} expects `{}`, found `{}`",
                                        i + 1,
                                        format_type_expr(&expected_shown),
                                        format_type_expr(act_ty)
                                    ),
                                    args[i].span(),
                                );
                            }
                        }
                    }
                }
                let resolved_args: Vec<TypeExpr> = if !edecl.type_params.is_empty()
                    && edecl.type_params.iter().all(|tp| subst.contains_key(tp))
                {
                    edecl
                        .type_params
                        .iter()
                        .filter_map(|tp| subst.get(tp).cloned())
                        .collect()
                } else {
                    Vec::new()
                };
                return (
                    Some(TypeExpr::named_with_args(enum_name, resolved_args)),
                    Mode::global_shared(),
                );
            } else {
                self.emit(
                    "E-Unknown-Fn",
                    format!("unknown variant `{variant_name}` on enum `{enum_name}`"),
                    span,
                );
                return (None, Mode::global_shared());
            }
        }

        // 4. Local closure variable in `env`
        if let Some(binding) = env.get(callee).cloned() {
            if let Some(ref bty) = binding.ty {
                match &unwrap_refined(bty).kind {
                    TypeKind::Fn { params, ret, .. } => {
                        if args.len() != params.len() {
                            self.emit(
                                "E-Arity-Mismatch",
                                format!(
                                    "closure `{callee}` expects {} arg(s), got {}",
                                    params.len(),
                                    args.len()
                                ),
                                span,
                            );
                        } else {
                            for (i, (pty, arg_info)) in
                                params.iter().zip(arg_infos.iter()).enumerate()
                            {
                                if let Some(ref act_ty) = arg_info.ty
                                    && !self.types_compatible(pty, act_ty)
                                {
                                    self.emit(
                                        "E-Type-Mismatch",
                                        format!(
                                            "closure `{callee}` arg {} expects `{}`, found `{}`",
                                            i + 1,
                                            format_type_expr(pty),
                                            format_type_expr(act_ty)
                                        ),
                                        args[i].span(),
                                    );
                                }
                            }
                        }
                        return (Some((**ret).clone()), ret.mode);
                    }
                    _ => {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "cannot call non-function binding `{callee}` of type `{}`",
                                format_type_expr(bty)
                            ),
                            span,
                        );
                        return (None, Mode::global_shared());
                    }
                }
            }
            return (None, Mode::global_shared());
        }

        // 5. Unknown callee in runtime `Exec` context
        if ctx_universe == Universe::Exec {
            self.emit(
                "E-Unknown-Fn",
                format!(
                    "unknown function or constructor `{callee}` (declare with `fn` or `extern fn`)"
                ),
                span,
            );
        }
        (None, Mode::global_shared())
    }

    fn lookup_field_type(&self, base_ty: &TypeExpr, field: &str) -> Option<TypeExpr> {
        match &unwrap_refined(base_ty).kind {
            TypeKind::Named {
                name, type_args, ..
            } => self.structs.get(name).and_then(|st| {
                let raw_ty = st.fields.iter().find(|f| f.name == field).map(|f| &f.ty)?;
                if st.type_params.is_empty() || type_args.is_empty() {
                    Some(raw_ty.clone())
                } else {
                    let subst: BTreeMap<String, TypeExpr> = st
                        .type_params
                        .iter()
                        .zip(type_args.iter())
                        .map(|(tp, arg)| (tp.clone(), arg.clone()))
                        .collect();
                    Some(subst_type(raw_ty, &subst))
                }
            }),
            TypeKind::Tuple(elems) => field
                .parse::<usize>()
                .ok()
                .and_then(|idx| elems.get(idx).cloned()),
            _ => None,
        }
    }

    fn unify_type_params(
        &self,
        pattern: &TypeExpr,
        actual: &TypeExpr,
        type_params: &BTreeSet<String>,
        subst: &mut BTreeMap<String, TypeExpr>,
    ) -> bool {
        let p = unwrap_refined(pattern);
        let a = unwrap_refined(actual);
        if let TypeKind::Named {
            name, type_args, ..
        } = &p.kind
            && type_args.is_empty()
            && type_params.contains(name)
        {
            if let Some(prev) = subst.get(name).cloned() {
                return self.types_compatible(&prev, a);
            }
            subst.insert(name.clone(), a.clone());
            return true;
        }
        match (&p.kind, &a.kind) {
            (TypeKind::Tuple(t1), TypeKind::Tuple(t2)) => {
                t1.len() == t2.len()
                    && t1
                        .iter()
                        .zip(t2.iter())
                        .all(|(x, y)| self.unify_type_params(x, y, type_params, subst))
            }
            (
                TypeKind::Named {
                    name: n1,
                    type_args: a1,
                    ..
                },
                TypeKind::Named {
                    name: n2,
                    type_args: a2,
                    ..
                },
            ) => {
                if n1 != n2 {
                    return false;
                }
                if !a1.is_empty() && a1.len() == a2.len() {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| self.unify_type_params(x, y, type_params, subst))
                } else {
                    true
                }
            }
            (
                TypeKind::Fn {
                    params: p1,
                    ret: r1,
                    ..
                },
                TypeKind::Fn {
                    params: p2,
                    ret: r2,
                    ..
                },
            ) => {
                p1.len() == p2.len()
                    && p1
                        .iter()
                        .zip(p2.iter())
                        .all(|(x, y)| self.unify_type_params(x, y, type_params, subst))
                    && self.unify_type_params(r1, r2, type_params, subst)
            }
            _ => self.types_compatible(p, a),
        }
    }

    fn types_compatible(&self, expected: &TypeExpr, actual: &TypeExpr) -> bool {
        let e = unwrap_refined(expected);
        let a = unwrap_refined(actual);
        match (&e.kind, &a.kind) {
            (TypeKind::Unit, TypeKind::Unit) => true,
            (TypeKind::Bool, TypeKind::Bool) => true,
            (TypeKind::Float, TypeKind::Float) => true,
            (TypeKind::String, TypeKind::String) => true,
            (TypeKind::View, TypeKind::View) => true,
            (
                TypeKind::Int | TypeKind::Nat,
                TypeKind::Int
                | TypeKind::Nat
                | TypeKind::U8
                | TypeKind::U32
                | TypeKind::U64
                | TypeKind::I64
                | TypeKind::Usize,
            ) => true,
            (
                TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::I64 | TypeKind::Usize,
                TypeKind::Int | TypeKind::Nat,
            ) => true,
            (TypeKind::U8, TypeKind::U8)
            | (TypeKind::U32, TypeKind::U32)
            | (TypeKind::U64, TypeKind::U64)
            | (TypeKind::I64, TypeKind::I64)
            | (TypeKind::Usize, TypeKind::Usize) => true,
            (TypeKind::Cap(c1), TypeKind::Cap(c2)) => c1 == c2,
            (TypeKind::Tuple(t1), TypeKind::Tuple(t2)) => {
                t1.len() == t2.len()
                    && t1
                        .iter()
                        .zip(t2.iter())
                        .all(|(x, y)| self.types_compatible(x, y))
            }
            (
                TypeKind::Named {
                    name: n1,
                    type_args: a1,
                    ..
                },
                TypeKind::Named {
                    name: n2,
                    type_args: a2,
                    ..
                },
            ) => {
                if n1 != n2 {
                    return false;
                }
                if n1 == "Array" {
                    if let (Some(e1), Some(e2)) = (a1.first(), a2.first()) {
                        return self.types_compatible(e1, e2);
                    }
                    return true;
                }
                if !a1.is_empty() && a1.len() == a2.len() {
                    a1.iter()
                        .zip(a2.iter())
                        .all(|(x, y)| self.types_compatible(x, y))
                } else {
                    true
                }
            }
            (
                TypeKind::Fn {
                    params: p1,
                    ret: r1,
                    ..
                },
                TypeKind::Fn {
                    params: p2,
                    ret: r2,
                    ..
                },
            ) => {
                p1.len() == p2.len()
                    && p1
                        .iter()
                        .zip(p2.iter())
                        .all(|(x, y)| self.types_compatible(x, y))
                    && self.types_compatible(r1, r2)
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bind_pattern_vars(
        &self,
        pat: &Pattern,
        scrut_ty: Option<&TypeExpr>,
        env: &mut BTreeMap<String, Binding>,
        is_secret: bool,
        locality: Locality,
        recorded_bindings: &mut Vec<(String, Grade, Mode)>,
        fn_meta: &mut FnZoomMeta,
    ) {
        match pat {
            Pattern::Var(name, _) if name != "_" => {
                let mode = Mode::new(Uniqueness::Aliased, Linearity::Many, locality);
                let binding = Binding {
                    name: name.clone(),
                    ty: scrut_ty.cloned(),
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
                };
                fn_meta.bindings.insert(name.clone(), binding.clone());
                env.insert(name.clone(), binding);
                recorded_bindings.push((name.clone(), Grade::Omega, mode));
            }
            Pattern::Tuple(pats, _) => {
                let elem_tys: Option<&[TypeExpr]> = scrut_ty.and_then(|t| match &unwrap_refined(t).kind {
                    TypeKind::Tuple(elems) => Some(elems.as_slice()),
                    _ => None,
                });
                for (i, p) in pats.iter().enumerate() {
                    let sub_ty = elem_tys.and_then(|es| es.get(i));
                    self.bind_pattern_vars(
                        p,
                        sub_ty,
                        env,
                        is_secret,
                        locality,
                        recorded_bindings,
                        fn_meta,
                    );
                }
            }
            Pattern::Struct { name, fields, .. } => {
                let sdecl = self.structs.get(name);
                let subst: BTreeMap<String, TypeExpr> = sdecl
                    .zip(scrut_ty.and_then(|t| match &unwrap_refined(t).kind {
                        TypeKind::Named { type_args, .. } => Some(type_args.as_slice()),
                        _ => None,
                    }))
                    .map(|(st, args)| {
                        st.type_params
                            .iter()
                            .zip(args.iter())
                            .map(|(tp, a)| (tp.clone(), a.clone()))
                            .collect()
                    })
                    .unwrap_or_default();
                for (fname, p) in fields {
                    let sub_ty = sdecl
                        .and_then(|st| st.fields.iter().find(|f| f.name == *fname))
                        .map(|f| {
                            if subst.is_empty() {
                                f.ty.clone()
                            } else {
                                subst_type(&f.ty, &subst)
                            }
                        });
                    self.bind_pattern_vars(
                        p,
                        sub_ty.as_ref(),
                        env,
                        is_secret,
                        locality,
                        recorded_bindings,
                        fn_meta,
                    );
                }
            }
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let resolved_enum: Option<&EnumDecl> = enum_name
                    .as_deref()
                    .and_then(|en| self.enums.get(en))
                    .or_else(|| {
                        scrut_ty.and_then(|t| match &unwrap_refined(t).kind {
                            TypeKind::Named { name, .. } => self.enums.get(name),
                            _ => None,
                        })
                    })
                    .or_else(|| {
                        self.enums
                            .values()
                            .find(|ed| ed.variants.iter().any(|v| v.name == *variant))
                    });
                let subst: BTreeMap<String, TypeExpr> = resolved_enum
                    .zip(scrut_ty.and_then(|t| match &unwrap_refined(t).kind {
                        TypeKind::Named { type_args, .. } => Some(type_args.as_slice()),
                        _ => None,
                    }))
                    .map(|(ed, args)| {
                        ed.type_params
                            .iter()
                            .zip(args.iter())
                            .map(|(tp, a)| (tp.clone(), a.clone()))
                            .collect()
                    })
                    .unwrap_or_default();
                let field_tys: Option<&[TypeExpr]> = resolved_enum
                    .and_then(|ed| ed.variants.iter().find(|v| v.name == *variant))
                    .map(|v| v.fields.as_slice());
                for (i, p) in fields.iter().enumerate() {
                    let sub_ty = field_tys.and_then(|fs| fs.get(i)).map(|fty| {
                        if subst.is_empty() {
                            fty.clone()
                        } else {
                            subst_type(fty, &subst)
                        }
                    });
                    self.bind_pattern_vars(
                        p,
                        sub_ty.as_ref(),
                        env,
                        is_secret,
                        locality,
                        recorded_bindings,
                        fn_meta,
                    );
                }
            }
            Pattern::Wildcard(_)
            | Pattern::Unit(_)
            | Pattern::Int(_, _)
            | Pattern::Bool(_, _)
            | Pattern::Var(_, _) => {}
        }
    }

    fn check_smt_assert(&mut self, expr: &Expr, smt_facts: &mut SmtFactEnv, span: Span) {
        let Some(goal_vcs) = lower_assert_vcs(expr) else {
            // Non-linear, IEEE-754 Float, or uninterpreted formula — handled outside Tier-1 LIA (ADR-019).
            return;
        };
        if goal_vcs.is_empty() {
            return;
        }
        // Keep IEEE-754 Float variables strictly out of exact integer LIA lowering (ADR-019).
        let mentions_float_var = goal_vcs.iter().any(|(extra, goals)| {
            extra.iter().any(|a| smt_facts.atom_mentions_float(a))
                || goals.iter().any(|a| smt_facts.atom_mentions_float(a))
        });
        if mentions_float_var {
            return;
        }
        let base_assumptions = smt_facts.build_assumptions();
        let solver = OxizSolver::new();
        let mut all_verified = true;

        for (idx, (extra_assumptions, goals)) in goal_vcs.iter().enumerate() {
            let mut assumptions = base_assumptions.clone();
            assumptions.extend(extra_assumptions.iter().cloned());
            let vc = RefinementVc::new(
                format!("proof_assert_{}_{}_{}", span.line, span.col, idx),
                assumptions,
                goals.clone(),
            );
            match solver.solve_vc(&vc) {
                SmtVerdict::Verified(_cert) => {}
                SmtVerdict::Sat(model) => {
                    self.emit(
                        "E-SMT-Refuted",
                        format!(
                            "Tier-1 SMT (`oxiz`) refuted `proof {{ assert {expr}; }}` with counterexample {{{model}}}"
                        ),
                        span,
                    );
                    return;
                }
                SmtVerdict::Counterexample(msg) => {
                    self.emit(
                        "E-SMT-Refuted",
                        format!(
                            "Tier-1 SMT (`oxiz`) refuted `proof {{ assert {expr}; }}` with counterexample {msg}"
                        ),
                        span,
                    );
                    return;
                }
                SmtVerdict::Unknown(_) => {
                    all_verified = false;
                }
            }
        }

        if all_verified {
            self.smt_discharged += 1;
            extract_linear_conjuncts(expr, &mut smt_facts.atoms);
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
                        ty: Some((**base).clone()),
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

    /// Enforces `T-DependentIndex-Pure`, `T-DefEq-Pure` (`ADR-013` Gap 2), and no-strings-in-logic
    /// (`E-Spec-StringLogic`) on any `Prop_0` expression (dependent type index, refinement predicate,
    /// `defeq`, `decreases`, `assert`, `spec` invariant, `zoom` witness).
    fn check_prop0_expr(&mut self, expr: &Expr, env: &BTreeMap<String, Binding>, context: &str) {
        if let Some(str_span) = contains_string_literal(expr) {
            self.emit(
                "E-Spec-StringLogic",
                format!(
                    "string literal is forbidden inside {context} — write first-class `Prop_0` logic directly"
                ),
                str_span,
            );
        }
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

    fn collect_expr_effects(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
    ) -> Vec<EffectLabel> {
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
                        ty: Some(TypeExpr {
                            grade: Grade::Omega,
                            mode: Mode::global_shared(),
                            is_secret: false,
                            kind: TypeKind::Cap(effect_name.clone()),
                        }),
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
                            self.collect_expr_effects_inner(
                                &Expr::Block(then_block.clone()),
                                env,
                                out,
                            );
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
            Expr::Closure { .. }
            | Expr::Thunk { .. }
            | Expr::Forall { .. }
            | Expr::Exists { .. } => {}
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::Float(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::Var(_, _) => {}
        }
    }

    fn collect_spec_scope_names(spec: &SpecDecl, out: &mut BTreeSet<String>) {
        out.insert(spec.name.clone());
        let mut bound = BTreeSet::new();
        for inv in &spec.invariants {
            collect_free_vars(inv, &mut bound, out);
        }
        for pred in &spec.predicates {
            out.insert(pred.name.clone());
            let mut p_bound = BTreeSet::new();
            for p in &pred.params {
                out.insert(p.name.clone());
                p_bound.insert(p.name.clone());
            }
            collect_free_vars(&pred.body, &mut p_bound, out);
        }
        for op in &spec.ops {
            out.insert(op.name.clone());
            let mut o_bound = BTreeSet::new();
            for p in &op.params {
                out.insert(p.name.clone());
                o_bound.insert(p.name.clone());
            }
            if let Some(ens) = &op.ensures {
                collect_free_vars(ens, &mut o_bound, out);
            }
        }
    }

    fn check_zoom(&mut self, zoom: &ZoomDecl) {
        // 1. Require source_layer & target_layer to resolve to real module declarations
        let src_known = self.fn_sigs.contains_key(&zoom.source_layer)
            || self.specs.contains_key(&zoom.source_layer)
            || self.zoom_edge_defs.contains_key(&zoom.source_layer);
        let tgt_known = self.specs.contains_key(&zoom.target_layer)
            || self.fn_sigs.contains_key(&zoom.target_layer);

        if !src_known {
            self.emit(
                "E-Zoom-UnknownLayer",
                format!(
                    "zoom `{}` references unknown source layer `{}` (expected a declared `fn`, `extern fn`, `spec`, or `zoom`)",
                    zoom.name, zoom.source_layer
                ),
                zoom.span,
            );
        }
        if !tgt_known {
            self.emit(
                "E-Zoom-UnknownLayer",
                format!(
                    "zoom `{}` references unknown target layer `{}` (expected a declared `spec`, `fn`, or `extern fn`)",
                    zoom.name, zoom.target_layer
                ),
                zoom.span,
            );
        }

        // 2. Build REAL binding environment from source function (and spec ops/predicates/state)
        let fn_meta_opt = self.fn_zoom_meta.get(&zoom.source_layer).cloned();
        let zoom_env: BTreeMap<String, Binding> = fn_meta_opt
            .as_ref()
            .map(|m| m.bindings.clone())
            .unwrap_or_default();

        let mut allowed_vars: BTreeSet<String> = zoom_env.keys().cloned().collect();
        allowed_vars.insert("res".to_string());
        allowed_vars.insert("old".to_string());
        for w in &zoom.witnesses {
            allowed_vars.insert(w.name.clone());
        }
        if let Some(src_spec) = self.specs.get(&zoom.source_layer) {
            Self::collect_spec_scope_names(src_spec, &mut allowed_vars);
        }
        if let Some(tgt_spec) = self.specs.get(&zoom.target_layer) {
            Self::collect_spec_scope_names(tgt_spec, &mut allowed_vars);
        }
        for name in self.fn_sigs.keys() {
            allowed_vars.insert(name.clone());
        }
        for name in self.structs.keys() {
            allowed_vars.insert(name.clone());
        }
        for name in self.enums.keys() {
            allowed_vars.insert(name.clone());
        }
        for name in self.effects.keys() {
            allowed_vars.insert(name.clone());
        }

        // Validate Prop_0 purity + Obs_0 isolation + E-Spec-StringLogic + unbound variable check
        for inv in &zoom.invariants {
            self.check_prop0_expr(inv, &zoom_env, "zoom invariant");
            if src_known && tgt_known {
                let mut bound = BTreeSet::new();
                let mut free = BTreeSet::new();
                collect_free_vars(inv, &mut bound, &mut free);
                for v in free {
                    if let Some((prefix, _)) = v.rsplit_once("::")
                        && self.enums.contains_key(prefix)
                    {
                        continue;
                    }
                    if !allowed_vars.contains(&v) {
                        self.emit(
                            "E-Zoom-UnboundVar",
                            format!(
                                "zoom `{}` invariant references unbound identifier `{v}` not in `{}` or `{}`",
                                zoom.name, zoom.source_layer, zoom.target_layer
                            ),
                            inv.span(),
                        );
                    }
                }
            }
        }
        for w in &zoom.witnesses {
            self.check_prop0_expr(&w.expr, &zoom_env, &format!("zoom witness `{}`", w.name));
            if src_known && tgt_known {
                let mut bound = BTreeSet::new();
                let mut free = BTreeSet::new();
                collect_free_vars(&w.expr, &mut bound, &mut free);
                for v in free {
                    if let Some((prefix, _)) = v.rsplit_once("::")
                        && self.enums.contains_key(prefix)
                    {
                        continue;
                    }
                    if !allowed_vars.contains(&v) {
                        self.emit(
                            "E-Zoom-UnboundVar",
                            format!(
                                "zoom `{}` witness `{}` references unbound identifier `{v}` not in `{}` or `{}`",
                                zoom.name, w.name, zoom.source_layer, zoom.target_layer
                            ),
                            w.span,
                        );
                    }
                }
            }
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

        // 3. Derive `lexical_discharge_proved` from the actual checked source function AST!
        let mut mode_boundaries = Vec::with_capacity(zoom.mode_rules.len());
        for m in &zoom.mode_rules {
            let lexical_discharge_proved = if let Some(ref fn_meta) = fn_meta_opt {
                if !fn_meta.bindings.contains_key(&m.binding) {
                    self.emit(
                        "E-Zoom-UnboundVar",
                        format!(
                            "zoom `{}` mode rule references unbound variable `{}` not present in `{}`",
                            zoom.name, m.binding, zoom.source_layer
                        ),
                        m.span,
                    );
                }
                m.lexical_discharge_proved && fn_meta.deferred_bindings.contains(&m.binding)
            } else {
                // Abstract `spec` or `extern fn` layer (no body to inspect)
                m.lexical_discharge_proved
            };
            mode_boundaries.push(ModeBoundary {
                name: m.binding.clone(),
                low_mode: m.low_mode,
                high_mode: m.high_mode,
                lexical_discharge_proved,
            });
        }

        // 4. Derive `outer_context_cannot_intercept` from actual checked `provide`/effect row!
        let mut effect_boundaries = Vec::with_capacity(zoom.effect_rules.len());
        for e in &zoom.effect_rules {
            let outer_context_cannot_intercept = if !e.retained_in_high {
                if let Some(ref fn_meta) = fn_meta_opt {
                    let locally_contained = fn_meta.provided_effects.contains(&e.effect)
                        || !fn_meta.outer_effects.contains(&e.effect);
                    e.outer_context_cannot_intercept && locally_contained
                } else {
                    e.outer_context_cannot_intercept
                }
            } else {
                e.outer_context_cannot_intercept
            };
            effect_boundaries.push(EffectBoundary {
                name: e.effect.clone(),
                is_private_provide: e.is_private_provide,
                outer_context_cannot_intercept,
                retained_in_high: e.retained_in_high,
            });
        }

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

fn unwrap_refined(ty: &TypeExpr) -> &TypeExpr {
    let mut cur = ty;
    while let TypeKind::Refined { base, .. } = &cur.kind {
        cur = base;
    }
    cur
}

fn is_int_family(ty: &TypeExpr) -> bool {
    matches!(
        unwrap_refined(ty).kind,
        TypeKind::Int
            | TypeKind::Nat
            | TypeKind::U8
            | TypeKind::U32
            | TypeKind::U64
            | TypeKind::I64
            | TypeKind::Usize
    )
}

fn is_float_ty(ty: &TypeExpr) -> bool {
    matches!(unwrap_refined(ty).kind, TypeKind::Float)
}

fn is_fixed_int_ty(ty: &TypeExpr) -> bool {
    matches!(
        unwrap_refined(ty).kind,
        TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::I64 | TypeKind::Usize
    )
}

fn merge_int_result_ty(lhs: Option<&TypeExpr>, rhs: Option<&TypeExpr>) -> TypeExpr {
    if let Some(lt) = lhs
        && is_fixed_int_ty(lt)
    {
        return unwrap_refined(lt).clone();
    }
    if let Some(rt) = rhs
        && is_fixed_int_ty(rt)
    {
        return unwrap_refined(rt).clone();
    }
    TypeExpr::int()
}

fn subst_type(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    if subst.is_empty() {
        return ty.clone();
    }
    match &ty.kind {
        TypeKind::Named {
            name,
            type_args,
            value_indices,
        } => {
            if type_args.is_empty()
                && value_indices.is_empty()
                && let Some(replacement) = subst.get(name)
            {
                return TypeExpr {
                    grade: ty.grade,
                    mode: ty.mode,
                    is_secret: ty.is_secret || replacement.is_secret,
                    kind: replacement.kind.clone(),
                };
            }
            TypeExpr {
                grade: ty.grade,
                mode: ty.mode,
                is_secret: ty.is_secret,
                kind: TypeKind::Named {
                    name: name.clone(),
                    type_args: type_args.iter().map(|t| subst_type(t, subst)).collect(),
                    value_indices: value_indices.clone(),
                },
            }
        }
        TypeKind::Refined { var, base, pred } => TypeExpr {
            grade: ty.grade,
            mode: ty.mode,
            is_secret: ty.is_secret,
            kind: TypeKind::Refined {
                var: var.clone(),
                base: Box::new(subst_type(base, subst)),
                pred: pred.clone(),
            },
        },
        TypeKind::Tuple(elems) => TypeExpr {
            grade: ty.grade,
            mode: ty.mode,
            is_secret: ty.is_secret,
            kind: TypeKind::Tuple(elems.iter().map(|t| subst_type(t, subst)).collect()),
        },
        TypeKind::Fn {
            closure_mode,
            params,
            ret,
            effects,
        } => TypeExpr {
            grade: ty.grade,
            mode: ty.mode,
            is_secret: ty.is_secret,
            kind: TypeKind::Fn {
                closure_mode: *closure_mode,
                params: params.iter().map(|t| subst_type(t, subst)).collect(),
                ret: Box::new(subst_type(ret, subst)),
                effects: effects.clone(),
            },
        },
        _ => ty.clone(),
    }
}

fn is_bool_ty(ty: &TypeExpr) -> bool {
    matches!(unwrap_refined(ty).kind, TypeKind::Bool)
}

fn is_string_ty(ty: &TypeExpr) -> bool {
    matches!(unwrap_refined(ty).kind, TypeKind::String)
}

fn array_elem_type(ty: &TypeExpr) -> Option<TypeExpr> {
    match &unwrap_refined(ty).kind {
        TypeKind::Named {
            name, type_args, ..
        } if matches!(name.as_str(), "Array" | "Vec" | "Seq") => type_args.first().cloned(),
        _ => None,
    }
}

fn format_type_expr(ty: &TypeExpr) -> String {
    match &ty.kind {
        TypeKind::Unit => "()".to_string(),
        TypeKind::Bool => "Bool".to_string(),
        TypeKind::Nat => "Nat".to_string(),
        TypeKind::Int => "Int".to_string(),
        TypeKind::Float => "Float".to_string(),
        TypeKind::U8 => "U8".to_string(),
        TypeKind::U32 => "U32".to_string(),
        TypeKind::U64 => "U64".to_string(),
        TypeKind::I64 => "I64".to_string(),
        TypeKind::Usize => "Usize".to_string(),
        TypeKind::String => "String".to_string(),
        TypeKind::View => "View".to_string(),
        TypeKind::Cap(eff) => format!("Cap<{eff}>"),
        TypeKind::Named {
            name, type_args, ..
        } => {
            if type_args.is_empty() {
                name.clone()
            } else {
                let args: Vec<String> = type_args.iter().map(format_type_expr).collect();
                format!("{name}<{}>", args.join(", "))
            }
        }
        TypeKind::Refined { var, base, .. } => {
            format!("{{ {var}: {} | ... }}", format_type_expr(base))
        }
        TypeKind::Tuple(elems) => {
            let parts: Vec<String> = elems.iter().map(format_type_expr).collect();
            format!("({})", parts.join(", "))
        }
        TypeKind::Fn { params, ret, .. } => {
            let ps: Vec<String> = params.iter().map(format_type_expr).collect();
            format!("fn({}) -> {}", ps.join(", "), format_type_expr(ret))
        }
    }
}

fn record_type_smt_facts(name: &str, ty: &TypeExpr, facts: &mut SmtFactEnv) {
    if name == "_" {
        return;
    }
    let mut cur = ty;
    loop {
        match &cur.kind {
            TypeKind::Float => {
                facts.float_vars.insert(name.to_string());
                break;
            }
            TypeKind::Nat | TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::Usize => {
                facts.nat_vars.insert(name.to_string());
                break;
            }
            TypeKind::Refined { var, base, pred } => {
                if var == name && !is_float_ty(base) {
                    extract_linear_conjuncts(pred, &mut facts.atoms);
                }
                cur = base;
            }
            _ => break,
        }
    }
}

fn lower_linear_expr(expr: &Expr) -> Option<LinearExpr> {
    match expr {
        Expr::Int(n, _) => Some(LinearExpr::constant(*n)),
        Expr::Var(name, _) if !name.contains("::") => Some(LinearExpr::var(name)),
        Expr::Unary {
            op: UnOp::Neg,
            operand,
            ..
        } => lower_linear_expr(operand)?.checked_neg().ok(),
        Expr::Binary { op, lhs, rhs, .. } => {
            let l = lower_linear_expr(lhs)?;
            let r = lower_linear_expr(rhs)?;
            match op {
                BinOp::Add => l.checked_add(&r).ok(),
                BinOp::Sub => l.checked_sub(&r).ok(),
                BinOp::Mul => {
                    if l.coeffs.is_empty() {
                        r.checked_scale(l.constant).ok()
                    } else if r.coeffs.is_empty() {
                        l.checked_scale(r.constant).ok()
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn lower_arith_atom(expr: &Expr) -> Option<ArithAtom> {
    let Expr::Binary { op, lhs, rhs, .. } = expr else {
        return None;
    };
    let l = lower_linear_expr(lhs)?;
    let r = lower_linear_expr(rhs)?;
    match op {
        BinOp::Le => Some(ArithAtom::le(l, r)),
        BinOp::Lt => Some(ArithAtom::lt(l, r)),
        BinOp::Ge => Some(ArithAtom::ge(l, r)),
        BinOp::Gt => Some(ArithAtom::gt(l, r)),
        BinOp::Eq => Some(ArithAtom::eq(l, r)),
        _ => None,
    }
}

fn negate_linear_atom(expr: &Expr) -> Option<ArithAtom> {
    let Expr::Binary { op, lhs, rhs, .. } = expr else {
        return None;
    };
    let l = lower_linear_expr(lhs)?;
    let r = lower_linear_expr(rhs)?;
    match op {
        BinOp::Le => Some(ArithAtom::gt(l, r)),
        BinOp::Lt => Some(ArithAtom::ge(l, r)),
        BinOp::Ge => Some(ArithAtom::lt(l, r)),
        BinOp::Gt => Some(ArithAtom::le(l, r)),
        BinOp::Ne => Some(ArithAtom::eq(l, r)),
        _ => None,
    }
}

fn extract_linear_conjuncts(expr: &Expr, out: &mut Vec<ArithAtom>) {
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            extract_linear_conjuncts(lhs, out);
            extract_linear_conjuncts(rhs, out);
        }
        _ => {
            if let Some(atom) = lower_arith_atom(expr) {
                out.push(atom);
            }
        }
    }
}

/// Lowers a `proof { assert expr; }` formula into one or more `(extra_assumptions, goals)` VCs.
/// Returns `None` if `expr` contains non-linear, uninterpreted, or quantifier subterms (Tier 3 Lean).
fn lower_assert_vcs(expr: &Expr) -> Option<Vec<(Vec<ArithAtom>, Vec<ArithAtom>)>> {
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            let mut left = lower_assert_vcs(lhs)?;
            let right = lower_assert_vcs(rhs)?;
            left.extend(right);
            Some(left)
        }
        Expr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
            ..
        } => {
            let mut ante = Vec::new();
            collect_strict_linear_conjuncts(lhs, &mut ante)?;
            let mut sub = lower_assert_vcs(rhs)?;
            for (extra, _) in &mut sub {
                extra.extend(ante.iter().cloned());
            }
            Some(sub)
        }
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
            ..
        } => {
            let l = lower_linear_expr(lhs)?;
            let r = lower_linear_expr(rhs)?;
            // `assumptions => (l != r)` is valid iff `(assumptions /\ l == r) => (0 <= -1)` is valid.
            Some(vec![(
                vec![ArithAtom::eq(l, r)],
                vec![ArithAtom::le(
                    LinearExpr::constant(0),
                    LinearExpr::constant(-1),
                )],
            )])
        }
        _ => {
            let atom = lower_arith_atom(expr)?;
            Some(vec![(Vec::new(), vec![atom])])
        }
    }
}

fn collect_strict_linear_conjuncts(expr: &Expr, out: &mut Vec<ArithAtom>) -> Option<()> {
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            collect_strict_linear_conjuncts(lhs, out)?;
            collect_strict_linear_conjuncts(rhs, out)?;
            Some(())
        }
        _ => {
            out.push(lower_arith_atom(expr)?);
            Some(())
        }
    }
}

fn collect_assigned_vars_block(block: &Block) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    collect_assigned_vars_block_inner(block, &mut out);
    out
}

fn collect_assigned_vars_block_inner(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Assign { name, .. } => {
                out.insert(name.clone());
            }
            Stmt::Defer { body, .. }
            | Stmt::For { body, .. }
            | Stmt::While { body, .. }
            | Stmt::Loop { body, .. } => {
                collect_assigned_vars_block_inner(body, out);
            }
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                collect_assigned_vars_block_inner(then_block, out);
                if let Some(eb) = else_block {
                    collect_assigned_vars_block_inner(eb, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_var_assigns_in_block<'a>(
    block: &'a Block,
    var: &str,
    let_defs: &mut BTreeMap<String, &'a Expr>,
    assigns: &mut Vec<&'a Expr>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                let_defs.insert(name.clone(), value);
            }
            Stmt::Assign { name, value, .. } if name == var => {
                assigns.push(value);
            }
            Stmt::Defer { body, .. }
            | Stmt::For { body, .. }
            | Stmt::While { body, .. }
            | Stmt::Loop { body, .. } => {
                collect_var_assigns_in_block(body, var, let_defs, assigns);
            }
            Stmt::If {
                then_block,
                else_block,
                ..
            } => {
                collect_var_assigns_in_block(then_block, var, let_defs, assigns);
                if let Some(eb) = else_block {
                    collect_var_assigns_in_block(eb, var, let_defs, assigns);
                }
            }
            _ => {}
        }
    }
}

/// Checks if an assignment RHS `expr` for variable `var` is monotonically non-increasing
/// (e.g. `var - k` with `k >= 0`, or midpoint `lo + (var - lo) / 2` when `lo < var` holds).
fn is_monotone_non_increasing(
    var: &str,
    expr: &Expr,
    let_defs: &BTreeMap<String, &Expr>,
    loop_cond: Option<&Expr>,
) -> bool {
    if let Expr::Var(alias, _) = expr
        && let Some(def) = let_defs.get(alias)
    {
        return is_monotone_non_increasing(var, def, let_defs, loop_cond);
    }
    // `var - k` with `k >= 0`
    if let Some(lin) = lower_linear_expr(expr)
        && lin.coeffs.len() == 1
        && lin.coeffs.get(var) == Some(&1)
        && lin.constant <= 0
    {
        return true;
    }
    // Binary-search midpoint `lo + (var - lo) / 2` under `lo < var`
    if let Expr::Binary {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = expr
        && let Expr::Var(lo_name, _) = lhs.as_ref()
        && let Expr::Binary {
            op: BinOp::Div,
            lhs: div_lhs,
            rhs: div_rhs,
            ..
        } = rhs.as_ref()
        && matches!(div_rhs.as_ref(), Expr::Int(2, _))
        && let Expr::Binary {
            op: BinOp::Sub,
            lhs: sub_l,
            rhs: sub_r,
            ..
        } = div_lhs.as_ref()
        && matches!(sub_l.as_ref(), Expr::Var(v, _) if v == var)
        && matches!(sub_r.as_ref(), Expr::Var(l, _) if l == lo_name)
        && let Some(cond) = loop_cond
    {
        let mut cond_atoms = Vec::new();
        extract_linear_conjuncts(cond, &mut cond_atoms);
        let has_lo_lt_var = cond_atoms.iter().any(|a| {
            a.op == qme_smt::ArithOp::Lt
                && a.lhs == LinearExpr::var(lo_name)
                && a.rhs == LinearExpr::var(var)
        });
        if has_lo_lt_var {
            return true;
        }
    }
    false
}

fn is_monotone_non_decreasing(var: &str, expr: &Expr, let_defs: &BTreeMap<String, &Expr>) -> bool {
    if let Expr::Var(alias, _) = expr
        && let Some(def) = let_defs.get(alias)
    {
        return is_monotone_non_decreasing(var, def, let_defs);
    }
    if let Some(lin) = lower_linear_expr(expr)
        && lin.coeffs.len() == 1
        && lin.coeffs.get(var) == Some(&1)
        && lin.constant >= 0
    {
        return true;
    }
    false
}

/// Widens pre-loop SMT facts safely for a loop body: drops exact equalities for loop-mutated
/// variables while preserving sound inductive upper/lower bounds from monotone updates.
fn widen_smt_for_loop(
    pre: &SmtFactEnv,
    loop_cond: Option<&Expr>,
    body: &Block,
    assigned: &BTreeSet<String>,
) -> SmtFactEnv {
    let mut widened = pre.clone();
    let mut inductive_bounds = Vec::new();

    for v in assigned {
        if let Some(init_expr) = pre.var_init.get(v) {
            let init_is_invariant = init_expr.coeffs.keys().all(|k| !assigned.contains(k));
            if init_is_invariant {
                let mut let_defs = BTreeMap::new();
                let mut assigns = Vec::new();
                collect_var_assigns_in_block(body, v, &mut let_defs, &mut assigns);
                if !assigns.is_empty() {
                    if assigns
                        .iter()
                        .all(|rhs| is_monotone_non_increasing(v, rhs, &let_defs, loop_cond))
                    {
                        inductive_bounds.push(ArithAtom::le(LinearExpr::var(v), init_expr.clone()));
                    } else if assigns
                        .iter()
                        .all(|rhs| is_monotone_non_decreasing(v, rhs, &let_defs))
                    {
                        inductive_bounds.push(ArithAtom::ge(LinearExpr::var(v), init_expr.clone()));
                    }
                }
            }
        }
        widened.invalidate_var(v);
    }
    widened.atoms.extend(inductive_bounds);
    widened
}

fn contains_string_literal(expr: &Expr) -> Option<Span> {
    match expr {
        Expr::Str(_, span) => Some(*span),
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Var(_, _) => None,
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            contains_string_literal(lhs).or_else(|| contains_string_literal(rhs))
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Forall { body: operand, .. }
        | Expr::Exists { body: operand, .. } => contains_string_literal(operand),
        Expr::Index { base, index, .. } => {
            contains_string_literal(base).or_else(|| contains_string_literal(index))
        }
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. }
        | Expr::ObsProbe { args, .. }
        | Expr::ObsDiagram { args, .. } => args.iter().find_map(contains_string_literal),
        Expr::MethodCall { receiver, args, .. } => {
            contains_string_literal(receiver).or_else(|| args.iter().find_map(contains_string_literal))
        }
        Expr::StructLit { fields, .. } => {
            fields.iter().find_map(|(_, v)| contains_string_literal(v))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => contains_string_literal(scrutinee).or_else(|| {
            arms.iter().find_map(|a| {
                a.guard
                    .as_ref()
                    .and_then(contains_string_literal)
                    .or_else(|| contains_string_literal(&a.body))
            })
        }),
        Expr::Region { body, .. } | Expr::Provide { body, .. } | Expr::Block(body) => {
            contains_string_literal_block(body)
        }
    }
}

fn contains_string_literal_block(block: &Block) -> Option<Span> {
    for stmt in &block.stmts {
        let hit = match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => contains_string_literal(value),
            Stmt::IndexAssign { index, value, .. } => {
                contains_string_literal(index).or_else(|| contains_string_literal(value))
            }
            Stmt::Defer { cleanup, body, .. } => {
                contains_string_literal(cleanup).or_else(|| contains_string_literal_block(body))
            }
            Stmt::For {
                start, end, body, ..
            } => contains_string_literal(start)
                .or_else(|| contains_string_literal(end))
                .or_else(|| contains_string_literal_block(body)),
            Stmt::While { cond, body, .. } => {
                contains_string_literal(cond).or_else(|| contains_string_literal_block(body))
            }
            Stmt::Loop { body, .. } => contains_string_literal_block(body),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => contains_string_literal(cond)
                .or_else(|| contains_string_literal_block(then_block))
                .or_else(|| {
                    else_block
                        .as_ref()
                        .and_then(contains_string_literal_block)
                }),
            Stmt::ProofBlock { stmts, .. } => stmts.iter().find_map(|ps| match ps {
                ProofStmt::Decreases(e, _) | ProofStmt::Assert(e, _) => contains_string_literal(e),
                ProofStmt::DefEq { lhs, rhs, .. } => {
                    contains_string_literal(lhs).or_else(|| contains_string_literal(rhs))
                }
            }),
            Stmt::ObsBlock { exprs, .. } => exprs.iter().find_map(contains_string_literal),
        };
        if hit.is_some() {
            return hit;
        }
    }
    block
        .tail_expr
        .as_deref()
        .and_then(contains_string_literal)
}

fn pattern_is_irrefutable(pat: &Pattern) -> bool {
    match pat {
        Pattern::Wildcard(_) | Pattern::Var(_, _) | Pattern::Unit(_) => true,
        Pattern::Tuple(pats, _) => pats.iter().all(pattern_is_irrefutable),
        Pattern::Struct { fields, .. } => fields.iter().all(|(_, p)| pattern_is_irrefutable(p)),
        Pattern::Int(_, _) | Pattern::Bool(_, _) | Pattern::Enum { .. } => false,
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
    ty: Option<TypeExpr>,
    universe: Universe,
    mode: Mode,
    cap_effect: Option<String>,
    is_secret: bool,
}

impl ExprInfo {
    fn pure_exec() -> Self {
        Self {
            ty: None,
            universe: Universe::Exec,
            mode: Mode::global_shared(),
            cap_effect: None,
            is_secret: false,
        }
    }

    fn pure_exec_ty(ty: TypeExpr) -> Self {
        Self {
            ty: Some(ty),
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
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _) => (TermKind::PureValue, Universe::Exec, false, false),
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
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _) => {}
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
