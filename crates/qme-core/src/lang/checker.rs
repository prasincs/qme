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
    BinOp, Block, EffectDecl, EffectOp, EnumDecl, Expr, ExternFnDecl, FnDecl, HandlerOpClause, Item, MatchArm, Pattern,
    Program, ProofStmt, Span, SpecDecl, Stmt, StructDecl, TypeExpr, TypeKind, UnOp, ZoomChainDecl,
    ZoomDecl,
};
use crate::lang::binders;
use crate::lang::debug_zoom::{InferredDebugZoom, infer_debug_zoom};
use crate::lang::parser::parse_program;
use crate::lang::subtype::{self, Decls, Goal, Obligation, Variances, int_range};
use crate::lang::values;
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
use std::borrow::Cow;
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
    /// Keys ([`no_overflow_key`]) of `Exec` integer `+`/`-`/`*` operations whose mathematical
    /// result `qme-smt` kernel-proved to lie in `[-2^62, 2^62]`. Backends may omit the runtime
    /// overflow trap for exactly these operations (ADR-030).
    #[serde(default)]
    pub proven_no_overflow: BTreeSet<String>,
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
            proven_no_overflow: BTreeSet::new(),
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
                if !ef.effects.is_empty() {
                    checker.effectful_fns.insert(ef.name.clone());
                }
                checker.fn_sigs.insert(
                    ef.name.clone(),
                    FnSig {
                        type_params: Vec::new(),
                        param_names: ef.params.iter().map(|p| p.name.clone()).collect(),
                        params: ef.params.iter().map(|p| p.ty.clone()).collect(),
                        ret_ty: ef.ret_ty.clone(),
                        effects: ef.effects.clone(),
                        is_extern: true,
                    },
                );
            }
            Item::Fn(func) => {
                if !func.effects.is_empty() {
                    checker.effectful_fns.insert(func.name.clone());
                }
                checker.fn_sigs.insert(
                    func.name.clone(),
                    FnSig {
                        type_params: func.type_params.clone(),
                        param_names: func.params.iter().map(|p| p.name.clone()).collect(),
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

    // Built-in `IO` effect (LinearOneShot) is available automatically when referenced by `! IO`.
    if !checker.effects.contains_key("IO")
        && checker
            .fn_sigs
            .values()
            .any(|s| s.effects.iter().any(|e| e == "IO"))
    {
        checker.effects.insert(
            "IO".to_string(),
            EffectLabel::new("IO", ControlFlowLinearity::LinearOneShot, true),
        );
    }

    // R5-4: Fixed-point transitive closure of functions that perform I/O or console printing
    // (`read_file`, `write_file`, `print_*`, `! IO`, or calls to any impure I/O wrapper).
    for (fname, sig) in &checker.fn_sigs {
        if sig.effects.iter().any(|e| e == "IO") {
            checker.impure_io_fns.insert(fname.clone());
        }
    }
    let mut impure_changed = true;
    while impure_changed {
        impure_changed = false;
        for item in &program.items {
            if let Item::Fn(func) = item
                && !checker.impure_io_fns.contains(&func.name)
                && block_calls_impure_io(&func.body, &checker.impure_io_fns)
            {
                checker.impure_io_fns.insert(func.name.clone());
                impure_changed = true;
            }
        }
    }
    for fname in &checker.impure_io_fns {
        checker.effectful_fns.insert(fname.clone());
    }

    checker.variances = Variances::new(&checker.structs, &checker.enums);

    // Pass 2: check specs, structs, enums, extern fns, and functions (so zoom has full fn metadata!)
    for item in &program.items {
        match item {
            Item::Effect(eff) => checker.check_effect(eff),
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
        debug_zooms: {
            let mut zooms = checker.debug_zooms;
            crate::lang::debug_zoom::propagate_auto_ti(&mut zooms);
            zooms
        },
        smt_discharged: checker.smt_discharged,
        proven_no_overflow: checker.proven_no_overflow,
    }
}

#[derive(Debug, Clone)]
struct FnSig {
    type_params: Vec<String>,
    param_names: Vec<String>,
    params: Vec<TypeExpr>,
    ret_ty: TypeExpr,
    #[allow(dead_code)]
    effects: Vec<String>,
    #[allow(dead_code)]
    is_extern: bool,
}

impl FnSig {
    /// The type of this function used as a value.
    fn fn_type(&self) -> TypeExpr {
        let (params, ret) = hide_param_names(&self.param_names, &self.params, &self.ret_ty);
        TypeExpr {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Fn {
                closure_mode: Mode::global_shared(),
                params,
                ret: Box::new(ret),
                effects: self.effects.clone(),
            },
        }
    }
}

#[derive(Debug, Clone, Default)]
struct FnZoomMeta {
    bindings: BTreeMap<String, Binding>,
    deferred_bindings: BTreeSet<String>,
    provided_effects: BTreeSet<String>,
    performed_effects: BTreeSet<String>,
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

    /// Starts a new version of `name`. Facts about the value it had now refer to `old`.
    fn assign_var(&mut self, name: &str, old: &str) {
        let rename = |lin: &mut LinearExpr| {
            if let Some(coeff) = lin.coeffs.remove(name) {
                lin.coeffs.insert(old.to_string(), coeff);
            }
        };
        if let Some(init) = self.var_init.remove(name) {
            self.var_init.insert(old.to_string(), init);
        }
        self.var_init.values_mut().for_each(rename);
        for atom in &mut self.atoms {
            rename(&mut atom.lhs);
            rename(&mut atom.rhs);
        }
        for vars in [&mut self.nat_vars, &mut self.float_vars] {
            if vars.contains(name) {
                vars.insert(old.to_string());
            }
        }
    }

    fn invalidate_var(&mut self, name: &str) {
        self.var_init.remove(name);
        self.var_init.retain(|_, expr| !expr.coeffs.contains_key(name));
        self.atoms.retain(|a| {
            !a.lhs.coeffs.contains_key(name) && !a.rhs.coeffs.contains_key(name)
        });
    }
}

/// Flow-sensitive OxCaml uniqueness state for a binding (supports projection-tree field tracking,
/// two-phase initialization aliasing, and OxCaml dual branch join).
#[derive(Debug, Clone, PartialEq, Eq)]
enum UniquenessState {
    /// Exclusive ownership is intact (fresh `unique` value or restored after `local` borrow).
    FreshUnique,
    /// Permanently downgraded to `aliased` (e.g., passed to an `aliased` `global` consumer).
    Aliased(Span),
    /// Uniquely consumed / moved (cannot be used again unless reassigned).
    Consumed(Span),
    /// Disjoint fields have been individually aliased or consumed (OxCaml projection tree).
    PartialFields(BTreeMap<String, UniquenessState>),
}

impl UniquenessState {
    fn initial(mode: Mode) -> Self {
        if mode.uniqueness == Uniqueness::Unique {
            Self::FreshUnique
        } else {
            Self::Aliased(Span::default())
        }
    }

    /// OxCaml dual MAY-consume / MAY-alias join across control-flow branches:
    /// - `Consumed ⊔ _ = Consumed`
    /// - `Aliased ⊔ FreshUnique = Aliased`
    /// - `PartialFields` merges field-by-field (`FreshUnique` for untouched fields)
    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Consumed(s), _) | (_, Self::Consumed(s)) => Self::Consumed(*s),
            (Self::FreshUnique, o) | (o, Self::FreshUnique) => o.clone(),
            (Self::Aliased(s), Self::Aliased(_)) => Self::Aliased(*s),
            (Self::Aliased(s), Self::PartialFields(m))
            | (Self::PartialFields(m), Self::Aliased(s)) => {
                if m.values().any(|v| v.any_consumed().is_some()) {
                    let mut merged = BTreeMap::new();
                    for (k, v) in m {
                        merged.insert(k.clone(), v.join(&Self::Aliased(*s)));
                    }
                    Self::PartialFields(merged)
                } else {
                    Self::Aliased(*s)
                }
            }
            (Self::PartialFields(m1), Self::PartialFields(m2)) => {
                let mut merged = BTreeMap::new();
                for k in m1.keys().chain(m2.keys()) {
                    if merged.contains_key(k) {
                        continue;
                    }
                    let s1 = m1.get(k).unwrap_or(&Self::FreshUnique);
                    let s2 = m2.get(k).unwrap_or(&Self::FreshUnique);
                    merged.insert(k.clone(), s1.join(s2));
                }
                Self::PartialFields(merged)
            }
        }
    }

    /// Resolves the uniqueness state at a field projection `path`.
    fn state_at(&self, path: &[String]) -> UniquenessState {
        let Some((head, tail)) = path.split_first() else {
            return self.clone();
        };
        match self {
            Self::FreshUnique => Self::FreshUnique,
            Self::Aliased(s) => Self::Aliased(*s),
            Self::Consumed(s) => Self::Consumed(*s),
            Self::PartialFields(map) => match map.get(head) {
                Some(child) => child.state_at(tail),
                None => Self::FreshUnique,
            },
        }
    }

    /// Updates the uniqueness state at a field projection `path`.
    fn set_at(&mut self, path: &[String], next: UniquenessState) {
        let Some((head, tail)) = path.split_first() else {
            *self = next;
            return;
        };
        match self {
            Self::FreshUnique => {
                let mut map = BTreeMap::new();
                let mut child = Self::FreshUnique;
                child.set_at(tail, next);
                map.insert(head.clone(), child);
                *self = Self::PartialFields(map);
            }
            Self::PartialFields(map) => {
                let child = map.entry(head.clone()).or_insert(Self::FreshUnique);
                child.set_at(tail, next);
            }
            Self::Aliased(_) | Self::Consumed(_) => {
                // Ancestor already aliased or consumed; preserve stronger restriction.
            }
        }
    }

    /// Returns `Some(span)` if this value or any projected subfield has been uniquely consumed.
    fn any_consumed(&self) -> Option<Span> {
        match self {
            Self::Consumed(s) => Some(*s),
            Self::PartialFields(map) => map.values().find_map(Self::any_consumed),
            Self::FreshUnique | Self::Aliased(_) => None,
        }
    }

    /// Returns `Some((kind, span))` if this value or any projected subfield is not `FreshUnique`.
    fn any_non_fresh(&self) -> Option<(&'static str, Span)> {
        match self {
            Self::FreshUnique => None,
            Self::Aliased(s) => Some(("aliased", *s)),
            Self::Consumed(s) => Some(("consumed", *s)),
            Self::PartialFields(map) => {
                if let Some(s) = self.any_consumed() {
                    return Some(("partially consumed", s));
                }
                map.values().find_map(Self::any_non_fresh)
            }
        }
    }
}

#[derive(Debug, Clone)]
struct Binding {
    id: u64,
    name: String,
    mutable: bool,
    ty: Option<TypeExpr>,
    grade: Grade,
    mode: Mode,
    universe: Universe,
    cap_effect: Option<String>,
    has_lexical_defer: bool,
    frozen_by_region: usize,
    runtime_uses: usize,
    min_runtime_uses: usize,
    is_consumed: bool,
    is_secret: bool,
    declared_secret: bool,
    uniqueness_state: UniquenessState,
    alias_root: Option<(u64, String, Vec<String>)>,
}

#[derive(Debug, Clone)]
struct ResumeContext {
    effect_name: String,
    cfl: ControlFlowLinearity,
    op_ret_ty: TypeExpr,
    provide_ret_ty: Option<TypeExpr>,
    resume_count: usize,
    entry_loop_depth: usize,
}

#[derive(Default)]
struct Checker {
    next_binding_id: u64,
    effects: BTreeMap<String, EffectLabel>,
    effect_decls: BTreeMap<String, EffectDecl>,
    effectful_fns: BTreeSet<String>,
    impure_io_fns: BTreeSet<String>,
    specs: BTreeMap<String, SpecDecl>,
    structs: BTreeMap<String, StructDecl>,
    enums: BTreeMap<String, EnumDecl>,
    /// Type parameters of the function being checked.
    fn_type_params: BTreeSet<String>,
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
    region_name_stack: Vec<String>,
    abort_provide_stack: Vec<(String, BTreeSet<String>)>,
    loop_scope_stack: Vec<BTreeSet<u64>>,
    resume_stack: Vec<ResumeContext>,
    handler_mutated_stack: Vec<BTreeSet<String>>,
    multishot_outer_ids_stack: Vec<BTreeSet<u64>>,
    expected_lazy_linearity: Vec<Linearity>,
    lazy_purity_by_binding: BTreeMap<u64, (BTreeSet<String>, bool)>,
    fn_ret_lazy_purity: BTreeMap<String, (BTreeSet<String>, bool)>,
    smt_discharged: usize,
    proven_no_overflow: BTreeSet<String>,
    variances: Variances,
    /// The type of each element, field or arm of a compound expression. T-Sub and T-Join check
    /// these one by one where the joined type would say too little. The key is the address of the
    /// parts in the AST (`parts_key`), because spans need not be unique: `qme-salsa` strips them.
    part_types: BTreeMap<usize, Vec<Option<TypeExpr>>>,
    /// The branches of an `if` that ends the body of the function being checked, by address. Their
    /// tail expressions are its result.
    result_blocks: BTreeSet<usize>,
    /// Non-zero while checking code whose evaluation is deferred or repeated relative to the facts
    /// in scope (closure / `lazy` / handler-clause / `defer` cleanup bodies, `while` guards).
    /// Range proofs made there could rest on stale facts, so none are recorded.
    no_overflow_proof_blocked: usize,
}

impl Checker {
    fn fresh_id(&mut self) -> u64 {
        self.next_binding_id += 1;
        self.next_binding_id
    }

    fn invalidate_handler_mutated(&self, smt_facts: &mut SmtFactEnv) {
        for set in &self.handler_mutated_stack {
            for v in set {
                smt_facts.invalidate_var(v);
            }
        }
    }

    fn check_multishot_outer_mutation(&mut self, binding_id: u64, name: &str, span: Span) {
        if self
            .multishot_outer_ids_stack
            .iter()
            .any(|outer| outer.contains(&binding_id))
        {
            self.emit(
                "E-CFL-MultishotSideEffect",
                format!(
                    "cannot mutate enclosing variable `{name}` inside a `Multishot` handler body (prefix-replay would duplicate outer side effects)"
                ),
                span,
            );
        }
    }

    fn emit(&mut self, code: &str, message: impl Into<String>, span: Span) {
        self.diagnostics.push(Diagnostic {
            code: code.to_string(),
            message: binders::display(&message.into()),
            span,
        });
    }

    /// OxCaml Mode Crossing on Uniqueness (Peters et al. 2026 / OxCaml Modes Reference):
    /// Unboxed register scalar primitives have no heap identity subject to destructive
    /// overwriting/freeing, so they cross uniqueness freely. Heap/container/struct/enum/
    /// tuple/function/lazy/capability types do NOT cross uniqueness.
    fn type_crosses_uniqueness(ty: Option<&TypeExpr>) -> bool {
        let Some(t) = ty else {
            return false;
        };
        match &unwrap_refined(t).kind {
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Int
            | TypeKind::Nat
            | TypeKind::Float
            | TypeKind::U8
            | TypeKind::U32
            | TypeKind::U64
            | TypeKind::I64
            | TypeKind::Usize => true,
            TypeKind::Named {
                name,
                type_args,
                value_indices,
            } if type_args.is_empty() && value_indices.is_empty() => matches!(
                name.as_str(),
                "U8" | "U16"
                    | "U32"
                    | "U64"
                    | "I8"
                    | "I16"
                    | "I32"
                    | "I64"
                    | "USize"
                    | "ISize"
                    | "F32"
                    | "F64"
                    | "Char"
            ),
            _ => false,
        }
    }

    /// OxCaml Mode Crossing on Uniqueness including immediate C-like unit-variant enums
    /// (e.g., `enum Color { Red, Black }`, which have zero heap payload and are immediate tags).
    fn type_crosses_uniqueness_ty(&self, ty: Option<&TypeExpr>) -> bool {
        if Self::type_crosses_uniqueness(ty) {
            return true;
        }
        if let Some(t) = ty
            && let TypeKind::Named { name, .. } = &unwrap_refined(t).kind
            && let Some(edecl) = self.enums.get(name)
            && !edecl.variants.is_empty()
            && edecl.variants.iter().all(|v| v.fields.is_empty())
        {
            return true;
        }
        false
    }

    /// Second-class capability locality (Effekt / Blaze POPL 2026): `Cap<E>` parameters and
    /// `provide`-scoped capabilities are always `Locality::Local`.
    fn effective_param_locality(ty: &TypeExpr) -> Locality {
        if ty.cap_effect_name().is_some() {
            Locality::Local
        } else {
            ty.mode.locality
        }
    }

    /// True if two field paths overlap (one is a prefix of the other, including identical paths).
    fn paths_overlap(a: &[String], b: &[String]) -> bool {
        let min_len = a.len().min(b.len());
        a[..min_len] == b[..min_len]
    }

    /// Extracts `(root_binding_id, root_var_name, field_path)` from a bare variable or field
    /// projection expression (`x`, `r.a`, `r.a.b`), transparently resolving syntactic aliases.
    fn extract_access_path(
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
    ) -> Option<(u64, String, Vec<String>)> {
        let mut fields_rev = Vec::new();
        let mut cur = expr;
        loop {
            match cur {
                Expr::Var(name, _) => {
                    let b = env.get(name)?;
                    fields_rev.reverse();
                    if let Some((root_id, root_name, mut root_path)) = b.alias_root.clone() {
                        // Verify the root binding is still the same live binding in `env`
                        if env.get(&root_name).is_some_and(|rb| rb.id == root_id) {
                            root_path.extend(fields_rev);
                            return Some((root_id, root_name, root_path));
                        }
                    }
                    return Some((b.id, name.clone(), fields_rev));
                }
                Expr::Field { base, field, .. } => {
                    fields_rev.push(field.clone());
                    cur = base.as_ref();
                }
                _ => return None,
            }
        }
    }

    /// Looks up the current flow-sensitive `UniquenessState` of `(root_id, root_name, path)`.
    fn lookup_path_uniqueness(
        env: &BTreeMap<String, Binding>,
        root_id: u64,
        root_name: &str,
        path: &[String],
    ) -> Option<UniquenessState> {
        let b = env.get(root_name)?;
        if b.id != root_id {
            return None;
        }
        Some(b.uniqueness_state.state_at(path))
    }

    /// Formats a path like `r` or `r.a.b` for diagnostics.
    fn format_access_path(root: &str, path: &[String]) -> String {
        if path.is_empty() {
            root.to_string()
        } else {
            format!("{root}.{}", path.join("."))
        }
    }

    /// Emits `E-Mode-UniqueViolation` if any part of `(root_id, root_name, path)` has already
    /// been uniquely consumed.
    fn check_path_not_consumed(
        &mut self,
        env: &BTreeMap<String, Binding>,
        root_id: u64,
        root_name: &str,
        path: &[String],
        span: Span,
        context: &str,
    ) -> bool {
        if let Some(state) = Self::lookup_path_uniqueness(env, root_id, root_name, path)
            && let Some(cspan) = state.any_consumed()
        {
            let full = Self::format_access_path(root_name, path);
            self.emit(
                "E-Mode-UniqueViolation",
                format!(
                    "cannot use `{full}` in {context}: already consumed uniquely at {cspan}"
                ),
                span,
            );
            return false;
        }
        true
    }

    /// Applies flow-sensitive OxCaml uniqueness transition when `expr` is used in a context
    /// expecting `target_mode` (and optional `target_ty`).
    /// - `target_mode.uniqueness == Unique` -> marks path `Consumed(span)` (unless mode-crossing)
    /// - `target_mode.uniqueness == Aliased && target_mode.locality == Local` -> OxCaml temporary
    ///   borrow: leaves `FreshUnique` intact after the call/use!
    /// - `target_mode.uniqueness == Aliased && target_mode.locality == Global` -> permanently
    ///   downgrades path to `Aliased(span)` (OxCaml two-phase initialization).
    fn apply_path_uniqueness_use(
        &mut self,
        expr: &Expr,
        val_ty: Option<&TypeExpr>,
        target_mode: Mode,
        env: &mut BTreeMap<String, Binding>,
        span: Span,
    ) {
        if self.type_crosses_uniqueness_ty(val_ty) {
            return;
        }
        let Some((root_id, root_name, path)) = Self::extract_access_path(expr, env) else {
            return;
        };
        let Some(root_b) = env.get_mut(&root_name) else {
            return;
        };
        let is_tuple_with_unique = !path.is_empty()
            && root_b.ty.as_ref().is_some_and(|t| {
                matches!(&unwrap_refined(t).kind, TypeKind::Tuple(elems) if elems.iter().any(|e| e.mode.uniqueness == Uniqueness::Unique))
            });
        if root_b.id != root_id
            || root_b.grade.is_erased()
            || root_b.cap_effect.is_some()
            || (root_b.mode.uniqueness != Uniqueness::Unique && !is_tuple_with_unique)
        {
            return;
        }
        if target_mode.uniqueness == Uniqueness::Unique {
            root_b
                .uniqueness_state
                .set_at(&path, UniquenessState::Consumed(span));
        } else if target_mode.locality == Locality::Global {
            // Permanent aliasing (two-phase init): only downgrade if not already consumed.
            let cur = root_b.uniqueness_state.state_at(&path);
            if cur.any_consumed().is_none() {
                root_b
                    .uniqueness_state
                    .set_at(&path, UniquenessState::Aliased(span));
            }
        }
        // If `target_mode` is `(Aliased, _, Local)`, this is an OxCaml temporary borrow:
        // the caller retains `FreshUnique` once the borrowed use finishes!
    }

    /// Enforces all 3 OxCaml mode axes (`T-SubMode`: `unique <= aliased`, `many <= once`,
    /// `global <= local`) plus Effekt/Blaze `Cap<E>` capability secrecy (`E-Cap-Escape`).
    fn check_submode(
        &mut self,
        label: &str,
        val_info: &ExprInfo,
        target_mode: Mode,
        target_ty: Option<&TypeExpr>,
        context: &str,
        span: Span,
    ) {
        let eff_target_locality = target_ty
            .map(Self::effective_param_locality)
            .unwrap_or(target_mode.locality);

        // 1. Locality + Effekt/Blaze Capability Secrecy (`Cap<E>` cannot escape into `Global`)
        let eff_ty = target_ty.or(val_info.ty.as_ref());
        let crosses_immediate = self.type_crosses_uniqueness_ty(eff_ty);
        let cap_opt = val_info.cap_effect.as_deref().or(val_info.contains_cap.as_deref());
        if let Some(eff_name) = cap_opt
            && eff_target_locality == Locality::Global
            && !target_ty.is_some_and(|t| t.cap_effect_name().is_some())
        {
            self.emit(
                "E-Cap-Escape",
                format!(
                    "lexical capability `{label}` (Cap<{eff_name}>) is strictly local to its `provide` scope and cannot escape into `global` {context}"
                ),
                span,
            );
        } else if !crosses_immediate
            && let Err(err) = check_region_escape(label, val_info.mode, eff_target_locality, context)
        {
            self.emit("E-Local-Escape", err.to_string(), span);
        }

        // 2. Uniqueness (`unique <= aliased`, modulo OxCaml scalar/unit-enum mode crossing)
        if target_mode.uniqueness == Uniqueness::Unique
            && val_info.mode.uniqueness == Uniqueness::Aliased
            && !crosses_immediate
        {
            self.emit(
                "E-Mode-UniqueViolation",
                format!(
                    "mode mismatch in {context}: `{label}` is `aliased` (or already aliased/partially used), expected `unique`"
                ),
                span,
            );
        }

        // 3. Linearity (`many <= once`)
        if target_mode.linearity == Linearity::Many && val_info.mode.linearity == Linearity::Once {
            self.emit(
                "E-Mode-Linearity",
                format!(
                    "mode mismatch in {context}: `{label}` has future linearity `once` and cannot be weakened to `many`"
                ),
                span,
            );
        }
    }

    /// Computes whether a newly constructed aggregate (`StructLit`, `Tuple`, `ArrayLit`, `Enum`)
    /// is `Unique` (all non-mode-crossing fields/elements are `Unique`) or `Aliased`.
    fn aggregate_uniqueness(&self, elems: &[(&ExprInfo, Option<&TypeExpr>)]) -> Uniqueness {
        for &(info, ty_opt) in elems {
            if info.mode.uniqueness == Uniqueness::Aliased
                && !self.type_crosses_uniqueness_ty(ty_opt.or(info.ty.as_ref()))
            {
                return Uniqueness::Aliased;
            }
        }
        Uniqueness::Unique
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
        let mut closed = decl.clone();
        for field in &mut closed.fields {
            field.ty = close_type(&field.ty);
        }
        if self.structs.insert(decl.name.clone(), closed).is_some() {
            self.emit(
                "E-Struct-Duplicate",
                format!("duplicate struct declaration `{}`", decl.name),
                decl.span,
            );
        }
    }

    fn register_enum(&mut self, decl: &EnumDecl) {
        let mut closed = decl.clone();
        for ty in closed.variants.iter_mut().flat_map(|v| &mut v.fields) {
            *ty = close_type(ty);
        }
        if self.enums.insert(decl.name.clone(), closed).is_some() {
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
            let param_secret = p.is_secret || subtype::hides(&p.ty);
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
            let p_mode = Mode::new(
                p.mode.uniqueness,
                p.mode.linearity,
                Self::effective_param_locality(&p.ty),
            );
            env.insert(
                p.name.clone(),
                Binding {
                    id: self.fresh_id(),
                    name: p.name.clone(),
                    mutable: false,
                    ty: Some(p.ty.clone()),
                    grade: p.grade,
                    mode: p_mode,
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
                    min_runtime_uses: 0,
                    is_consumed: false,
                    is_secret: param_secret,
                    declared_secret: param_secret,
                    uniqueness_state: UniquenessState::initial(p_mode),
                    alias_root: None,
                },
            );
        }
        self.check_type_expr(&decl.ret_ty, &env, decl.span);
    }

    fn check_effect(&mut self, decl: &EffectDecl) {
        for op in &decl.ops {
            let mut env = BTreeMap::new();
            for p in &op.params {
                self.check_type_expr(&p.ty, &env, p.span);
                let binding = Binding {
                    id: self.fresh_id(),
                    name: p.name.clone(),
                    mutable: false,
                    ty: Some(p.ty.clone()),
                    grade: p.grade,
                    mode: p.mode,
                    universe: Universe::Exec,
                    cap_effect: None,
                    has_lexical_defer: false,
                    frozen_by_region: 0,
                    runtime_uses: 0,
                    min_runtime_uses: 0,
                    is_consumed: false,
                    is_secret: p.is_secret || subtype::hides(&p.ty),
                    declared_secret: p.is_secret || subtype::hides(&p.ty),
                    uniqueness_state: UniquenessState::initial(p.mode),
                    alias_root: None,
                };
                env.insert(p.name.clone(), binding);
            }
            self.check_type_expr(&op.ret_ty, &env, op.span);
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
                        id: self.fresh_id(),
                        name: p.name.clone(),
                        mutable: false,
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
                        min_runtime_uses: 0,
                        is_consumed: false,
                        is_secret: p.is_secret || subtype::hides(&p.ty),
                        declared_secret: p.is_secret || subtype::hides(&p.ty),
                        uniqueness_state: UniquenessState::initial(p.mode),
                        alias_root: None,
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
                        id: self.fresh_id(),
                        name: p.name.clone(),
                        mutable: false,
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
                        min_runtime_uses: 0,
                        is_consumed: false,
                        is_secret: p.is_secret || subtype::hides(&p.ty),
                        declared_secret: p.is_secret || subtype::hides(&p.ty),
                        uniqueness_state: UniquenessState::initial(p.mode),
                        alias_root: None,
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
        let source = func;
        let func = &binders::elaborate(source, |name| self.fn_sigs.contains_key(name));
        self.part_types.clear();
        self.fn_type_params = func.type_params.iter().cloned().collect();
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
            let param_secret = p.is_secret || subtype::hides(&p.ty);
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
            let p_mode = Mode::new(
                p.mode.uniqueness,
                p.mode.linearity,
                Self::effective_param_locality(&p.ty),
            );
            let binding = Binding {
                id: self.fresh_id(),
                name: p.name.clone(),
                mutable: false,
                ty: Some(p.ty.clone()),
                grade: p.grade,
                mode: p_mode,
                universe,
                cap_effect: p.ty.cap_effect_name().map(str::to_string),
                has_lexical_defer: false,
                frozen_by_region: 0,
                runtime_uses: 0,
                min_runtime_uses: 0,
                is_consumed: false,
                is_secret: param_secret,
                declared_secret: param_secret,
                uniqueness_state: UniquenessState::initial(p_mode),
                alias_root: None,
            };
            fn_meta.bindings.insert(p.name.clone(), binding.clone());
            env.insert(p.name.clone(), binding);
            checked_params.push((p.name.clone(), p.grade, p_mode));
            all_bindings.push((p.name.clone(), p.grade, p_mode));
        }

        self.check_type_expr(&func.ret_ty, &env, func.span);

        let ret_universe = if func.ret_ty.is_view() {
            Universe::Obs0
        } else {
            Universe::Exec
        };

        self.result_blocks.clear();
        collect_result_branches(&func.body, &mut self.result_blocks);
        self.expected_lazy_linearity
            .push(func.ret_ty.mode.linearity);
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
        self.expected_lazy_linearity.pop();

        if matches!(unwrap_refined(&func.ret_ty).kind, TypeKind::Lazy(_)) {
            let (leffs, lio) = self.block_lazy_purity(&func.body, &env);
            if lio || !leffs.is_empty() {
                self.fn_ret_lazy_purity
                    .insert(func.name.clone(), (leffs, lio));
            }
        }

        // Enforce tail-expression return type compatibility when the function body yields a tail expression
        if let Some(ref tail) = func.body.tail_expr
            && let Some(actual_ty) = &block_res.ty
        {
            self.check_expr_satisfies_type(
                &func.ret_ty,
                tail,
                actual_ty,
                &env,
                &smt_facts,
                tail.span(),
                &format!("return value of function `{}`", func.name),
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

        // Enforce 3-axis OxCaml return submoding + Cap<E> secrecy on tail/implicit returns
        // (explicit `Stmt::Return` already enforced `check_submode` at the return site).
        let ended_with_return =
            func.body.tail_expr.is_none() && matches!(func.body.stmts.last(), Some(Stmt::Return { .. }));
        if ret_universe == Universe::Exec && !ended_with_return {
            self.check_submode(
                &func.name,
                &block_res,
                func.ret_ty.mode,
                Some(&func.ret_ty),
                &format!("return from `{}`", func.name),
                func.body
                    .tail_expr
                    .as_ref()
                    .map_or(func.span, |e| e.span()),
            );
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
        self.debug_zooms.push(infer_debug_zoom(source));
    }

    fn check_binding_exit(&mut self, b: &Binding, span: Span) {
        if b.grade.is_erased() || b.cap_effect.is_some() {
            return;
        }
        let requires_use = matches!(b.grade, Grade::One | Grade::Rel)
            || (b.mode.linearity == Linearity::Once && b.grade != Grade::Aff);
        if requires_use && b.min_runtime_uses == 0 {
            let is_lazy = b
                .ty
                .as_ref()
                .is_some_and(|t| matches!(unwrap_refined(t).kind, TypeKind::Lazy(_)));
            if is_lazy {
                self.emit(
                    "E-QTT-LinearDrop",
                    format!(
                        "unused linear/once lazy thunk `{}` (grade {}, mode {}) was dropped without calling `force({})`",
                        b.name, b.grade, b.mode, b.name
                    ),
                    span,
                );
            } else {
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
                    let target_lazy_lin = if mode.linearity == Linearity::Once
                        || ty
                            .as_ref()
                            .is_some_and(|t| t.mode.linearity == Linearity::Once)
                    {
                        Linearity::Once
                    } else {
                        Linearity::Many
                    };
                    self.expected_lazy_linearity.push(target_lazy_lin);
                    let val_info = self.check_expr(
                        value,
                        env,
                        allowed_effects,
                        binding_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    self.expected_lazy_linearity.pop();
                    let val_lazy_purity = self.expr_lazy_purity(value, env);
                    if let Err(err) = check_universe_flow(
                        val_info.universe,
                        binding_universe,
                        &format!("let binding `{name}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    let type_ok =
                        if let (Some(ann), Some(actual)) = (ty.as_ref(), val_info.ty.as_ref()) {
                            self.check_expr_satisfies_type(
                                &subtype::with_secrecy(ann, val_info.is_secret),
                                value,
                                actual,
                                env,
                                smt_facts,
                                *span,
                                &format!("let binding `{name}`"),
                            )
                        } else {
                            true
                        };
                    // If no explicit type annotation was given, inherit mode/locality from value;
                    // otherwise enforce 3-axis OxCaml submoding + Effekt/Blaze capability secrecy.
                    let mut eff_mode = if ty.is_none() && *mode == Mode::global_shared() {
                        val_info.mode
                    } else {
                        let mut m = *mode;
                        if let Some(ann) = ty
                            && ann.cap_effect_name().is_some()
                        {
                            m.locality = Locality::Local;
                        }
                        m
                    };
                    let cap_effect = ty
                        .as_ref()
                        .and_then(|t| t.cap_effect_name().map(str::to_string))
                        .or(val_info.cap_effect.clone());
                    // The binding records the secrecy, which an assignment can change.
                    let inferred = val_info.ty.clone().map(|t| TypeExpr { is_secret: false, ..t });
                    let resolved_ty = ty.clone().or(inferred);
                    if binding_universe == Universe::Exec {
                        self.check_submode(
                            name,
                            &val_info,
                            eff_mode,
                            resolved_ty.as_ref(),
                            &format!("let binding `{name}`"),
                            *span,
                        );
                        if val_info.mode.locality == Locality::Local
                            && eff_mode.locality == Locality::Global
                        {
                            eff_mode.locality = Locality::Local;
                        }
                    }

                    // OxCaml syntactic aliasing (`let x = r` or `let x = r.f` for non-mut `omega`/`many` `unique`):
                    // shares `r`'s projection tree so `free(x.a); free(r.b)` succeeds while `free(x.a); free(r)` fails.
                    // Otherwise (e.g. `let mut dst = out`, `let y: T = r`), consume or alias the RHS path immediately.
                    let let_alias_root = if binding_universe == Universe::Exec
                        && !*mutable
                        && eff_mode.uniqueness == Uniqueness::Unique
                        && eff_mode.linearity == Linearity::Many
                        && !matches!(*grade, Grade::One | Grade::Aff)
                        && !self.type_crosses_uniqueness_ty(resolved_ty.as_ref())
                        && let Some((rid, rname, rpath)) = Self::extract_access_path(value, env)
                        && env.get(&rname).is_some_and(|rb| {
                            rb.id == rid
                                && !rb.mutable
                                && rb.mode.uniqueness == Uniqueness::Unique
                                && rb.mode.linearity == Linearity::Many
                                && rb.mode.locality == eff_mode.locality
                                && !matches!(rb.grade, Grade::One | Grade::Aff)
                                && rb.cap_effect.is_none()
                        }) {
                        Some((rid, rname, rpath))
                    } else {
                        if binding_universe == Universe::Exec {
                            self.apply_path_uniqueness_use(
                                value,
                                resolved_ty.as_ref(),
                                eff_mode,
                                env,
                                *span,
                            );
                        }
                        None
                    };

                    let declared_secret = *is_secret || ty.as_ref().is_some_and(subtype::hides);
                    let eff_secret = declared_secret || val_info.is_secret;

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
                        if type_ok {
                            if let Some(ref rt) = resolved_ty {
                                record_type_smt_facts(name, rt, smt_facts);
                            }
                            if name != "_"
                                && let Some(lin) = lower_linear_expr(&self.resolve_lengths(value, env))
                                && !smt_facts.mentions_float(&lin)
                            {
                                // Even for `let mut`, record initial value until mutated or loop-widened.
                                let _ = mutable;
                                smt_facts.var_init.insert(name.clone(), lin);
                            }
                        }
                    }

                    let binding_id = self.fresh_id();
                    if val_lazy_purity.1 || !val_lazy_purity.0.is_empty() {
                        self.lazy_purity_by_binding
                            .insert(binding_id, val_lazy_purity);
                    }
                    let has_unique_tuple_elem = resolved_ty.as_ref().is_some_and(|t| {
                        matches!(&unwrap_refined(t).kind, TypeKind::Tuple(elems) if elems.iter().any(|e| e.mode.uniqueness == Uniqueness::Unique))
                    });
                    let init_uniq_state = if eff_mode.uniqueness == Uniqueness::Unique || has_unique_tuple_elem {
                        UniquenessState::FreshUnique
                    } else {
                        UniquenessState::Aliased(Span::default())
                    };
                    let binding = Binding {
                        id: binding_id,
                        name: name.clone(),
                        mutable: *mutable,
                        ty: resolved_ty,
                        grade: *grade,
                        mode: eff_mode,
                        universe: binding_universe,
                        cap_effect,
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        min_runtime_uses: 0,
                        is_consumed: false,
                        is_secret: eff_secret,
                        declared_secret,
                        uniqueness_state: init_uniq_state,
                        alias_root: let_alias_root,
                    };
                    let reported = !binders::is_snapshot(name);
                    if name != "_" && reported {
                        fn_meta.bindings.insert(binders::display(name), binding.clone());
                    }
                    env.insert(name.clone(), binding);
                    local_names.push((name.clone(), *span));
                    if reported {
                        recorded_bindings.push((binders::display(name), *grade, eff_mode));
                    }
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
                    if let (Some(ann), Some(actual)) = (ty.as_ref(), val_info.ty.as_ref()) {
                        self.check_expr_satisfies_type(
                            &subtype::with_secrecy(ann, val_info.is_secret),
                            value,
                            actual,
                            env,
                            smt_facts,
                            *span,
                            "tuple destructuring binding",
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
                    if binding_universe == Universe::Exec {
                        self.apply_path_uniqueness_use(
                            value,
                            ty.as_ref().or(val_info.ty.as_ref()),
                            eff_mode,
                            env,
                            *span,
                        );
                    }
                    let declared_secret = *is_secret || ty.as_ref().is_some_and(subtype::hides);
                    let eff_secret = declared_secret || val_info.is_secret;
                    for (idx, tb) in bindings.iter().enumerate() {
                        if tb.name == "_" {
                            continue;
                        }
                        let elem_ty = tuple_elem_tys.get(idx).cloned().flatten();
                        let eff_secret = eff_secret || elem_ty.as_ref().is_some_and(subtype::hides);
                        // OxCaml per-element tuple modes: `(unique ChannelL0, SendResult)` gives
                        // each destructured binding its own independent mode instead of collapsing!
                        let src_elem_mode = val_info
                            .tuple_elem_modes
                            .as_ref()
                            .and_then(|ms| ms.get(idx).copied())
                            .unwrap_or(val_info.mode);
                        let mut elem_mode = if let Some(ref et) = elem_ty {
                            if ty.is_some() {
                                Mode::new(
                                    et.mode.uniqueness,
                                    et.mode.linearity,
                                    Self::effective_param_locality(et).max(eff_mode.locality),
                                )
                            } else {
                                src_elem_mode
                            }
                        } else {
                            src_elem_mode
                        };
                        if binding_universe == Universe::Exec && ty.is_some() {
                            let elem_info = ExprInfo {
                                ty: elem_ty.clone(),
                                universe: val_info.universe,
                                mode: src_elem_mode,
                                cap_effect: elem_ty
                                    .as_ref()
                                    .and_then(|t| t.cap_effect_name().map(str::to_string)),
                                contains_cap: val_info.contains_cap.clone(),
                                tuple_elem_modes: None,
                                is_secret: eff_secret,
                            };
                            self.check_submode(
                                &tb.name,
                                &elem_info,
                                elem_mode,
                                elem_ty.as_ref(),
                                &format!("tuple destructuring `{}`", tb.name),
                                tb.span,
                            );
                            if src_elem_mode.locality == Locality::Local
                                && elem_mode.locality == Locality::Global
                            {
                                elem_mode.locality = Locality::Local;
                            }
                        }
                        if let Err(err) = check_grade_mode_coupling(&tb.name, *grade, elem_mode) {
                            self.emit("E-QTT-ModeCoupling", err.to_string(), tb.span);
                        }
                        smt_facts.invalidate_var(&tb.name);
                        if let Some(ref et) = elem_ty {
                            record_type_smt_facts(&tb.name, et, smt_facts);
                        }
                        let binding = Binding {
                            id: self.fresh_id(),
                            name: tb.name.clone(),
                            mutable: tb.mutable,
                            ty: elem_ty.clone(),
                            grade: *grade,
                            mode: elem_mode,
                            universe: binding_universe,
                            cap_effect: elem_ty
                                .as_ref()
                                .and_then(|t| t.cap_effect_name().map(str::to_string)),
                            has_lexical_defer: false,
                            frozen_by_region: 0,
                            runtime_uses: 0,
                            min_runtime_uses: 0,
                            is_consumed: false,
                            is_secret: eff_secret,
                            declared_secret,
                            uniqueness_state: UniquenessState::initial(elem_mode),
                            alias_root: None,
                        };
                        fn_meta.bindings.insert(binders::display(&tb.name), binding.clone());
                        env.insert(tb.name.clone(), binding);
                        local_names.push((tb.name.clone(), tb.span));
                        recorded_bindings.push((binders::display(&tb.name), *grade, elem_mode));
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
                    let target_snap = env.get(name).cloned();
                    let type_ok = if let Some(ref tb) = target_snap
                        && let Some(ref expected_ty) = tb.ty
                        && let Some(actual_ty) = &val_info.ty
                    {
                        self.check_expr_satisfies_type(
                            &subtype::with_secrecy(expected_ty, val_info.is_secret),
                            value,
                            actual_ty,
                            env,
                            smt_facts,
                            *span,
                            &format!("assignment to `{name}`"),
                        )
                    } else {
                        true
                    };
                    if let Some(ref tb) = target_snap {
                        // Enforce 3-axis OxCaml submoding + Cap<E> secrecy on assignment
                        // (prevents smuggling `local` or `Cap<E>` into outer `global` variable,
                        // or overwriting a `unique` variable with an `aliased` value!).
                        self.check_submode(
                            &value.to_string(),
                            &val_info,
                            tb.mode,
                            tb.ty.as_ref(),
                            &format!("assignment to `{name}`"),
                            *span,
                        );
                        let is_self_var = matches!(value, Expr::Var(v, _) if v == name);
                        if !is_self_var {
                            self.apply_path_uniqueness_use(
                                value,
                                tb.ty.as_ref().or(val_info.ty.as_ref()),
                                tb.mode,
                                env,
                                *span,
                            );
                        }
                    }
                    let old = binders::old_version(name, self.fresh_id());
                    smt_facts.assign_var(name, &old);
                    if type_ok
                        && !smt_facts.float_vars.contains(name)
                        && let Some(lin) = lower_linear_expr(value)
                        && !lin.coeffs.contains_key(name)
                        && !smt_facts.mentions_float(&lin)
                    {
                        smt_facts.var_init.insert(name.clone(), lin);
                    }
                    if let Some(bid) = target_snap.as_ref().map(|b| b.id) {
                        self.check_multishot_outer_mutation(bid, name, *span);
                    }
                    if let Some(b) = env.get_mut(name) {
                        b.is_consumed = false;
                        b.uniqueness_state = UniquenessState::initial(b.mode);
                        b.alias_root = None;
                        b.is_secret = b.declared_secret || val_info.is_secret;
                    }
                }
                Stmt::IndexAssign {
                    target,
                    index,
                    value,
                    span,
                } => {
                    let target_snap = env.get(target).cloned();
                    let target_ty = target_snap.as_ref().and_then(|b| b.ty.clone());
                    let target_elem_ty = target_ty.as_ref().and_then(array_elem_type);
                    if let Some(ref b) = target_snap {
                        self.check_multishot_outer_mutation(b.id, target, *span);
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
                        } else if let Some(cspan) = b.uniqueness_state.any_consumed() {
                            self.emit(
                                "E-Mode-UniqueViolation",
                                format!(
                                    "cannot index-assign `{target}[...]`: `{target}` was already consumed uniquely at {cspan}"
                                ),
                                *span,
                            );
                        } else {
                            let live_u = if b.mode.uniqueness == Uniqueness::Unique
                                && b.uniqueness_state.any_non_fresh().is_none()
                            {
                                Uniqueness::Unique
                            } else {
                                Uniqueness::Aliased
                            };
                            let live_mode = Mode::new(live_u, b.mode.linearity, b.mode.locality);
                            if let Err(err) = check_in_place_mutation(target, live_mode) {
                                self.emit("E-Mode-AliasedMutation", err.to_string(), *span);
                            }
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
                    } else {
                        self.check_array_bounds(target_ty.as_ref(), index, env, smt_facts, *span);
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
                    {
                        self.check_expr_satisfies_type(
                            &subtype::with_secrecy(elem_ty, val_info.is_secret),
                            value,
                            val_ty,
                            env,
                            smt_facts,
                            *span,
                            &format!("index assignment into `{target}[...]`"),
                        );
                    }
                    if let Some(ref tb) = target_snap {
                        let store_mode = Mode::new(
                            Uniqueness::Aliased,
                            Linearity::Once,
                            tb.mode.locality,
                        );
                        self.check_submode(
                            &value.to_string(),
                            &val_info,
                            store_mode,
                            target_elem_ty.as_ref(),
                            &format!("index assignment into `{target}[...]`"),
                            *span,
                        );
                        let move_mode = if val_info.mode.uniqueness == Uniqueness::Unique {
                            Mode::new(Uniqueness::Unique, val_info.mode.linearity, tb.mode.locality)
                        } else {
                            Mode::new(Uniqueness::Aliased, val_info.mode.linearity, Locality::Global)
                        };
                        self.apply_path_uniqueness_use(
                            value,
                            target_elem_ty.as_ref().or(val_info.ty.as_ref()),
                            move_mode,
                            env,
                            *span,
                        );
                    }
                    if let Some(b) = env.get_mut(target) {
                        let single_use = b.mode.linearity == Linearity::Once
                            || matches!(b.grade, Grade::One | Grade::Aff);
                        if single_use && b.is_consumed {
                            self.emit(
                                "E-QTT-Linearity",
                                format!(
                                    "cannot index-assign `{target}[...]`: linear/once binding `{target}` was already consumed"
                                ),
                                *span,
                            );
                        } else if !single_use {
                            b.runtime_uses += 1;
                            b.min_runtime_uses += 1;
                            b.is_consumed = false;
                        }
                        if val_info.is_secret {
                            b.is_secret = true;
                        }
                    }
                }
                Stmt::FieldAssign {
                    target,
                    field,
                    value,
                    span,
                } => {
                    let target_binding = env.get(target).cloned();
                    let expected_field_ty = if let Some(ref b) = target_binding {
                        self.check_multishot_outer_mutation(b.id, target, *span);
                        if b.frozen_by_region > 0 {
                            self.emit(
                                "E-Mode-BorrowFrozen",
                                format!(
                                    "cannot mutate `{target}.{field}` while `{target}` is borrowed inside an active `region`"
                                ),
                                *span,
                            );
                        }
                        if b.universe == Universe::Obs0 {
                            if let Err(err) = check_universe_flow(
                                b.universe,
                                Universe::Exec,
                                &format!("field assignment on `{target}.{field}`"),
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
                        } else if let Some(cspan) = b.uniqueness_state.any_consumed() {
                            self.emit(
                                "E-Mode-UniqueViolation",
                                format!(
                                    "cannot mutate struct field `{target}.{field}`: `{target}` was already consumed uniquely at {cspan}"
                                ),
                                *span,
                            );
                        } else if !b.mutable
                            || b.mode.uniqueness != Uniqueness::Unique
                            || b.uniqueness_state.any_non_fresh().is_some()
                        {
                            self.emit(
                                "E-Mode-AliasedMutation",
                                format!(
                                    "cannot mutate struct field `{target}.{field}`: binding `{target}` must be both `mut` and currently `unique` (mode `{}`)",
                                    b.mode
                                ),
                                *span,
                            );
                        }
                        match b.ty.as_ref().and_then(|t| self.lookup_field_type(t, field)) {
                            Some(fty) => Some(fty),
                            None => {
                                if let Some(ref ty) = b.ty {
                                    self.emit(
                                        "E-Field-Unknown",
                                        format!(
                                            "unknown field `.{field}` on `{target}` of type `{}`",
                                            format_type_expr(ty)
                                        ),
                                        *span,
                                    );
                                }
                                None
                            }
                        }
                    } else {
                        self.emit(
                            "E-Scope-Unknown",
                            format!("field assignment references unknown variable `{target}`"),
                            *span,
                        );
                        None
                    };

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
                        &format!("field assignment value into `{target}.{field}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    if let (Some(exp_ty), Some(act_ty)) =
                        (expected_field_ty.as_ref(), val_info.ty.as_ref())
                    {
                        self.check_expr_satisfies_type(
                            &subtype::with_secrecy(exp_ty, val_info.is_secret),
                            value,
                            act_ty,
                            env,
                            smt_facts,
                            *span,
                            &format!("field assignment to `{target}.{field}`"),
                        );
                    }
                    if let Some(ref tb) = target_binding {
                        // OxCaml mutable-write rule: cannot store a `local` value or `Cap<E>` into a `global` struct!
                        let store_mode = Mode::new(
                            Uniqueness::Aliased,
                            Linearity::Once,
                            tb.mode.locality,
                        );
                        self.check_submode(
                            &value.to_string(),
                            &val_info,
                            store_mode,
                            expected_field_ty.as_ref(),
                            &format!("field assignment to `{target}.{field}`"),
                            *span,
                        );
                        let move_mode = if val_info.mode.uniqueness == Uniqueness::Unique {
                            Mode::new(Uniqueness::Unique, val_info.mode.linearity, tb.mode.locality)
                        } else {
                            Mode::new(Uniqueness::Aliased, val_info.mode.linearity, Locality::Global)
                        };
                        self.apply_path_uniqueness_use(
                            value,
                            expected_field_ty.as_ref().or(val_info.ty.as_ref()),
                            move_mode,
                            env,
                            *span,
                        );
                    }
                    smt_facts.invalidate_var(target);
                    smt_facts.invalidate_var(&format!("{target}.{field}"));
                    if let Some(b) = env.get_mut(target) {
                        let single_use = b.mode.linearity == Linearity::Once
                            || matches!(b.grade, Grade::One | Grade::Aff);
                        if single_use && b.is_consumed {
                            self.emit(
                                "E-QTT-Linearity",
                                format!(
                                    "cannot field-assign `{target}.{field}`: linear/once binding `{target}` was already consumed"
                                ),
                                *span,
                            );
                        } else if !single_use {
                            b.runtime_uses += 1;
                            b.min_runtime_uses += 1;
                            b.is_consumed = false;
                        }
                        if val_info.is_secret && !expected_field_ty.as_ref().is_some_and(subtype::hides) {
                            b.is_secret = true;
                        }
                    }
                }
                Stmt::Break { span } | Stmt::Continue { span } => {
                    let kw = if matches!(stmt, Stmt::Break { .. }) {
                        "break"
                    } else {
                        "continue"
                    };
                    if let Some(outer_ids) = self.loop_scope_stack.last().cloned() {
                        // Any linear/once binding introduced INSIDE the loop body (keyed by unique
                        // binding `id` so shadowing an outer name cannot bypass!) would be dropped
                        // when exiting/restarting the iteration via `break`/`continue`.
                        for b in env.values() {
                            if outer_ids.contains(&b.id)
                                || b.grade.is_erased()
                                || b.cap_effect.is_some()
                            {
                                continue;
                            }
                            let requires_use = matches!(b.grade, Grade::One | Grade::Rel)
                                || (b.mode.linearity == Linearity::Once && b.grade != Grade::Aff);
                            if requires_use && b.min_runtime_uses == 0 {
                                self.emit(
                                    "E-QTT-LinearDrop",
                                    format!(
                                        "`{kw}` drops unconsumed linear/once binding `{}` (grade {}, mode {}) declared inside loop body",
                                        b.name, b.grade, b.mode
                                    ),
                                    *span,
                                );
                            }
                        }
                    } else {
                        self.emit(
                            "E-Control-OutsideLoop",
                            format!("`{kw}` is only allowed inside a `for`, `while`, or `loop`"),
                            *span,
                        );
                    }
                }
                Stmt::Return { value, span } => {
                    self.expected_lazy_linearity
                        .push(expected_ret_ty.map_or(Linearity::Many, |t| t.mode.linearity));
                    let info = self.check_expr(
                        value,
                        env,
                        allowed_effects,
                        target_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    self.expected_lazy_linearity.pop();
                    if let Err(err) = check_universe_flow(
                        info.universe,
                        target_universe,
                        &format!("return inside `{context_name}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    let ret_target_mode = if let Some(exp_ty) = expected_ret_ty {
                        Mode::new(
                            exp_ty.mode.uniqueness,
                            exp_ty.mode.linearity,
                            target_locality.min(exp_ty.mode.locality),
                        )
                    } else {
                        Mode::new(Uniqueness::Aliased, Linearity::Once, target_locality)
                    };
                    if target_universe == Universe::Exec {
                        self.check_submode(
                            &value.to_string(),
                            &info,
                            ret_target_mode,
                            expected_ret_ty,
                            &format!("return inside `{context_name}`"),
                            *span,
                        );
                        self.apply_path_uniqueness_use(
                            value,
                            expected_ret_ty.or(info.ty.as_ref()),
                            ret_target_mode,
                            env,
                            *span,
                        );
                    }
                    if let (Some(exp_ty), Some(act_ty)) = (expected_ret_ty, info.ty.as_ref()) {
                        self.check_expr_satisfies_type(
                            exp_ty,
                            value,
                            act_ty,
                            env,
                            smt_facts,
                            *span,
                            &format!("return inside `{context_name}`"),
                        );
                    }
                    // Normal `return` skips abort-only `defer` cleanups (ADR-019): every live
                    // `1`/`once`/`Rel` binding MUST already be consumed before returning!
                    for b in env.values() {
                        if b.grade.is_erased() || b.cap_effect.is_some() {
                            continue;
                        }
                        let requires_use = matches!(b.grade, Grade::One | Grade::Rel)
                            || (b.mode.linearity == Linearity::Once && b.grade != Grade::Aff);
                        if requires_use && b.min_runtime_uses == 0 {
                            let defer_note = if b.has_lexical_defer {
                                " (abort-only `defer` does not run on normal `return`)"
                            } else {
                                ""
                            };
                            self.emit(
                                "E-QTT-LinearDrop",
                                format!(
                                    "early/normal `return` drops unconsumed linear/once binding `{}` (grade {}, mode {}){defer_note}",
                                    b.name, b.grade, b.mode
                                ),
                                *span,
                            );
                        }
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
                    self.no_overflow_proof_blocked += 1;
                    let _ = self.check_expr(
                        cleanup,
                        &mut cleanup_env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                        fn_meta,
                        &mut cleanup_smt,
                    );
                    self.no_overflow_proof_blocked -= 1;

                    // Record verified lexical defer for non-honor-system `zoom` verification
                    if has_binding && cleanup_cfl_ok {
                        fn_meta.deferred_bindings.insert(binders::display(binding));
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
                        id: self.fresh_id(),
                        name: var.clone(),
                        mutable: false,
                        ty: Some(TypeExpr::int()),
                        grade: Grade::Omega,
                        mode: Mode::global_shared(),
                        universe: Universe::Exec,
                        cap_effect: None,
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                        min_runtime_uses: 0,
                        is_consumed: false,
                        is_secret: false,
                        declared_secret: false,
                        uniqueness_state: UniquenessState::Aliased(Span::default()),
                        alias_root: None,
                    };
                    fn_meta.bindings.insert(binders::display(var), loop_binding.clone());
                    let prev = env.insert(var.clone(), loop_binding);
                    recorded_bindings.push((binders::display(var), Grade::Omega, Mode::global_shared()));

                    let assigned_in_loop = collect_assigned_vars_block(body);
                    let (mut loop_smt, inductive_bounds) =
                        widen_smt_for_loop(smt_facts, None, body, &assigned_in_loop);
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

                    let outer_ids: BTreeSet<u64> = env.values().map(|b| b.id).collect();
                    let outer_linear_before: Vec<(String, u64, usize, usize)> = env
                        .values()
                        .filter(|b| {
                            !b.grade.is_erased()
                                && b.cap_effect.is_none()
                                && (b.mode.linearity == Linearity::Once
                                    || matches!(b.grade, Grade::One | Grade::Aff | Grade::Rel))
                        })
                        .map(|b| (b.name.clone(), b.id, b.runtime_uses, b.min_runtime_uses))
                        .collect();
                    let outer_unique_before: Vec<(String, u64)> = env
                        .values()
                        .filter(|b| {
                            !b.grade.is_erased()
                                && b.cap_effect.is_none()
                                && b.mode.uniqueness == Uniqueness::Unique
                                && b.uniqueness_state.any_consumed().is_none()
                                && !Self::type_crosses_uniqueness(b.ty.as_ref())
                        })
                        .map(|b| (b.name.clone(), b.id))
                        .collect();
                    self.loop_scope_stack.push(outer_ids);
                    let public_before = public_bindings(env);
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
                    self.loop_scope_stack.pop();
                    self.check_loop_secrecy(&public_before, env, *span);
                    for (bname, bid, uses_before, min_before) in outer_linear_before {
                        if let Some(b) = env.get_mut(&bname)
                            && b.id == bid
                        {
                            let single_use = b.mode.linearity == Linearity::Once
                                || matches!(b.grade, Grade::One | Grade::Aff);
                            if single_use && b.runtime_uses > uses_before {
                                self.emit(
                                    "E-QTT-LinearLoop",
                                    format!(
                                        "cannot consume outer linear/once/affine binding `{bname}` (grade {}, mode {}) inside a `for` loop body",
                                        b.grade, b.mode
                                    ),
                                    *span,
                                );
                            }
                            // A `for` loop may execute 0 times: do not credit must-use consumption.
                            b.min_runtime_uses = min_before;
                        }
                    }
                    for (bname, bid) in outer_unique_before {
                        if let Some(b) = env.get(&bname)
                            && b.id == bid
                            && b.uniqueness_state.any_consumed().is_some()
                        {
                            self.emit(
                                "E-Mode-UniqueViolation",
                                format!(
                                    "cannot consume outer `unique` binding `{bname}` inside a `for` loop body without reassigning it (would use-after-move on subsequent iterations)"
                                ),
                                *span,
                            );
                        }
                    }
                    for v in &assigned_in_loop {
                        smt_facts.invalidate_var(v);
                    }
                    smt_facts.atoms.extend(inductive_bounds);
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
                    // The guard is re-evaluated every iteration but checked here against
                    // pre-loop facts, so range proofs for it would be unsound.
                    self.no_overflow_proof_blocked += 1;
                    let cond_info = self.check_expr(
                        cond,
                        env,
                        allowed_effects,
                        Universe::Exec,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    self.no_overflow_proof_blocked -= 1;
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
                    let (mut loop_smt, inductive_bounds) =
                        widen_smt_for_loop(smt_facts, Some(cond), body, &assigned_in_loop);
                    extract_linear_conjuncts(cond, &mut loop_smt.atoms);
                    let outer_ids: BTreeSet<u64> = env.values().map(|b| b.id).collect();
                    let outer_linear_before: Vec<(String, u64, usize, usize)> = env
                        .values()
                        .filter(|b| {
                            !b.grade.is_erased()
                                && b.cap_effect.is_none()
                                && (b.mode.linearity == Linearity::Once
                                    || matches!(b.grade, Grade::One | Grade::Aff | Grade::Rel))
                        })
                        .map(|b| (b.name.clone(), b.id, b.runtime_uses, b.min_runtime_uses))
                        .collect();
                    let outer_unique_before: Vec<(String, u64)> = env
                        .values()
                        .filter(|b| {
                            !b.grade.is_erased()
                                && b.cap_effect.is_none()
                                && b.mode.uniqueness == Uniqueness::Unique
                                && b.uniqueness_state.any_consumed().is_none()
                                && !Self::type_crosses_uniqueness(b.ty.as_ref())
                        })
                        .map(|b| (b.name.clone(), b.id))
                        .collect();
                    self.loop_scope_stack.push(outer_ids);
                    let public_before = public_bindings(env);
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
                    self.loop_scope_stack.pop();
                    self.check_loop_secrecy(&public_before, env, *span);
                    for (bname, bid, uses_before, min_before) in outer_linear_before {
                        if let Some(b) = env.get_mut(&bname)
                            && b.id == bid
                        {
                            let single_use = b.mode.linearity == Linearity::Once
                                || matches!(b.grade, Grade::One | Grade::Aff);
                            if single_use && b.runtime_uses > uses_before {
                                self.emit(
                                    "E-QTT-LinearLoop",
                                    format!(
                                        "cannot consume outer linear/once/affine binding `{bname}` (grade {}, mode {}) inside a `while` loop body",
                                        b.grade, b.mode
                                    ),
                                    *span,
                                );
                            }
                            b.min_runtime_uses = min_before;
                        }
                    }
                    for (bname, bid) in outer_unique_before {
                        if let Some(b) = env.get(&bname)
                            && b.id == bid
                            && b.uniqueness_state.any_consumed().is_some()
                        {
                            self.emit(
                                "E-Mode-UniqueViolation",
                                format!(
                                    "cannot consume outer `unique` binding `{bname}` inside a `while` loop body without reassigning it (would use-after-move on subsequent iterations)"
                                ),
                                *span,
                            );
                        }
                    }
                    for v in &assigned_in_loop {
                        smt_facts.invalidate_var(v);
                    }
                    smt_facts.atoms.extend(inductive_bounds);
                }
                Stmt::Loop { body, span } => {
                    let assigned_in_loop = collect_assigned_vars_block(body);
                    let (mut loop_smt, inductive_bounds) =
                        widen_smt_for_loop(smt_facts, None, body, &assigned_in_loop);
                    let outer_ids: BTreeSet<u64> = env.values().map(|b| b.id).collect();
                    let outer_linear_before: Vec<(String, u64, usize, usize)> = env
                        .values()
                        .filter(|b| {
                            !b.grade.is_erased()
                                && b.cap_effect.is_none()
                                && (b.mode.linearity == Linearity::Once
                                    || matches!(b.grade, Grade::One | Grade::Aff | Grade::Rel))
                        })
                        .map(|b| (b.name.clone(), b.id, b.runtime_uses, b.min_runtime_uses))
                        .collect();
                    let outer_unique_before: Vec<(String, u64)> = env
                        .values()
                        .filter(|b| {
                            !b.grade.is_erased()
                                && b.cap_effect.is_none()
                                && b.mode.uniqueness == Uniqueness::Unique
                                && b.uniqueness_state.any_consumed().is_none()
                                && !Self::type_crosses_uniqueness(b.ty.as_ref())
                        })
                        .map(|b| (b.name.clone(), b.id))
                        .collect();
                    self.loop_scope_stack.push(outer_ids);
                    let public_before = public_bindings(env);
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
                    self.loop_scope_stack.pop();
                    self.check_loop_secrecy(&public_before, env, *span);
                    for (bname, bid, uses_before, min_before) in outer_linear_before {
                        if let Some(b) = env.get_mut(&bname)
                            && b.id == bid
                        {
                            let single_use = b.mode.linearity == Linearity::Once
                                || matches!(b.grade, Grade::One | Grade::Aff);
                            if single_use && b.runtime_uses > uses_before {
                                self.emit(
                                    "E-QTT-LinearLoop",
                                    format!(
                                        "cannot consume outer linear/once/affine binding `{bname}` (grade {}, mode {}) inside a `loop` body",
                                        b.grade, b.mode
                                    ),
                                    *span,
                                );
                            }
                            b.min_runtime_uses = min_before;
                        }
                    }
                    for (bname, bid) in outer_unique_before {
                        if let Some(b) = env.get(&bname)
                            && b.id == bid
                            && b.uniqueness_state.any_consumed().is_some()
                        {
                            self.emit(
                                "E-Mode-UniqueViolation",
                                format!(
                                    "cannot consume outer `unique` binding `{bname}` inside a `loop` body without reassigning it (would use-after-move on subsequent iterations)"
                                ),
                                *span,
                            );
                        }
                    }
                    for v in &assigned_in_loop {
                        smt_facts.invalidate_var(v);
                    }
                    smt_facts.atoms.extend(inductive_bounds);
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
                    extract_linear_conjuncts_with_env(cond, smt_facts, &mut then_smt.atoms);
                    then_smt.atoms.retain(|a| {
                        !a.lhs.coeffs.keys().any(|k| float_vars_snap.contains(k))
                            && !a.rhs.coeffs.keys().any(|k| float_vars_snap.contains(k))
                    });
                    let saved_resumes: Vec<usize> =
                        self.resume_stack.iter().map(|r| r.resume_count).collect();
                    let assigned_then = collect_assigned_vars_block(then_block);
                    let then_info = self.check_block(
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
                    let then_resumes: Vec<usize> =
                        self.resume_stack.iter().map(|r| r.resume_count).collect();
                    if let Some(eb) = else_block {
                        for (r, &c) in self.resume_stack.iter_mut().zip(&saved_resumes) {
                            r.resume_count = c;
                        }
                        let mut else_env = env.clone();
                        let mut else_smt = smt_facts.clone();
                        extract_negated_linear_conjuncts(cond, smt_facts, &mut else_smt.atoms);
                        else_smt.atoms.retain(|a| {
                            !a.lhs.coeffs.keys().any(|k| float_vars_snap.contains(k))
                                && !a.rhs.coeffs.keys().any(|k| float_vars_snap.contains(k))
                        });
                        let assigned_else = collect_assigned_vars_block(eb);
                        let else_info = self.check_block(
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
                        for (r, &tc) in self.resume_stack.iter_mut().zip(&then_resumes) {
                            r.resume_count = r.resume_count.max(tc);
                        }
                        if block_yields(then_block) && block_yields(eb) {
                            let (then_ty, else_ty) = (then_info.ty, else_info.ty);
                            let ty = match (&then_ty, &else_ty) {
                                (Some(a), Some(b)) => {
                                    let joined = subtype::join(a, b, &self.variances);
                                    if joined.is_none() {
                                        self.emit(
                                            "E-Type-Mismatch",
                                            format!(
                                                "`if` has type `{}`, but its `else` has type `{}`",
                                                format_type_expr(a),
                                                format_type_expr(b)
                                            ),
                                            *span,
                                        );
                                    }
                                    joined.or(then_ty)
                                }
                                _ => then_ty.or(else_ty),
                            };
                            last_info = ExprInfo {
                                ty,
                                universe: if then_info.universe == Universe::Obs0
                                    || else_info.universe == Universe::Obs0
                                {
                                    Universe::Obs0
                                } else {
                                    then_info.universe
                                },
                                mode: then_info.mode.join(else_info.mode),
                                cap_effect: None,
                                contains_cap: then_info
                                    .cap_effect
                                    .or(then_info.contains_cap)
                                    .or(else_info.cap_effect)
                                    .or(else_info.contains_cap),
                                tuple_elem_modes: None,
                                is_secret: then_info.is_secret || else_info.is_secret,
                            };
                        }
                        for v in assigned_then.union(&assigned_else) {
                            smt_facts.invalidate_var(v);
                        }
                        // Merge max (at-most-once) and min (must-use) usage counts across branches
                        // plus OxCaml dual uniqueness join (`Consumed ⊔ _ = Consumed`, `Aliased ⊔ FreshUnique = Aliased`)
                        let then_exits = block_always_returns(then_block);
                        let else_exits = block_always_returns(eb);
                        for (k, b) in env.iter_mut() {
                            let tu = then_env.get(k).map_or(b.runtime_uses, |x| x.runtime_uses);
                            let eu = else_env.get(k).map_or(b.runtime_uses, |x| x.runtime_uses);
                            let tmin = then_env
                                .get(k)
                                .map_or(b.min_runtime_uses, |x| x.min_runtime_uses);
                            let emin = else_env
                                .get(k)
                                .map_or(b.min_runtime_uses, |x| x.min_runtime_uses);
                            if then_exits && !else_exits {
                                b.runtime_uses = eu;
                                b.min_runtime_uses = emin;
                                if let Some(eb_b) = else_env.get(k)
                                    && eb_b.id == b.id
                                {
                                    b.uniqueness_state = eb_b.uniqueness_state.clone();
                                }
                            } else if else_exits && !then_exits {
                                b.runtime_uses = tu;
                                b.min_runtime_uses = tmin;
                                if let Some(tb_b) = then_env.get(k)
                                    && tb_b.id == b.id
                                {
                                    b.uniqueness_state = tb_b.uniqueness_state.clone();
                                }
                            } else {
                                b.runtime_uses = tu.max(eu);
                                b.min_runtime_uses = tmin.min(emin);
                                let t_uniq = then_env
                                    .get(k)
                                    .filter(|x| x.id == b.id)
                                    .map(|x| x.uniqueness_state.clone())
                                    .unwrap_or_else(|| b.uniqueness_state.clone());
                                let e_uniq = else_env
                                    .get(k)
                                    .filter(|x| x.id == b.id)
                                    .map(|x| x.uniqueness_state.clone())
                                    .unwrap_or_else(|| b.uniqueness_state.clone());
                                b.uniqueness_state = t_uniq.join(&e_uniq);
                            }
                            let tc = then_env.get(k).is_some_and(|x| x.is_consumed);
                            let ec = else_env.get(k).is_some_and(|x| x.is_consumed);
                            b.is_consumed = tc && ec;
                            let ts = then_env.get(k).is_some_and(|x| x.is_secret);
                            let es = else_env.get(k).is_some_and(|x| x.is_secret);
                            b.is_secret = b.is_secret || ts || es;
                        }
                    } else {
                        for (r, (&sc, &tc)) in self
                            .resume_stack
                            .iter_mut()
                            .zip(saved_resumes.iter().zip(&then_resumes))
                        {
                            r.resume_count = sc.max(tc);
                        }
                        let clamp_fact = extract_if_clamp_atom(cond, then_block);
                        for v in &assigned_then {
                            smt_facts.invalidate_var(v);
                        }
                        if let Some(atom) = clamp_fact
                            && !smt_facts.atom_mentions_float(&atom)
                        {
                            smt_facts.atoms.push(atom);
                        }
                        let then_exits = block_always_returns(then_block);
                        if then_exits {
                            let mut neg_atoms = Vec::new();
                            extract_negated_linear_conjuncts(cond, smt_facts, &mut neg_atoms);
                            for atom in neg_atoms {
                                if !smt_facts.atom_mentions_float(&atom) {
                                    smt_facts.atoms.push(atom);
                                }
                            }
                        }
                        for (k, b) in env.iter_mut() {
                            if let Some(tb) = then_env.get(k) {
                                if !then_exits {
                                    b.runtime_uses = b.runtime_uses.max(tb.runtime_uses);
                                    if tb.id == b.id {
                                        b.uniqueness_state =
                                            b.uniqueness_state.join(&tb.uniqueness_state);
                                    }
                                }
                                // Without an `else` branch, `then_block` may be skipped:
                                // `b.min_runtime_uses` stays unchanged so conditional-only
                                // consumption cannot silence a linear leak!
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
            if self.result_blocks.contains(&std::ptr::from_ref(block).addr())
                && let Some(expected) = expected_ret_ty
                && let Some(actual) = &last_info.ty
            {
                let context = format!("return value of function `{context_name}`");
                self.check_expr_satisfies_type(
                    expected, tail, actual, env, smt_facts, tail.span(), &context,
                );
            }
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
        let deferred = matches!(
            expr,
            Expr::Closure { .. } | Expr::Lazy { .. } | Expr::Thunk { .. }
        );
        self.no_overflow_proof_blocked += usize::from(deferred);
        let info = self.check_expr_inner(
            expr,
            env,
            allowed_effects,
            ctx_universe,
            recorded_bindings,
            fn_meta,
            smt_facts,
        );
        self.no_overflow_proof_blocked -= usize::from(deferred);
        info.with_known_secrecy()
    }

    /// Records that the `Exec` integer operation `expr` cannot overflow a 64-bit `Int`, when
    /// `qme-smt` kernel-verifies `-2^62 <= expr <= 2^62` from the facts valid at this point.
    fn try_prove_no_overflow(
        &mut self,
        expr: &Expr,
        l_ty: Option<&TypeExpr>,
        r_ty: Option<&TypeExpr>,
        smt_facts: &SmtFactEnv,
    ) {
        const BOUND: i128 = 1 << 62;
        let plain_int = |t: Option<&TypeExpr>| {
            t.is_some_and(|t| matches!(unwrap_refined(t).kind, TypeKind::Int | TypeKind::Nat))
        };
        if self.no_overflow_proof_blocked > 0 || !plain_int(l_ty) || !plain_int(r_ty) {
            return;
        }
        let Some(lin) = lower_linear_expr(expr) else { return };
        if smt_facts.mentions_float(&lin) {
            return;
        }
        let proven = if lin.coeffs.is_empty() {
            (-BOUND..=BOUND).contains(&lin.constant)
        } else {
            let assumptions = smt_facts.build_assumptions();
            // Cheap pre-filter: a variable no fact mentions has no bound to prove from.
            let constrained = |v: &String| {
                assumptions
                    .iter()
                    .any(|a| a.lhs.coeffs.contains_key(v) || a.rhs.coeffs.contains_key(v))
            };
            lin.coeffs.keys().all(constrained)
                && matches!(
                    OxizSolver::new().solve_vc(&RefinementVc::new(
                        "int_no_overflow",
                        assumptions,
                        vec![
                            ArithAtom::le(lin.clone(), LinearExpr::constant(BOUND)),
                            ArithAtom::ge(lin, LinearExpr::constant(-BOUND)),
                        ],
                    )),
                    SmtVerdict::Verified(_)
                )
        };
        if proven {
            self.proven_no_overflow.insert(binders::display(&no_overflow_key(expr)));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr_inner(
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
                if env.contains_key(name) {
                    let b_snap = env[name].clone();
                    if ctx_universe == Universe::Exec {
                        if b_snap.universe == Universe::Obs0 {
                            return ExprInfo {
                                ty: b_snap.ty,
                                universe: Universe::Obs0,
                                mode: b_snap.mode,
                                cap_effect: b_snap.cap_effect.clone(),
                                contains_cap: b_snap.cap_effect,
                                tuple_elem_modes: None,
                                is_secret: b_snap.is_secret,
                            };
                        }
                        if b_snap.grade.is_erased() {
                            self.emit(
                                "E-QTT-ZeroLeak",
                                format!(
                                    "grade-0 binding `{name}` cannot be used in runtime `Exec` context (0 <= 1 is FALSE)"
                                ),
                                *span,
                            );
                        } else if b_snap.cap_effect.is_none() {
                            let single_use = b_snap.mode.linearity == Linearity::Once
                                || matches!(b_snap.grade, Grade::One | Grade::Aff);
                            if single_use && b_snap.is_consumed {
                                self.emit(
                                    "E-QTT-Linearity",
                                    format!(
                                        "linear/once binding `{name}` (grade {}, mode {}) used more than once",
                                        b_snap.grade, b_snap.mode
                                    ),
                                    *span,
                                );
                            }
                            if let Some((rid, rname, rpath)) = Self::extract_access_path(expr, env) {
                                self.check_path_not_consumed(
                                    env,
                                    rid,
                                    &rname,
                                    &rpath,
                                    *span,
                                    "expression",
                                );
                            }
                            if let Some(b) = env.get_mut(name) {
                                b.runtime_uses += 1;
                                b.min_runtime_uses += 1;
                                if single_use {
                                    b.is_consumed = true;
                                }
                            }
                        }
                    }
                    // Compute live uniqueness reflecting any prior aliasing or partial field moves
                    let eff_u = if b_snap.mode.uniqueness == Uniqueness::Unique {
                        if let Some((rid, rname, rpath)) = Self::extract_access_path(expr, env)
                            && let Some(st) = Self::lookup_path_uniqueness(env, rid, &rname, &rpath)
                        {
                            if st.any_non_fresh().is_none() {
                                Uniqueness::Unique
                            } else {
                                Uniqueness::Aliased
                            }
                        } else if b_snap.uniqueness_state.any_non_fresh().is_none() {
                            Uniqueness::Unique
                        } else {
                            Uniqueness::Aliased
                        }
                    } else {
                        Uniqueness::Aliased
                    };
                    let live_mode = Mode::new(eff_u, b_snap.mode.linearity, b_snap.mode.locality);
                    let tuple_elem_modes = b_snap.ty.as_ref().and_then(|t| {
                        match &unwrap_refined(t).kind {
                            TypeKind::Tuple(elems) => Some(elems.iter().map(|e| e.mode).collect()),
                            _ => None,
                        }
                    });
                    ExprInfo {
                        ty: b_snap.ty,
                        universe: b_snap.universe,
                        mode: live_mode,
                        cap_effect: b_snap.cap_effect.clone(),
                        contains_cap: b_snap.cap_effect,
                        tuple_elem_modes,
                        is_secret: b_snap.is_secret,
                    }
                } else if let Some((enum_name, variant)) = name.rsplit_once("::")
                    && let Some(edecl) = self.enums.get(enum_name)
                    && edecl.variants.iter().any(|v| v.name == variant)
                {
                    ExprInfo {
                        ty: Some(TypeExpr::named(enum_name)),
                        universe: Universe::Exec,
                        mode: Mode::unique_global(),
                        cap_effect: None,
                        contains_cap: None,
                        tuple_elem_modes: None,
                        is_secret: false,
                    }
                } else if let Some(sig) = self.fn_sigs.get(name) {
                    ExprInfo { ty: Some(sig.fn_type()), ..ExprInfo::pure_exec() }
                } else if self.structs.contains_key(name)
                    || self.enums.contains_key(name)
                    || self.specs.contains_key(name)
                    || self.region_name_stack.contains(name)
                {
                    ExprInfo::pure_exec()
                } else {
                    self.emit(
                        "E-Scope-Unknown",
                        format!("unknown variable `{name}`"),
                        *span,
                    );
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
                // `&&` and `||` may skip the right side, so nothing it does is certain afterwards.
                let skipped = matches!(op, BinOp::And | BinOp::Or)
                    .then(|| (env.clone(), smt_facts.clone()));
                let r = self.check_expr(
                    rhs,
                    env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    smt_facts,
                );
                if let Some((env_if_skipped, facts_if_skipped)) = skipped {
                    for (name, b) in env.iter_mut() {
                        if let Some(before) = env_if_skipped.get(name) {
                            b.min_runtime_uses = before.min_runtime_uses;
                            b.is_consumed = before.is_consumed;
                        }
                    }
                    *smt_facts = facts_if_skipped;
                    let mut assigned = BTreeSet::new();
                    collect_assigned_vars_expr(rhs, &mut assigned);
                    for v in &assigned {
                        let old = binders::old_version(v, self.fresh_id());
                        smt_facts.assign_var(v, &old);
                    }
                    if values::may_call(rhs) {
                        self.invalidate_handler_mutated(smt_facts);
                    }
                }
                let l_is_float = l.ty.as_ref().is_some_and(is_float_ty);
                let r_is_float = r.ty.as_ref().is_some_and(is_float_ty);
                if ctx_universe == Universe::Exec && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                {
                    self.try_prove_no_overflow(expr, l.ty.as_ref(), r.ty.as_ref(), smt_facts);
                }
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
                let is_secret = self.holds_secret(&l) || self.holds_secret(&r);
                let one_step = |i: &ExprInfo| {
                    i.ty.as_ref().is_some_and(|t| is_int_family(t) || is_bool_ty(t) || is_float_ty(t))
                };
                if ctx_universe == Universe::Exec
                    && matches!(op, BinOp::Eq | BinOp::Ne)
                    && is_secret
                    && !(one_step(&l) && one_step(&r))
                {
                    self.emit_early_exit_comparison(&format!("`{op}`"), *span);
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
                                && !self.types_compatible(rt, lt)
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
                            let mut int_ty = if matches!(op, BinOp::Add | BinOp::Mul)
                                && l.ty
                                    .as_ref()
                                    .is_some_and(|t| matches!(unwrap_refined(t).kind, TypeKind::Nat))
                                && r.ty
                                    .as_ref()
                                    .is_some_and(|t| matches!(unwrap_refined(t).kind, TypeKind::Nat))
                            {
                                TypeExpr::nat()
                            } else {
                                merge_int_result_ty(l.ty.as_ref(), r.ty.as_ref())
                            };
                            let result_is_unsigned_fixed = matches!(
                                int_ty.kind,
                                TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::Usize
                            );
                            let operands_may_be_signed = matches!(op, BinOp::Sub)
                                || l.ty.as_ref().is_some_and(|t| {
                                    matches!(unwrap_refined(t).kind, TypeKind::Int | TypeKind::I64)
                                })
                                || r.ty.as_ref().is_some_and(|t| {
                                    matches!(unwrap_refined(t).kind, TypeKind::Int | TypeKind::I64)
                                });
                            if result_is_unsigned_fixed
                                && operands_may_be_signed
                                && let Err(reason) = self.prove_expr_non_negative(expr, env, smt_facts)
                            {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "unsigned `{}` operation `{expr}` may underflow (`< 0`: {reason})",
                                        format_type_expr(&int_ty)
                                    ),
                                    *span,
                                );
                                int_ty = TypeExpr::int();
                            }
                            Some(int_ty)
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
                        // The amount of a shift says nothing about the type of its result.
                        let r_ty = r.ty.as_ref().filter(|_| !matches!(op, BinOp::Shl | BinOp::Shr));
                        Some(merge_int_result_ty(l.ty.as_ref(), r_ty))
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
                            && !self.types_compatible(rt, lt)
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
                    contains_cap: None,
                    tuple_elem_modes: None,
                    is_secret,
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
                            } else if matches!(
                                unwrap_refined(ty).kind,
                                TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::Usize
                            ) {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "unary `-` cannot be applied to unsigned type `{}`",
                                        format_type_expr(ty)
                                    ),
                                    *span,
                                );
                                Some(TypeExpr::int())
                            } else if matches!(unwrap_refined(ty).kind, TypeKind::Nat) {
                                Some(TypeExpr::int())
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
                    contains_cap: None,
                    tuple_elem_modes: None,
                    is_secret: info.is_secret,
                }
            }
            Expr::Call { callee, args, span } => {
                // Pre-fetch expected parameter modes so simultaneous-argument overlap detection
                // distinguishes conflicting `unique` / borrow-vs-unique uses from safe disjoint
                // field moves (`pair(r.a, r.b)`) and multiple read-only `local` borrows (`f(x, x)`).
                let expected_param_modes: Vec<Option<Mode>> =
                    if let Some(sig) = self.fn_sigs.get(callee) {
                        sig.params
                            .iter()
                            .map(|p| {
                                Some(Mode::new(
                                    p.mode.uniqueness,
                                    p.mode.linearity,
                                    Self::effective_param_locality(p),
                                ))
                            })
                            .collect()
                    } else if let Some(b) = env.get(callee)
                        && let Some(ref bty) = b.ty
                        && let TypeKind::Fn { params, .. } = &unwrap_refined(bty).kind
                    {
                        params
                            .iter()
                            .map(|p| {
                                Some(Mode::new(
                                    p.mode.uniqueness,
                                    p.mode.linearity,
                                    Self::effective_param_locality(p),
                                ))
                            })
                            .collect()
                    } else if matches!(callee.as_str(), "Array::clone" | "ct_eq") {
                        let borrowed =
                            Mode::new(Uniqueness::Aliased, Linearity::Many, Locality::Local);
                        vec![Some(borrowed); args.len()]
                    } else {
                        vec![None; args.len()]
                    };

                // Track `(root_id, root_name, path, expects_unique)` for simultaneous overlap check
                let mut seen_unique_args: Vec<(u64, String, Vec<String>, bool)> = Vec::new();
                let mut any_arg_secret = false;
                let mut arg_infos: Vec<ExprInfo> = Vec::with_capacity(args.len());
                for (arg_idx, arg) in args.iter().enumerate() {
                    if ctx_universe == Universe::Exec
                        && let Some((rid, rname, rpath)) = Self::extract_access_path(arg, env)
                        && let Some(b) = env.get(&rname)
                        && b.mode.uniqueness == Uniqueness::Unique
                        && b.cap_effect.is_none()
                        && !b.grade.is_erased()
                    {
                        let mut path_ty = b.ty.clone();
                        for seg in &rpath {
                            path_ty =
                                path_ty.as_ref().and_then(|t| self.lookup_field_type(t, seg));
                        }
                        if !Self::type_crosses_uniqueness(path_ty.as_ref()) {
                            let param_mode = expected_param_modes.get(arg_idx).copied().flatten();
                            let cur_is_unique = param_mode
                                .is_none_or(|m| m.uniqueness == Uniqueness::Unique);
                            if let Some((_, _, _, prev_is_unique)) =
                                seen_unique_args.iter().find(|(pid, _, ppath, _)| {
                                    *pid == rid && Self::paths_overlap(ppath, &rpath)
                                })
                                && (*prev_is_unique || cur_is_unique)
                            {
                                let full = Self::format_access_path(&rname, &rpath);
                                self.emit(
                                    "E-Mode-UniqueAlias",
                                    format!(
                                        "unique binding `{full}` cannot be used simultaneously with conflicting unique/borrowed arguments in the same call"
                                    ),
                                    arg.span(),
                                );
                            } else {
                                seen_unique_args.push((rid, rname, rpath, cur_is_unique));
                            }
                        }
                    }
                    // Bidirectional type inference for stream combinator callables (`filter`, `map`, `fold`):
                    // hydrate `TypeKind::Infer` closure parameters from the stream element / accumulator types,
                    // and resolve bare function-name references (e.g. `|> map(square)`).
                    let expected_fn_param_tys: Option<Vec<TypeExpr>> =
                        if matches!(callee.as_str(), "filter" | "map") && arg_idx == 1 {
                            let elem_ty = arg_infos
                                .first()
                                .and_then(|i| i.ty.as_ref())
                                .and_then(stream_elem_type)
                                .unwrap_or_else(TypeExpr::int);
                            Some(vec![elem_ty])
                        } else if callee == "fold" && arg_idx == 2 {
                            let elem_ty = arg_infos
                                .first()
                                .and_then(|i| i.ty.as_ref())
                                .and_then(stream_elem_type)
                                .unwrap_or_else(TypeExpr::int);
                            let acc_ty = arg_infos
                                .get(1)
                                .and_then(|i| i.ty.clone())
                                .unwrap_or_else(TypeExpr::int);
                            // The closure also gets its own results back, which keep no refinement.
                            Some(vec![unwrap_refined(&acc_ty).clone(), elem_ty])
                        } else if let Some(sig) = self.fn_sigs.get(callee)
                            && sig.type_params.is_empty()
                            && let Some(ty) = sig.params.get(arg_idx)
                            && let TypeKind::Fn { params, .. } = &unwrap_refined(ty).kind
                        {
                            Some(params.clone())
                        } else {
                            None
                        };

                    let a_info = if let Some(ref exp_params) = expected_fn_param_tys {
                        match arg {
                            Expr::Closure {
                                mode,
                                params,
                                body,
                                span: cspan,
                            } => {
                                let hydrated_params: Vec<crate::lang::ast::Param> = params
                                    .iter()
                                    .enumerate()
                                    .map(|(pi, p)| {
                                        if matches!(p.ty.kind, TypeKind::Infer) {
                                            let inferred = exp_params
                                                .get(pi)
                                                .cloned()
                                                .unwrap_or_else(TypeExpr::int);
                                            crate::lang::ast::Param {
                                                name: p.name.clone(),
                                                grade: p.grade,
                                                mode: p.mode,
                                                is_secret: p.is_secret,
                                                ty: TypeExpr {
                                                    grade: p.grade,
                                                    mode: p.mode,
                                                    is_secret: p.is_secret || inferred.is_secret,
                                                    kind: inferred.kind,
                                                },
                                                span: p.span,
                                            }
                                        } else {
                                            p.clone()
                                        }
                                    })
                                    .collect();
                                let hydrated = Expr::Closure {
                                    mode: *mode,
                                    params: hydrated_params,
                                    body: body.clone(),
                                    span: *cspan,
                                };
                                self.check_expr(
                                    &hydrated,
                                    env,
                                    allowed_effects,
                                    ctx_universe,
                                    recorded_bindings,
                                    fn_meta,
                                    smt_facts,
                                )
                            }
                            _ => self.check_expr(
                                arg,
                                env,
                                allowed_effects,
                                ctx_universe,
                                recorded_bindings,
                                fn_meta,
                                smt_facts,
                            ),
                        }
                    } else {
                        self.check_expr(
                            arg,
                            env,
                            allowed_effects,
                            ctx_universe,
                            recorded_bindings,
                            fn_meta,
                            smt_facts,
                        )
                    };
                    any_arg_secret |= self.holds_secret(&a_info);
                    if ctx_universe == Universe::Exec
                        && let Err(err) =
                            check_universe_flow(a_info.universe, Universe::Exec, "call argument")
                    {
                        self.emit("E-Obs0-Isolation", err.to_string(), *span);
                    }
                    arg_infos.push(a_info);
                }

                // Resolve callee & check arity + argument types + 3-axis OxCaml submoding/borrowing
                let mut call_contains_cap: Option<String> = None;
                let (ret_ty, ret_mode) = self.resolve_call(
                    callee,
                    args,
                    &arg_infos,
                    env,
                    allowed_effects,
                    ctx_universe,
                    fn_meta,
                    smt_facts,
                    &mut call_contains_cap,
                    *span,
                );

                // A declared function states the secrecy of its result, which its own check enforces.
                // A builtin has no such declaration, so its result is as secret as its arguments,
                // and only `declassify_ct` removes that.
                let is_builtin = binders::BUILTIN_FNS.contains(&callee.as_str())
                    || callee.starts_with("Array::");
                let is_secret = is_builtin && callee != "declassify_ct" && any_arg_secret;
                if is_builtin && ctx_universe == Universe::Exec {
                    self.check_public_builtin_args(callee, args, &arg_infos);
                }
                let ret_tuple_modes = ret_ty.as_ref().and_then(|t| match &unwrap_refined(t).kind {
                    TypeKind::Tuple(elems) => Some(elems.iter().map(|e| e.mode).collect()),
                    _ => None,
                });
                ExprInfo {
                    ty: ret_ty,
                    universe: Universe::Exec,
                    mode: ret_mode,
                    cap_effect: None,
                    contains_cap: call_contains_cap,
                    tuple_elem_modes: ret_tuple_modes,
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
                        // Non-consuming borrow/read inspection — still MUST enforce Grade-0, Obs_0,
                        // and OxCaml use-after-unique-move checks!
                        let info = if let Some((rid, root_name, path)) =
                            Self::extract_access_path(receiver, env)
                            && let Some(b) = env.get(&root_name).cloned()
                        {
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
                                } else {
                                    self.check_path_not_consumed(
                                        env,
                                        rid,
                                        &root_name,
                                        &path,
                                        *rspan,
                                        &format!("`.{method}` call"),
                                    );
                                }
                            }
                            ExprInfo {
                                ty: b.ty.clone(),
                                universe: b.universe,
                                mode: b.mode,
                                cap_effect: b.cap_effect.clone(),
                                contains_cap: b.cap_effect.clone(),
                                tuple_elem_modes: None,
                                is_secret: b.is_secret,
                            }
                        } else {
                            ExprInfo::pure_exec()
                        }
                        .with_known_secrecy();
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

                // In-place mutation / Perceus reuse requires `unique` mode (and not downgraded to `aliased`)!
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
                    any_arg_secret |= self.holds_secret(&a_info);
                    if a_info.is_secret
                        && ctx_universe == Universe::Exec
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
                    "len" => Some(TypeExpr::nat()),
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
                        } else if ctx_universe == Universe::Exec
                            && let Some(idx_expr) = args.first()
                        {
                            self.check_array_bounds(
                                recv_info.ty.as_ref(),
                                idx_expr,
                                env,
                                smt_facts,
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
                        } else if ctx_universe == Universe::Exec
                            && let Some(idx_expr) = args.first()
                        {
                            self.check_array_bounds(
                                recv_info.ty.as_ref(),
                                idx_expr,
                                env,
                                smt_facts,
                                *span,
                            );
                        }
                        if let (Some(elem_ty), Some(val_ty), Some(val_expr)) = (
                            recv_elem_ty.as_ref(),
                            arg_infos.get(1).and_then(|a| a.ty.as_ref()),
                            args.get(1),
                        ) {
                            self.check_expr_satisfies_type(
                                &subtype::with_secrecy(elem_ty, subtype::hides(val_ty)),
                                val_expr,
                                val_ty,
                                env,
                                smt_facts,
                                *span,
                                "`.set_inplace(...)` value",
                            );
                        }
                        if ctx_universe == Universe::Exec
                            && let Some(val_info) = arg_infos.get(1)
                        {
                            self.check_submode(
                                "set_inplace value",
                                val_info,
                                Mode::new(
                                    Uniqueness::Aliased,
                                    Linearity::Once,
                                    recv_info.mode.locality,
                                ),
                                recv_elem_ty.as_ref(),
                                "`.set_inplace(...)`",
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
                        contains_cap: None,
                        tuple_elem_modes: None,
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
                        contains_cap: None,
                        tuple_elem_modes: None,
                        is_secret: out_secret,
                    }
                } else {
                    ExprInfo {
                        ty: out_ty,
                        universe: Universe::Exec,
                        mode: Mode::global_shared(),
                        cap_effect: None,
                        contains_cap: None,
                        tuple_elem_modes: None,
                        is_secret: out_secret,
                    }
                }
            }
            Expr::Field { base, field, span } => {
                if let Some((root_id, root_name, full_path)) = Self::extract_access_path(expr, env)
                    && let Some(b) = env.get(&root_name).cloned()
                {
                    if ctx_universe == Universe::Exec {
                        if b.universe == Universe::Obs0 {
                            if let Err(err) = check_universe_flow(
                                b.universe,
                                Universe::Exec,
                                &format!("field access on `{root_name}`"),
                            ) {
                                self.emit("E-Obs0-Isolation", err.to_string(), *span);
                            }
                        } else if b.grade.is_erased() {
                            self.emit(
                                "E-QTT-ZeroLeak",
                                format!(
                                    "grade-0 binding `{root_name}` cannot be used in runtime `Exec` context (0 <= 1 is FALSE)"
                                ),
                                *span,
                            );
                        } else {
                            self.check_path_not_consumed(
                                env,
                                root_id,
                                &root_name,
                                &full_path,
                                *span,
                                "field access",
                            );
                        }
                    }
                    // Walk field types along `full_path` from root binding type
                    let mut cur_ty = b.ty.clone();
                    for seg in &full_path {
                        if let Some(prev_ty) = cur_ty.take() {
                            match self.lookup_field_type(&prev_ty, seg) {
                                Some(next_ty) => cur_ty = Some(next_ty),
                                None => {
                                    self.emit(
                                        "E-Field-Unknown",
                                        format!(
                                            "unknown field `.{seg}` on type `{}`",
                                            format_type_expr(&prev_ty)
                                        ),
                                        *span,
                                    );
                                    break;
                                }
                            }
                        } else {
                            break;
                        }
                    }
                    let path_state = b.uniqueness_state.state_at(&full_path);
                    let field_decl_unique = cur_ty
                        .as_ref()
                        .is_some_and(|t| t.mode.uniqueness == Uniqueness::Unique);
                    let eff_u = if (b.mode.uniqueness == Uniqueness::Unique || field_decl_unique)
                        && path_state.any_non_fresh().is_none()
                    {
                        Uniqueness::Unique
                    } else {
                        Uniqueness::Aliased
                    };
                    let field_cap = cur_ty
                        .as_ref()
                        .and_then(|t| t.cap_effect_name().map(str::to_string));
                    let eff_loc = if field_cap.is_some() {
                        Locality::Local
                    } else if self.type_crosses_uniqueness_ty(cur_ty.as_ref()) {
                        Locality::Global
                    } else {
                        b.mode.locality
                    };
                    ExprInfo {
                        ty: cur_ty,
                        universe: b.universe,
                        mode: Mode::new(eff_u, b.mode.linearity, eff_loc),
                        cap_effect: field_cap.clone(),
                        contains_cap: field_cap,
                        tuple_elem_modes: None,
                        is_secret: b.is_secret,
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
                    let field_ty = if let Some(ref base_ty) = info.ty {
                        match self.lookup_field_type(base_ty, field) {
                            Some(t) => Some(t),
                            None => {
                                self.emit(
                                    "E-Field-Unknown",
                                    format!(
                                        "unknown field `.{field}` on type `{}`",
                                        format_type_expr(base_ty)
                                    ),
                                    *span,
                                );
                                None
                            }
                        }
                    } else {
                        None
                    };
                    let field_cap = field_ty
                        .as_ref()
                        .and_then(|t| t.cap_effect_name().map(str::to_string));
                    let eff_loc = if field_cap.is_some() {
                        Locality::Local
                    } else if self.type_crosses_uniqueness_ty(field_ty.as_ref()) {
                        Locality::Global
                    } else {
                        info.mode.locality
                    };
                    ExprInfo {
                        ty: field_ty,
                        mode: Mode::new(info.mode.uniqueness, info.mode.linearity, eff_loc),
                        cap_effect: field_cap.clone(),
                        contains_cap: field_cap.or(info.contains_cap),
                        tuple_elem_modes: None,
                        ..info
                    }
                }
            }
            Expr::Index { base, index, span } => {
                // Reading an array element `arr[i]` is a non-consuming transient borrow of `arr`,
                // while still rejecting use-after-unique-move, Grade-0 leaks, and Obs_0 isolation!
                let b_info = if let Some((root_id, root_name, path)) =
                    Self::extract_access_path(base, env)
                    && let Some(b) = env.get(&root_name).cloned()
                {
                    if ctx_universe == Universe::Exec {
                        if b.universe == Universe::Obs0 {
                            if let Err(err) = check_universe_flow(
                                b.universe,
                                Universe::Exec,
                                &format!("array index base `{root_name}`"),
                            ) {
                                self.emit("E-Obs0-Isolation", err.to_string(), base.span());
                            }
                        } else if b.grade.is_erased() {
                            self.emit(
                                "E-QTT-ZeroLeak",
                                format!(
                                    "grade-0 binding `{root_name}` cannot be used in runtime `Exec` context (0 <= 1 is FALSE)"
                                ),
                                base.span(),
                            );
                        } else {
                            self.check_path_not_consumed(
                                env,
                                root_id,
                                &root_name,
                                &path,
                                base.span(),
                                "array indexing",
                            );
                        }
                    }
                    let mut cur_ty = b.ty.clone();
                    for seg in &path {
                        cur_ty = cur_ty.as_ref().and_then(|t| self.lookup_field_type(t, seg));
                    }
                    ExprInfo {
                        ty: cur_ty,
                        universe: b.universe,
                        mode: b.mode,
                        cap_effect: b.cap_effect,
                        contains_cap: None,
                        tuple_elem_modes: None,
                        is_secret: b.is_secret,
                    }
                    .with_known_secrecy()
                } else {
                    self.check_expr(
                        base,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    )
                };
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
                    } else {
                        self.check_array_bounds(b_info.ty.as_ref(), index, env, smt_facts, *span);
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
                let elem_loc = if self.type_crosses_uniqueness_ty(elem_ty.as_ref()) {
                    Locality::Global
                } else {
                    b_info.mode.locality
                };
                ExprInfo {
                    ty: elem_ty,
                    universe: max_u,
                    mode: Mode::new(Uniqueness::Aliased, Linearity::Many, elem_loc),
                    cap_effect: None,
                    contains_cap: None,
                    tuple_elem_modes: None,
                    is_secret: b_info.is_secret || i_info.is_secret,
                }
            }
            Expr::Tuple(elems, span) => {
                let mut joined_locality = Locality::Global;
                let mut joined_linearity = Linearity::Many;
                let mut joined_universe = ctx_universe;
                let mut any_secret = false;
                let mut any_cap: Option<String> = None;
                let mut elem_tys = Vec::with_capacity(elems.len());
                let mut elem_modes = Vec::with_capacity(elems.len());
                let mut elem_infos = Vec::with_capacity(elems.len());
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
                    if info.mode.locality == Locality::Local
                        && !self.type_crosses_uniqueness_ty(info.ty.as_ref())
                    {
                        joined_locality = Locality::Local;
                    }
                    if info.mode.linearity == Linearity::Once {
                        joined_linearity = Linearity::Once;
                    }
                    if any_cap.is_none() {
                        any_cap = info
                            .cap_effect
                            .clone()
                            .or_else(|| info.contains_cap.clone());
                    }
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
                    if ctx_universe == Universe::Exec {
                        let use_mode = if info.mode.uniqueness == Uniqueness::Unique {
                            Mode::new(Uniqueness::Unique, info.mode.linearity, info.mode.locality)
                        } else {
                            Mode::new(Uniqueness::Aliased, info.mode.linearity, Locality::Global)
                        };
                        self.apply_path_uniqueness_use(e, info.ty.as_ref(), use_mode, env, e.span());
                    }
                    elem_modes.push(info.mode);
                    match info.value_type() {
                        Some(t) => elem_tys.push(t),
                        None => all_known = false,
                    }
                    elem_infos.push(info);
                }
                let uniq_inputs: Vec<(&ExprInfo, Option<&TypeExpr>)> =
                    elem_infos.iter().map(|i| (i, None)).collect();
                let res_uniq = self.aggregate_uniqueness(&uniq_inputs);
                if any_cap.is_some() {
                    joined_locality = Locality::Local;
                }
                ExprInfo {
                    ty: if all_known {
                        Some(TypeExpr::tuple(elem_tys))
                    } else {
                        None
                    },
                    universe: joined_universe,
                    mode: Mode::new(res_uniq, joined_linearity, joined_locality),
                    cap_effect: None,
                    contains_cap: any_cap,
                    tuple_elem_modes: Some(elem_modes),
                    // The type of each element states its secrecy.
                    is_secret: any_secret && !all_known,
                }
            }
            Expr::ArrayLit(elems, span) => {
                let mut joined_locality = Locality::Global;
                let mut joined_universe = ctx_universe;
                let mut any_secret = false;
                let mut any_cap: Option<String> = None;
                let mut first_elem_ty: Option<TypeExpr> = None;
                let mut elem_infos = Vec::with_capacity(elems.len());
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
                    if info.mode.locality == Locality::Local
                        && !self.type_crosses_uniqueness_ty(info.ty.as_ref())
                    {
                        joined_locality = Locality::Local;
                    }
                    if any_cap.is_none() {
                        any_cap = info
                            .cap_effect
                            .clone()
                            .or_else(|| info.contains_cap.clone());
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
                    if ctx_universe == Universe::Exec {
                        let use_mode = if info.mode.uniqueness == Uniqueness::Unique {
                            Mode::new(Uniqueness::Unique, info.mode.linearity, info.mode.locality)
                        } else {
                            Mode::new(Uniqueness::Aliased, info.mode.linearity, Locality::Global)
                        };
                        self.apply_path_uniqueness_use(e, info.ty.as_ref(), use_mode, env, e.span());
                    }
                    if let Some(et) = info.value_type() {
                        if let Some(ref expected) = first_elem_ty {
                            match subtype::join(expected, &et, &self.variances) {
                                Some(joined) => first_elem_ty = Some(joined),
                                None => {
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
                            }
                        } else {
                            first_elem_ty = Some(et);
                        }
                    }
                    elem_infos.push(info);
                }
                self.record_parts(elems, elem_infos.iter().map(ExprInfo::value_type).collect());
                let uniq_inputs: Vec<(&ExprInfo, Option<&TypeExpr>)> =
                    elem_infos.iter().map(|i| (i, None)).collect();
                let res_uniq = self.aggregate_uniqueness(&uniq_inputs);
                if any_cap.is_some() {
                    joined_locality = Locality::Local;
                }
                ExprInfo {
                    ty: Some(array_type_with_len(
                        first_elem_ty,
                        Some(Expr::Int(elems.len() as i128, *span)),
                    )),
                    universe: joined_universe,
                    mode: Mode::new(res_uniq, Linearity::Many, joined_locality),
                    cap_effect: None,
                    contains_cap: any_cap,
                    tuple_elem_modes: None,
                    is_secret: any_secret,
                }
            }
            Expr::StructLit {
                name,
                fields,
                base,
                span,
            } => {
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
                    if base.is_none() {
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
                }
                let mut seen_unique_paths: Vec<(u64, String, Vec<String>)> = Vec::new();
                let mut joined_locality = Locality::Global;
                let mut joined_linearity = Linearity::Many;
                let mut joined_universe = ctx_universe;
                let mut any_secret = false;
                let mut any_cap: Option<String> = None;
                let mut all_fields_unique = true;
                let tp_set: BTreeSet<String> = struct_decl
                    .as_ref()
                    .map(|d| d.type_params.iter().cloned().collect())
                    .unwrap_or_default();
                let mut subst: BTreeMap<String, TypeExpr> = BTreeMap::new();
                let mut base_ty: Option<TypeExpr> = None;
                if let Some(base_expr) = base {
                    if ctx_universe == Universe::Exec
                        && let Some((rid, rname, rpath)) = Self::extract_access_path(base_expr, env)
                        && let Some(b) = env.get(&rname)
                        && b.mode.uniqueness == Uniqueness::Unique
                        && b.cap_effect.is_none()
                        && !b.grade.is_erased()
                    {
                        seen_unique_paths.push((rid, rname, rpath));
                    }
                    let base_info = self.check_expr(
                        base_expr,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    if base_info.mode.uniqueness != Uniqueness::Unique {
                        all_fields_unique = false;
                    }
                    if base_info.mode.locality == Locality::Local {
                        joined_locality = Locality::Local;
                    }
                    if base_info.mode.linearity == Linearity::Once {
                        joined_linearity = Linearity::Once;
                    }
                    if any_cap.is_none() {
                        any_cap = base_info
                            .cap_effect
                            .clone()
                            .or_else(|| base_info.contains_cap.clone());
                    }
                    any_secret |= base_info.is_secret;
                    if ctx_universe == Universe::Exec {
                        if let Err(err) = check_universe_flow(
                            base_info.universe,
                            Universe::Exec,
                            &format!("struct `{name}` update base"),
                        ) {
                            self.emit("E-Obs0-Isolation", err.to_string(), base_expr.span());
                        }
                        let base_use_mode = if base_info.mode.uniqueness == Uniqueness::Unique {
                            Mode::new(
                                Uniqueness::Unique,
                                base_info.mode.linearity,
                                base_info.mode.locality,
                            )
                        } else {
                            Mode::new(Uniqueness::Aliased, base_info.mode.linearity, Locality::Global)
                        };
                        self.apply_path_uniqueness_use(
                            base_expr,
                            base_info.ty.as_ref(),
                            base_use_mode,
                            env,
                            base_expr.span(),
                        );
                    }
                    if matches!(base_info.universe, Universe::Obs0) {
                        joined_universe = Universe::Obs0;
                    }
                    if let Some(ref bty) = base_info.ty {
                        match &unwrap_refined(bty).kind {
                            TypeKind::Named {
                                name: bname,
                                type_args: bargs,
                                ..
                            } if bname == name => {
                                base_ty = Some(bty.clone());
                                if let Some(ref decl) = struct_decl {
                                    for (tp, ta) in decl.type_params.iter().zip(bargs.iter()) {
                                        subst.entry(tp.clone()).or_insert_with(|| ta.clone());
                                    }
                                }
                            }
                            _ => {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "struct update base in `{name} {{ .. }}` must have type `{name}`, found `{}`",
                                        format_type_expr(bty)
                                    ),
                                    base_expr.span(),
                                );
                            }
                        }
                    }
                }
                let mut field_types = Vec::with_capacity(fields.len());
                for (fname, fexpr) in fields {
                    let field_path = if ctx_universe == Universe::Exec {
                        Self::extract_access_path(fexpr, env)
                    } else {
                        None
                    };
                    let info = self.check_expr(
                        fexpr,
                        env,
                        allowed_effects,
                        ctx_universe,
                        recorded_bindings,
                        fn_meta,
                        smt_facts,
                    );
                    if ctx_universe == Universe::Exec
                        && !self.type_crosses_uniqueness_ty(info.ty.as_ref())
                        && let Some((rid, rname, rpath)) = field_path
                        && let Some(b) = env.get(&rname)
                        && b.mode.uniqueness == Uniqueness::Unique
                        && b.cap_effect.is_none()
                        && !b.grade.is_erased()
                    {
                        if seen_unique_paths
                            .iter()
                            .any(|(prev_id, _, prev_path)| {
                                *prev_id == rid && Self::paths_overlap(prev_path, &rpath)
                            })
                        {
                            let full = Self::format_access_path(&rname, &rpath);
                            self.emit(
                                "E-Mode-UniqueAlias",
                                format!(
                                    "unique binding `{full}` cannot be placed into multiple fields of `{name}`"
                                ),
                                fexpr.span(),
                            );
                        } else {
                            seen_unique_paths.push((rid, rname, rpath));
                        }
                    }
                    let decl_field_ty = struct_decl
                        .as_ref()
                        .and_then(|decl| decl.fields.iter().find(|f| f.name == *fname))
                        .map(|f| &f.ty);
                    if info.mode.uniqueness == Uniqueness::Aliased
                        && !self.type_crosses_uniqueness_ty(decl_field_ty.or(info.ty.as_ref()))
                    {
                        all_fields_unique = false;
                    }
                    if let Some(sf_ty) = decl_field_ty {
                        let value_type = info.value_type();
                        subst = self.infer_type_args(&tp_set, subst, [(sf_ty, value_type.as_ref())]);
                    }
                    field_types.push(info.value_type());
                    if ctx_universe == Universe::Exec {
                        // Constructing a fresh struct moves its non-crossing unique fields
                        // (OxCaml Reference: fresh record consumes `r.field1` instead of aliasing!).
                        let field_use_mode = if info.mode.uniqueness == Uniqueness::Unique {
                            Mode::new(Uniqueness::Unique, info.mode.linearity, info.mode.locality)
                        } else {
                            Mode::new(Uniqueness::Aliased, info.mode.linearity, Locality::Global)
                        };
                        self.apply_path_uniqueness_use(
                            fexpr,
                            decl_field_ty.or(info.ty.as_ref()),
                            field_use_mode,
                            env,
                            fexpr.span(),
                        );
                    }
                    if info.mode.locality == Locality::Local
                        && !self.type_crosses_uniqueness_ty(decl_field_ty.or(info.ty.as_ref()))
                    {
                        joined_locality = Locality::Local;
                    }
                    if info.mode.linearity == Linearity::Once {
                        joined_linearity = Linearity::Once;
                    }
                    if any_cap.is_none() {
                        any_cap = info
                            .cap_effect
                            .clone()
                            .or_else(|| info.contains_cap.clone());
                    }
                    // The declared type of the field states its secrecy.
                    any_secret |= info.is_secret && info.ty.is_none();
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
                if any_cap.is_some() {
                    joined_locality = Locality::Local;
                }
                let result_uniqueness = if all_fields_unique {
                    Uniqueness::Unique
                } else {
                    Uniqueness::Aliased
                };
                let resolved_args =
                    struct_decl.as_ref().map(|d| type_args(&d.type_params, &subst)).unwrap_or_default();
                let result_ty = TypeExpr::named_with_args(name, resolved_args);
                if let Some(base_ty) = &base_ty {
                    let context = format!("update base of struct `{name}`");
                    self.check_subtype(base_ty, &result_ty, env, smt_facts, *span, &context);
                }
                if let Some(decl) = &struct_decl {
                    for ((fname, fexpr), actual) in fields.iter().zip(&field_types) {
                        if let Some(field) = decl.fields.iter().find(|f| f.name == *fname)
                            && let Some(actual) = actual
                        {
                            self.check_expr_satisfies_type(
                                &subst_type(&field.ty, &subst),
                                fexpr,
                                actual,
                                env,
                                smt_facts,
                                fexpr.span(),
                                &format!("field `{fname}` of struct `{name}`"),
                            );
                        }
                    }
                }
                self.record_parts(fields, field_types);
                ExprInfo {
                    ty: Some(result_ty),
                    universe: joined_universe,
                    mode: Mode::new(result_uniqueness, joined_linearity, joined_locality),
                    cap_effect: None,
                    contains_cap: any_cap,
                    tuple_elem_modes: None,
                    is_secret: any_secret,
                }
            }
            Expr::Match {
                scrutinee,
                arms,
                span,
            } => {
                // OxCaml "Matching on tuples" & alias-preserving scrutinee analysis:
                // When matching directly on a tuple literal `match (x, y, z) { (p, q, r) => ... }`,
                // evaluate each element independently WITHOUT collapsing modes or prematurely
                // consuming `x`/`y`/`z` before arm bindings see their per-element modes & alias roots!
                let (scrut_info, scrut_alias, tuple_elem_aliases) =
                    if let Expr::Tuple(elems, _) = scrutinee.as_ref() {
                        let mut elem_tys = Vec::with_capacity(elems.len());
                        let mut elem_modes = Vec::with_capacity(elems.len());
                        let mut elem_aliases = Vec::with_capacity(elems.len());
                        let mut all_known = true;
                        let mut joined_mode =
                            Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global);
                        let mut joined_u = ctx_universe;
                        let mut any_sec = false;
                        for e in elems {
                            let alias = Self::extract_access_path(e, env).filter(|(_, rn, _)| {
                                env.get(rn).is_some_and(|b| {
                                    b.mode.uniqueness == Uniqueness::Unique
                                        && b.mode.linearity == Linearity::Many
                                        && !matches!(b.grade, Grade::One | Grade::Aff)
                                })
                            });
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
                            any_sec |= info.is_secret;
                            if matches!(info.universe, Universe::Obs0) {
                                joined_u = Universe::Obs0;
                            } else if matches!(info.universe, Universe::Prop0)
                                && matches!(joined_u, Universe::Exec)
                            {
                                joined_u = Universe::Prop0;
                            }
                            elem_modes.push(info.mode);
                            elem_aliases.push(alias);
                            match info.ty {
                                Some(t) => elem_tys.push(t),
                                None => all_known = false,
                            }
                        }
                        let sinfo = ExprInfo {
                            ty: if all_known {
                                Some(TypeExpr::tuple(elem_tys))
                            } else {
                                None
                            },
                            universe: joined_u,
                            mode: joined_mode,
                            cap_effect: None,
                            contains_cap: None,
                            tuple_elem_modes: Some(elem_modes),
                            is_secret: any_sec,
                        };
                        (sinfo, None, Some(elem_aliases))
                    } else {
                        let alias = Self::extract_access_path(scrutinee, env).filter(|(_, rn, _)| {
                            env.get(rn).is_some_and(|b| {
                                b.mode.uniqueness == Uniqueness::Unique
                                    && b.mode.linearity == Linearity::Many
                                    && !matches!(b.grade, Grade::One | Grade::Aff)
                            })
                        });
                        let sinfo = self.check_expr(
                            scrutinee,
                            env,
                            allowed_effects,
                            ctx_universe,
                            recorded_bindings,
                            fn_meta,
                            smt_facts,
                        );
                        (sinfo, alias, None)
                    };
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
                let mut joined_mode: Option<Mode> = None;
                let mut any_cap: Option<String> = None;
                let mut any_secret = false;
                let mut arm_envs = Vec::with_capacity(arms.len());
                let mut arm_ty: Option<TypeExpr> = None;
                let mut arm_types = Vec::with_capacity(arms.len());
                let mut match_assigned = BTreeSet::new();
                let saved_resumes: Vec<usize> =
                    self.resume_stack.iter().map(|r| r.resume_count).collect();
                let mut max_resumes = saved_resumes.clone();

                for arm in arms {
                    for (r, &sc) in self.resume_stack.iter_mut().zip(&saved_resumes) {
                        r.resume_count = sc;
                    }
                    if let Some(guard) = &arm.guard {
                        collect_assigned_vars_expr(guard, &mut match_assigned);
                    }
                    collect_assigned_vars_expr(&arm.body, &mut match_assigned);
                    let mut arm_env = env.clone();
                    let mut arm_smt = smt_facts.clone();
                    self.bind_pattern_vars(
                        &arm.pattern,
                        scrut_info.ty.as_ref(),
                        &mut arm_env,
                        scrut_info.is_secret,
                        scrut_info.mode,
                        scrut_info.tuple_elem_modes.as_deref(),
                        scrut_alias.clone(),
                        tuple_elem_aliases.as_deref(),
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
                    for (m, r) in max_resumes.iter_mut().zip(&self.resume_stack) {
                        *m = (*m).max(r.resume_count);
                    }
                    arm_types.push(body_info.ty.clone());
                    if let Some(bty) = body_info.ty {
                        if let Some(ref first_ty) = arm_ty {
                            match subtype::join(first_ty, &bty, &self.variances) {
                                Some(joined) => arm_ty = Some(joined),
                                None => {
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
                    joined_mode = Some(match joined_mode {
                        Some(m) => m.join(body_info.mode),
                        None => body_info.mode,
                    });
                    if any_cap.is_none() {
                        any_cap = body_info
                            .cap_effect
                            .clone()
                            .or_else(|| body_info.contains_cap.clone());
                    }
                    any_secret |= body_info.is_secret;
                    arm_envs.push(arm_env);
                }
                for (r, &mc) in self.resume_stack.iter_mut().zip(&max_resumes) {
                    r.resume_count = mc;
                }
                for v in &match_assigned {
                    smt_facts.invalidate_var(v);
                }

                if !arm_envs.is_empty() {
                    for (k, b) in env.iter_mut() {
                        let max_uses = arm_envs
                            .iter()
                            .filter_map(|ae| ae.get(k).map(|x| x.runtime_uses))
                            .max()
                            .unwrap_or(b.runtime_uses);
                        let min_uses = arm_envs
                            .iter()
                            .filter_map(|ae| ae.get(k).map(|x| x.min_runtime_uses))
                            .min()
                            .unwrap_or(b.min_runtime_uses);
                        b.runtime_uses = b.runtime_uses.max(max_uses);
                        b.min_runtime_uses = min_uses;
                        let all_consumed = arm_envs
                            .iter()
                            .all(|ae| ae.get(k).is_some_and(|x| x.is_consumed));
                        b.is_consumed = all_consumed;
                        let any_arm_secret = arm_envs
                            .iter()
                            .any(|ae| ae.get(k).is_some_and(|x| x.is_secret));
                        b.is_secret = b.is_secret || any_arm_secret;
                        // OxCaml dual uniqueness join across arms (MAY-consume / MAY-alias):
                        let mut merged_uniq: Option<UniquenessState> = None;
                        for ae in &arm_envs {
                            if let Some(ab) = ae.get(k)
                                && ab.id == b.id
                            {
                                merged_uniq = Some(match merged_uniq {
                                    Some(prev) => prev.join(&ab.uniqueness_state),
                                    None => ab.uniqueness_state.clone(),
                                });
                            }
                        }
                        if let Some(u) = merged_uniq {
                            b.uniqueness_state = u;
                        }
                    }
                }

                self.record_parts(arms, arm_types);

                ExprInfo {
                    ty: arm_ty,
                    universe: joined_universe,
                    mode: joined_mode.unwrap_or_else(Mode::global_shared),
                    cap_effect: None,
                    contains_cap: any_cap,
                    tuple_elem_modes: None,
                    is_secret: any_secret,
                }
            }
            Expr::Region { name, body, span } => {
                self.region_freeze_stack.push(Vec::new());
                self.region_name_stack.push(name.clone());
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
                self.region_name_stack.pop();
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
                    contains_cap: None,
                    tuple_elem_modes: info.tuple_elem_modes,
                    is_secret: info.is_secret,
                }
            }
            Expr::Provide {
                cap_name,
                effect_name,
                clauses,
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
                // Effekt / Blaze (POPL 2026) Capability Secrecy: a `provide`-scoped capability
                // `Cap<E>` is strictly second-class (`Locality::Local`) and cannot escape its handler!
                let cap_mode = Mode::new(Uniqueness::Aliased, Linearity::Many, Locality::Local);
                let cap_ty = TypeExpr {
                    grade: Grade::Omega,
                    mode: cap_mode,
                    is_secret: false,
                    kind: TypeKind::Cap(effect_name.clone()),
                };
                let cap_binding = Binding {
                    id: self.fresh_id(),
                    name: cap_name.clone(),
                    mutable: false,
                    ty: Some(cap_ty),
                    grade: Grade::Omega,
                    mode: cap_mode,
                    universe: Universe::Exec,
                    cap_effect: Some(effect_name.clone()),
                    has_lexical_defer: false,
                    frozen_by_region: 0,
                    runtime_uses: 0,
                    min_runtime_uses: 0,
                    is_consumed: false,
                    is_secret: false,
                    declared_secret: false,
                    uniqueness_state: UniquenessState::Aliased(Span::default()),
                    alias_root: None,
                };
                fn_meta
                    .bindings
                    .insert(cap_name.clone(), cap_binding.clone());
                let eff_cfl = self
                    .effects
                    .get(effect_name)
                    .map(|l| l.cfl)
                    .unwrap_or(ControlFlowLinearity::LinearOneShot);
                let is_abortive_provide = eff_cfl == ControlFlowLinearity::AbortiveOneShot;
                let is_multishot_with_clauses =
                    eff_cfl == ControlFlowLinearity::Multishot && !clauses.is_empty();

                // A1 + R5-3: Pre-scan ALL handler clauses AND `body` for mutated variables BEFORE
                // checking `body`, so neither `body` nor handler clauses can inherit stale or
                // post-`body` `SmtFactEnv` facts (blocks ex-falso in both directions!).
                let mut pre_mutated = BTreeSet::new();
                for clause in clauses {
                    let param_names: BTreeSet<&str> =
                        clause.params.iter().map(|p| p.name.as_str()).collect();
                    for v in collect_assigned_vars_block(&clause.body) {
                        if !param_names.contains(v.as_str()) {
                            pre_mutated.insert(v);
                        }
                    }
                }
                let body_mutated = collect_assigned_vars_block(body);
                for v in &pre_mutated {
                    smt_facts.invalidate_var(v);
                }
                let mut pre_body_smt = smt_facts.clone();
                for v in &body_mutated {
                    pre_body_smt.invalidate_var(v);
                }
                if !pre_mutated.is_empty() {
                    self.handler_mutated_stack.push(pre_mutated.clone());
                }
                if is_abortive_provide {
                    self.abort_provide_stack
                        .push((effect_name.clone(), BTreeSet::new()));
                }
                if is_multishot_with_clauses {
                    let outer_ids: BTreeSet<u64> = env.values().map(|b| b.id).collect();
                    self.multishot_outer_ids_stack.push(outer_ids);
                }
                let prev = env.insert(cap_name.clone(), cap_binding);
                let mut info = self.check_block(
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
                if is_multishot_with_clauses {
                    self.multishot_outer_ids_stack.pop();
                }
                if !pre_mutated.is_empty() {
                    self.handler_mutated_stack.pop();
                    for v in &pre_mutated {
                        smt_facts.invalidate_var(v);
                    }
                }
                match prev {
                    Some(old) => {
                        env.insert(cap_name.clone(), old);
                    }
                    None => {
                        env.remove(cap_name);
                    }
                }
                // Enforce Effekt / Blaze capability secrecy: `cap_name` (or any container/closure
                // holding it) cannot escape its enclosing `provide` scope!
                if let Some(esc_eff) = info
                    .cap_effect
                    .clone()
                    .or_else(|| info.contains_cap.clone())
                    && esc_eff == *effect_name
                {
                    self.emit(
                        "E-Cap-Escape",
                        format!(
                            "lexical capability `{cap_name}` (Cap<{effect_name}>) cannot escape its `provide {effect_name}` scope"
                        ),
                        *span,
                    );
                    info.cap_effect = None;
                    info.contains_cap = None;
                    info.mode.locality = Locality::Global;
                }
                if !clauses.is_empty() {
                    let effect_decl = self.effect_decls.get(effect_name).cloned();
                    let mut seen_ops = BTreeSet::new();
                    for clause in clauses {
                        if !seen_ops.insert(clause.name.clone()) {
                            self.emit(
                                "E-Effect-DuplicateOp",
                                format!(
                                    "duplicate handler clause `op {}` in `provide {effect_name}`",
                                    clause.name
                                ),
                                clause.span,
                            );
                        }
                        let op_decl = effect_decl
                            .as_ref()
                            .and_then(|ed| ed.ops.iter().find(|o| o.name == clause.name));
                        if effect_decl.is_some() && op_decl.is_none() {
                            self.emit(
                                "E-Effect-UnknownOp",
                                format!(
                                    "effect `{effect_name}` has no operation `{}`",
                                    clause.name
                                ),
                                clause.span,
                            );
                        }
                        if let Some(opd) = op_decl {
                            if clause.params.len() != opd.params.len() {
                                self.emit(
                                    "E-Arity-Mismatch",
                                    format!(
                                        "handler clause `op {}` for `{effect_name}` expects {} param(s), got {}",
                                        clause.name,
                                        opd.params.len(),
                                        clause.params.len()
                                    ),
                                    clause.span,
                                );
                            } else {
                                self.check_clause_params(opd, clause, env, &pre_body_smt);
                            }
                            if let Some(ref ann_ret) = clause.ret_ty {
                                let op_ret = clause_view(&opd.ret_ty, opd, clause);
                                let matches_op = if eff_cfl == ControlFlowLinearity::LinearOneShot {
                                    // `resume` takes this type and `perform` returns it.
                                    let bound = |n: &str| {
                                        env.contains_key(n) || clause.params.iter().any(|p| p.name == n)
                                    };
                                    self.subtype_errors(&op_ret, ann_ret, &bound, &pre_body_smt).is_empty()
                                        && self
                                            .subtype_errors(ann_ret, &op_ret, &bound, &pre_body_smt)
                                            .is_empty()
                                } else {
                                    self.types_compatible(&op_ret, ann_ret)
                                };
                                let matches_prov = info
                                    .ty
                                    .as_ref()
                                    .is_some_and(|pt| self.types_compatible(pt, ann_ret));
                                let ok = match eff_cfl {
                                    ControlFlowLinearity::LinearOneShot => matches_op,
                                    ControlFlowLinearity::AbortiveOneShot => {
                                        matches_prov || info.ty.is_none()
                                    }
                                    ControlFlowLinearity::Multishot => matches_op || matches_prov,
                                };
                                if !ok {
                                    self.emit(
                                        "E-Type-Mismatch",
                                        format!(
                                            "handler clause `op {}` return annotation `{}` does not match effect/handler type",
                                            clause.name,
                                            format_type_expr(ann_ret)
                                        ),
                                        clause.span,
                                    );
                                }
                            }
                        }

                        // A2 + R5-6: Enforce Lorenzen closure-capture linearity/uniqueness on handler clauses!
                        // `LinearOneShot` and `Multishot` clauses can execute 0, 1, or N times -> `Mode::global_shared()` (`many`).
                        // `AbortiveOneShot` clauses execute 0 or 1 times -> cannot capture `once`/`1`/`Rel`, `unique`, or `local`.
                        let mut clause_bound: BTreeSet<String> =
                            clause.params.iter().map(|p| p.name.clone()).collect();
                        let mut clause_free = BTreeSet::new();
                        collect_free_vars_block(&clause.body, &mut clause_bound, &mut clause_free);
                        let mut captured_owned: Vec<(String, Grade, Mode)> = Vec::new();
                        for fv in &clause_free {
                            if let Some(b) = env.get(fv)
                                && b.cap_effect.is_none()
                                && !b.grade.is_erased()
                            {
                                captured_owned.push((b.name.clone(), b.grade, b.mode));
                            }
                        }
                        if eff_cfl == ControlFlowLinearity::AbortiveOneShot {
                            for (cname, cgrade, cmode) in &captured_owned {
                                if cmode.linearity == Linearity::Once
                                    || matches!(cgrade, Grade::One | Grade::Rel)
                                {
                                    self.emit(
                                        "E-Mode-Capture",
                                        format!(
                                            "cannot capture linear/once binding `{cname}` (grade {cgrade}, mode {cmode}) inside `AbortiveOneShot` handler clause `op {}` (may execute 0 times)",
                                            clause.name
                                        ),
                                        clause.span,
                                    );
                                }
                                if cmode.uniqueness == Uniqueness::Unique {
                                    self.emit(
                                        "E-Mode-Capture",
                                        format!(
                                            "cannot capture `unique` binding `{cname}` (mode {cmode}) inside `AbortiveOneShot` handler clause `op {}` (`provide` body may already have moved or mutated it)",
                                            clause.name
                                        ),
                                        clause.span,
                                    );
                                }
                                if cmode.locality == Locality::Local {
                                    self.emit(
                                        "E-Mode-Capture",
                                        format!(
                                            "cannot capture `local` binding `{cname}` inside `AbortiveOneShot` handler clause `op {}`",
                                            clause.name
                                        ),
                                        clause.span,
                                    );
                                }
                            }
                        } else {
                            let captured_refs: Vec<(&str, Grade, Mode)> = captured_owned
                                .iter()
                                .map(|(n, g, m)| (n.as_str(), *g, *m))
                                .collect();
                            if let Err(err) =
                                check_closure_capture(Mode::global_shared(), &captured_refs)
                            {
                                self.emit("E-Mode-Capture", err.to_string(), clause.span);
                            }
                        }

                        // F°_eff Control-Flow Linearity (POPL 2024): a `LinearOneShot` handler clause
                        // guarantees exact-once resumption to its caller, so it cannot perform an
                        // unhandled `AbortiveOneShot` or `Multishot` effect that would abort or
                        // duplicate live `1 once` handles across `perform`.
                        if eff_cfl == ControlFlowLinearity::LinearOneShot {
                            let clause_effects =
                                self.collect_expr_effects(&Expr::Block(clause.body.clone()), env);
                            for ceff in &clause_effects {
                                if ceff.cfl != ControlFlowLinearity::LinearOneShot {
                                    self.emit(
                                        "E-CFL-Violation",
                                        format!(
                                            "`LinearOneShot` handler clause `op {}` for `{effect_name}` cannot perform unhandled `{}` effect `{}` (would violate exact-once resumption)",
                                            clause.name, ceff.cfl, ceff.name
                                        ),
                                        clause.span,
                                    );
                                }
                            }
                        }

                        let mut clause_env = env.clone();
                        let mut clause_smt = pre_body_smt.clone();
                        for cp in &clause.params {
                            self.check_type_expr(&cp.ty, &clause_env, cp.span);
                            let p_secret = cp.is_secret || subtype::hides(&cp.ty);
                            let p_mode = Mode::new(
                                cp.mode.uniqueness,
                                cp.mode.linearity,
                                Self::effective_param_locality(&cp.ty),
                            );
                            clause_env.insert(
                                cp.name.clone(),
                                Binding {
                                    id: self.fresh_id(),
                                    name: cp.name.clone(),
                                    mutable: false,
                                    ty: Some(cp.ty.clone()),
                                    grade: cp.grade,
                                    mode: p_mode,
                                    universe: if cp.ty.is_view() {
                                        Universe::Obs0
                                    } else {
                                        Universe::Exec
                                    },
                                    cap_effect: cp.ty.cap_effect_name().map(str::to_string),
                                    has_lexical_defer: false,
                                    frozen_by_region: 0,
                                    runtime_uses: 0,
                                    min_runtime_uses: 0,
                                    is_consumed: false,
                                    is_secret: p_secret,
                                    declared_secret: p_secret,
                                    uniqueness_state: UniquenessState::initial(p_mode),
                                    alias_root: None,
                                },
                            );
                        }
                        // `resume(v)` must satisfy the op's result type, stated here in terms of
                        // this clause's own parameter names.
                        let op_ret_ty = op_decl
                            .map(|o| clause_view(&o.ret_ty, o, clause))
                            .or_else(|| clause.ret_ty.clone())
                            .unwrap_or_else(TypeExpr::unit);
                        let expected_clause_ret = match eff_cfl {
                            ControlFlowLinearity::LinearOneShot => Some(op_ret_ty.clone()),
                            ControlFlowLinearity::AbortiveOneShot => {
                                info.ty.clone().or_else(|| clause.ret_ty.clone())
                            }
                            ControlFlowLinearity::Multishot => info.ty.clone(),
                        };
                        self.resume_stack.push(ResumeContext {
                            effect_name: effect_name.clone(),
                            cfl: eff_cfl,
                            op_ret_ty,
                            provide_ret_ty: info.ty.clone(),
                            resume_count: 0,
                            entry_loop_depth: self.loop_scope_stack.len(),
                        });
                        self.no_overflow_proof_blocked += 1;
                        let clause_info = self.check_block(
                            &clause.body,
                            &mut clause_env,
                            allowed_effects,
                            ctx_universe,
                            Locality::Global,
                            expected_clause_ret.as_ref(),
                            recorded_bindings,
                            fn_meta,
                            &mut clause_smt,
                            &format!("handler {effect_name}.{}", clause.name),
                        );
                        self.no_overflow_proof_blocked -= 1;
                        self.resume_stack.pop();
                        if eff_cfl == ControlFlowLinearity::AbortiveOneShot
                            && info.ty.is_none()
                            && clause_info.ty.is_some()
                        {
                            info.ty = clause_info.ty.clone();
                        }
                        info.is_secret |= clause_info.is_secret;
                        // Invalidate SMT facts for any captured variable mutated by this handler clause
                        for mutated in collect_assigned_vars_block(&clause.body) {
                            smt_facts.invalidate_var(&mutated);
                        }
                    }
                }
                if is_abortive_provide
                    && let Some((_eff, abort_consumed)) = self.abort_provide_stack.pop()
                {
                    for b_name in abort_consumed {
                        if let Some(b) = env.get_mut(&b_name) {
                            let single_use = b.mode.linearity == Linearity::Once
                                || matches!(b.grade, Grade::One | Grade::Aff);
                            if single_use {
                                if !b.is_consumed {
                                    self.emit(
                                        "E-CFL-Violation",
                                        format!(
                                            "linear/once binding `{b_name}` is consumed by `defer` when local `provide {effect_name}` catches an abort, but left unconsumed on normal exit (consuming `{b_name}` after `provide` would double-consume on abort)"
                                        ),
                                        *span,
                                    );
                                }
                                b.is_consumed = true;
                                b.runtime_uses += 1;
                                b.min_runtime_uses += 1;
                            }
                        }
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
                // A1: Any handler clause may mutate captured outer variables when invoked via `perform`.
                self.invalidate_handler_mutated(smt_facts);
                let eff_name = env.get(cap).and_then(|b| b.cap_effect.clone());
                let mut op_ret_ty: Option<TypeExpr> = None;
                match eff_name {
                    Some(eff) => {
                        fn_meta.performed_effects.insert(eff.clone());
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
                            let names: Vec<String> =
                                op_decl.params.iter().map(|p| p.name.clone()).collect();
                            op_ret_ty = Some(instantiate_type(
                                &op_decl.ret_ty,
                                &stable_args(&names, args, env),
                                TypePosition::Result,
                            ));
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
                                let call_args = call_site_args(&names, args, smt_facts);
                                let mut call_facts = Cow::Borrowed(&*smt_facts);
                                for ((p, arg_expr), ai) in op_decl
                                    .params
                                    .iter()
                                    .zip(args.iter())
                                    .zip(arg_infos.iter())
                                {
                                    let param_ty =
                                        instantiate_type(&p.ty, &call_args, TypePosition::Expected);
                                    if let Some(ref aty) = ai.ty {
                                        self.check_expr_satisfies_type(
                                            &param_ty,
                                            arg_expr,
                                            aty,
                                            env,
                                            &call_facts,
                                            *span,
                                            &format!("effect op `{eff}.{op}` parameter `{}`", p.name),
                                        );
                                    }
                                    record_opaque_arg(
                                        &p.name,
                                        &call_args,
                                        [Some(&param_ty), ai.ty.as_ref()],
                                        &mut call_facts,
                                    );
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
                                // Record any currently-deferred linear/once bindings into the innermost
                                // enclosing local `provide` frame handling this abortive effect.
                                if let Some((_, frame)) = self
                                    .abort_provide_stack
                                    .iter_mut()
                                    .rev()
                                    .find(|(e, _)| *e == eff)
                                {
                                    for b in env.values() {
                                        if b.has_lexical_defer && !b.is_consumed {
                                            frame.insert(b.name.clone());
                                        }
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
                    contains_cap: None,
                    tuple_elem_modes: None,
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

                let mut captured_cap: Option<String> = None;
                let mut captured_owned: Vec<(String, Grade, Mode, Option<TypeExpr>)> = Vec::new();
                for v in &free_vars {
                    if let Some(b) = env.get(v) {
                        if let Some(ref eff) = b.cap_effect {
                            if mode.locality == Locality::Global {
                                self.emit(
                                    "E-Cap-Escape",
                                    format!(
                                        "cannot capture lexical capability `{}` (Cap<{eff}>) inside a `global` closure (mark closure `local` to keep it inside `provide`)",
                                        b.name
                                    ),
                                    *span,
                                );
                            }
                            if captured_cap.is_none() {
                                captured_cap = Some(eff.clone());
                            }
                        } else if !b.is_consumed {
                            let eff_u = match b.uniqueness_state.any_non_fresh() {
                                None if b.mode.uniqueness == Uniqueness::Unique => {
                                    Uniqueness::Unique
                                }
                                _ => Uniqueness::Aliased,
                            };
                            let live_mode =
                                Mode::new(eff_u, b.mode.linearity, b.mode.locality);
                            captured_owned.push((b.name.clone(), b.grade, live_mode, b.ty.clone()));
                        }
                    }
                }
                let captured_refs: Vec<(&str, Grade, Mode)> = captured_owned
                    .iter()
                    .map(|(n, g, m, _)| (n.as_str(), *g, *m))
                    .collect();

                // Gap 1: hardened skew-semiring closure capture (`many` rejects once, unique, AND non-omega grades!)
                if let Err(err) = check_closure_capture(*mode, &captured_refs) {
                    self.emit("E-Mode-Capture", err.to_string(), *span);
                }

                // R6-1: Invalidate any outer mutable variable written inside the closure so enclosing
                // `smt_facts` cannot retain stale equalities (closing SMT ex-falso via closures/streams).
                let mut closure_mutated = BTreeSet::new();
                collect_assigned_vars_expr(body, &mut closure_mutated);
                for p in params {
                    closure_mutated.remove(&p.name);
                }
                for v in &closure_mutated {
                    smt_facts.invalidate_var(v);
                }

                // Check body BEFORE marking captured `once`/`1`/`unique` handles consumed in outer `env`
                // so a valid `once` closure using its captured handle once does not false-positive.
                let mut body_env = env.clone();
                let mut body_smt = smt_facts.clone();
                for p in params {
                    let p_secret = p.is_secret || subtype::hides(&p.ty);
                    let p_mode = Mode::new(
                        p.mode.uniqueness,
                        p.mode.linearity,
                        Self::effective_param_locality(&p.ty),
                    );
                    body_env.insert(
                        p.name.clone(),
                        Binding {
                            id: self.fresh_id(),
                            name: p.name.clone(),
                            mutable: false,
                            ty: Some(p.ty.clone()),
                            grade: p.grade,
                            mode: p_mode,
                            universe: if p.ty.is_view() {
                                Universe::Obs0
                            } else {
                                Universe::Exec
                            },
                            cap_effect: p.ty.cap_effect_name().map(str::to_string),
                            has_lexical_defer: false,
                            frozen_by_region: 0,
                            runtime_uses: 0,
                            min_runtime_uses: 0,
                            is_consumed: false,
                            is_secret: p_secret,
                            declared_secret: p_secret,
                            uniqueness_state: UniquenessState::initial(p_mode),
                            alias_root: None,
                        },
                    );
                }
                self.expected_lazy_linearity.push(Linearity::Many);
                let outer_effects = std::mem::take(&mut fn_meta.performed_effects);
                let body_info = self.check_expr(
                    body,
                    &mut body_env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    &mut body_smt,
                );
                // Effects performed through a capability are tracked by capturing it.
                let io = fn_meta.performed_effects.get("IO").cloned();
                fn_meta.performed_effects.extend(outer_effects);
                self.expected_lazy_linearity.pop();

                // Mark captured single-use AND `unique` bindings as consumed in outer `env`
                for (n, _, m, ty_opt) in &captured_owned {
                    if let Some(b) = env.get_mut(n) {
                        if b.mode.linearity == Linearity::Once
                            || matches!(b.grade, Grade::One | Grade::Aff)
                        {
                            b.runtime_uses += 1;
                            b.min_runtime_uses += 1;
                            b.is_consumed = true;
                        }
                        if m.uniqueness == Uniqueness::Unique
                            && !Self::type_crosses_uniqueness(ty_opt.as_ref())
                        {
                            // A `once` closure moving a `unique` binding consumes it in the outer scope.
                            if mode.linearity == Linearity::Once {
                                b.uniqueness_state = UniquenessState::Consumed(*span);
                            }
                        }
                    }
                }

                if ctx_universe == Universe::Exec
                    && let Err(err) =
                        check_universe_flow(body_info.universe, Universe::Exec, "closure body")
                {
                    self.emit("E-Obs0-Isolation", err.to_string(), *span);
                }
                let eff_closure_mode = if captured_cap.is_some() {
                    Mode::new(mode.uniqueness, mode.linearity, Locality::Local)
                } else {
                    *mode
                };
                let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                let param_tys: Vec<TypeExpr> = params.iter().map(|p| p.ty.clone()).collect();
                let mut body_ty = body_info.ty.unwrap_or_else(TypeExpr::unit);
                body_ty.is_secret |= body_info.is_secret;
                let (fn_params, fn_ret) = hide_param_names(&names, &param_tys, &body_ty);
                let closure_ty = TypeExpr {
                    grade: Grade::Omega,
                    mode: eff_closure_mode,
                    is_secret: false,
                    kind: TypeKind::Fn {
                        closure_mode: eff_closure_mode,
                        params: fn_params,
                        ret: Box::new(fn_ret),
                        effects: io.into_iter().collect(),
                    },
                };
                ExprInfo {
                    ty: Some(closure_ty),
                    universe: Universe::Exec,
                    mode: eff_closure_mode,
                    cap_effect: None,
                    contains_cap: captured_cap.or(body_info.contains_cap),
                    tuple_elem_modes: None,
                    is_secret: false,
                }
            }
            Expr::Thunk { body, span } => {
                // CBPV Fire Triangle & Obs_0 isolation parity with `Expr::Lazy`
                if matches!(ctx_universe, Universe::Prop0 | Universe::Obs0) {
                    let (tk, _, has_te, _) = classify_for_prop0(body, env, &self.effectful_fns);
                    if matches!(tk, TermKind::EffectfulComp)
                        || has_te
                        || expr_calls_impure_io(body, &self.impure_io_fns)
                    {
                        if ctx_universe == Universe::Obs0 {
                            self.emit(
                                "E-Obs0-Isolation",
                                "effectful `thunk { ... }` is forbidden inside Grade-0 `Obs_0` observational context",
                                *span,
                            );
                        } else {
                            self.emit(
                                "E-FireTriangle",
                                "effectful `thunk { ... }` is forbidden inside `Prop_0` specification/proof context",
                                *span,
                            );
                        }
                    }
                }
                // Invalidate outer mutable variables written inside `thunk { ... }`
                let mut thunk_mutated = BTreeSet::new();
                collect_assigned_vars_expr(body, &mut thunk_mutated);
                for v in &thunk_mutated {
                    smt_facts.invalidate_var(v);
                }
                // Capture mode, locality, and Cap<E> secrecy checks
                let mut bound = BTreeSet::new();
                let mut free_vars = BTreeSet::new();
                collect_free_vars(body, &mut bound, &mut free_vars);
                let mut joined_locality = Locality::Global;
                let mut captured_cap: Option<String> = None;
                let mut captured_owned: Vec<(String, Grade, Mode, Option<TypeExpr>)> = Vec::new();
                for v in &free_vars {
                    if let Some(b) = env.get(v) {
                        if b.mode.locality == Locality::Local {
                            joined_locality = Locality::Local;
                        }
                        if let Some(ref eff) = b.cap_effect {
                            joined_locality = Locality::Local;
                            if captured_cap.is_none() {
                                captured_cap = Some(eff.clone());
                            }
                        } else if !b.is_consumed {
                            let eff_u = match b.uniqueness_state.any_non_fresh() {
                                None if b.mode.uniqueness == Uniqueness::Unique => {
                                    Uniqueness::Unique
                                }
                                _ => Uniqueness::Aliased,
                            };
                            let live_mode =
                                Mode::new(eff_u, b.mode.linearity, b.mode.locality);
                            captured_owned.push((b.name.clone(), b.grade, live_mode, b.ty.clone()));
                        }
                    }
                }
                let target_linearity = self
                    .expected_lazy_linearity
                    .last()
                    .copied()
                    .unwrap_or(Linearity::Many);
                if target_linearity == Linearity::Many {
                    let captured_refs: Vec<(&str, Grade, Mode)> = captured_owned
                        .iter()
                        .map(|(n, g, m, _)| (n.as_str(), *g, *m))
                        .collect();
                    let thunk_capture_mode =
                        Mode::new(Uniqueness::Aliased, Linearity::Many, joined_locality);
                    if let Err(err) = check_closure_capture(thunk_capture_mode, &captured_refs) {
                        self.emit("E-Mode-Capture", err.to_string(), *span);
                    }
                }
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
                if info.mode.locality == Locality::Local {
                    joined_locality = Locality::Local;
                }
                if target_linearity == Linearity::Once {
                    for (n, _, m, ty_opt) in &captured_owned {
                        if let Some(b) = env.get_mut(n) {
                            if b.mode.linearity == Linearity::Once
                                || matches!(b.grade, Grade::One | Grade::Aff)
                            {
                                b.runtime_uses += 1;
                                b.min_runtime_uses += 1;
                                b.is_consumed = true;
                            }
                            if m.uniqueness == Uniqueness::Unique
                                && !Self::type_crosses_uniqueness(ty_opt.as_ref())
                            {
                                b.uniqueness_state = UniquenessState::Consumed(*span);
                            }
                        }
                    }
                }
                ExprInfo {
                    ty: info.ty,
                    universe: info.universe,
                    mode: Mode::new(Uniqueness::Aliased, target_linearity, joined_locality),
                    cap_effect: None,
                    contains_cap: captured_cap.or(info.contains_cap),
                    tuple_elem_modes: None,
                    is_secret: info.is_secret,
                }
            }
            Expr::Lazy { body, span } => {
                // Fire Triangle & Obs_0 isolation: effectful `lazy { ... }` is forbidden in `Prop_0` and `Obs_0`.
                if matches!(ctx_universe, Universe::Prop0 | Universe::Obs0) {
                    let (tk, _, has_te, _) = classify_for_prop0(body, env, &self.effectful_fns);
                    if matches!(tk, TermKind::EffectfulComp)
                        || has_te
                        || expr_calls_impure_io(body, &self.impure_io_fns)
                    {
                        if ctx_universe == Universe::Obs0 {
                            self.emit(
                                "E-Obs0-Isolation",
                                "effectful `lazy { ... }` thunk is forbidden inside Grade-0 `Obs_0` observational context",
                                *span,
                            );
                        } else {
                            self.emit(
                                "E-FireTriangle",
                                "effectful `lazy { ... }` thunk is forbidden inside `Prop_0` specification/proof context",
                                *span,
                            );
                        }
                    }
                }

                // R6-1: Invalidate any outer mutable variable written inside `lazy { ... }` so
                // `smt_facts` cannot retain stale equalities after `force(t)` (closing SMT ex-falso).
                let mut lazy_mutated = BTreeSet::new();
                collect_assigned_vars_expr(body, &mut lazy_mutated);
                for v in &lazy_mutated {
                    smt_facts.invalidate_var(v);
                }

                // R6-2 & R6-3: Collect free variables, compute captured locality & Cap<E> secrecy,
                // enforce capture mode directly inside `Expr::Lazy`, check `body` BEFORE consuming
                // captured `once`/`1`/`unique` handles.
                let mut bound = BTreeSet::new();
                let mut free_vars = BTreeSet::new();
                collect_free_vars(body, &mut bound, &mut free_vars);
                let mut joined_locality = Locality::Global;
                let mut captured_cap: Option<String> = None;
                let mut captured_owned: Vec<(String, Grade, Mode, Option<TypeExpr>)> = Vec::new();
                for v in &free_vars {
                    if let Some(b) = env.get(v) {
                        if b.mode.locality == Locality::Local {
                            joined_locality = Locality::Local;
                        }
                        if let Some(ref eff) = b.cap_effect {
                            joined_locality = Locality::Local;
                            if captured_cap.is_none() {
                                captured_cap = Some(eff.clone());
                            }
                        } else if !b.is_consumed {
                            let eff_u = match b.uniqueness_state.any_non_fresh() {
                                None if b.mode.uniqueness == Uniqueness::Unique => {
                                    Uniqueness::Unique
                                }
                                _ => Uniqueness::Aliased,
                            };
                            let live_mode =
                                Mode::new(eff_u, b.mode.linearity, b.mode.locality);
                            captured_owned.push((b.name.clone(), b.grade, live_mode, b.ty.clone()));
                        }
                    }
                }
                let target_linearity = self
                    .expected_lazy_linearity
                    .last()
                    .copied()
                    .unwrap_or(Linearity::Many);
                if target_linearity == Linearity::Many {
                    let captured_refs: Vec<(&str, Grade, Mode)> = captured_owned
                        .iter()
                        .map(|(n, g, m, _)| (n.as_str(), *g, *m))
                        .collect();
                    let lazy_capture_mode =
                        Mode::new(Uniqueness::Aliased, Linearity::Many, joined_locality);
                    if let Err(err) = check_closure_capture(lazy_capture_mode, &captured_refs) {
                        self.emit("E-Mode-Capture", err.to_string(), *span);
                    }
                }

                let mut lazy_env = env.clone();
                let mut lazy_smt = smt_facts.clone();
                self.expected_lazy_linearity.push(Linearity::Many);
                let info = self.check_expr(
                    body,
                    &mut lazy_env,
                    allowed_effects,
                    ctx_universe,
                    recorded_bindings,
                    fn_meta,
                    &mut lazy_smt,
                );
                self.expected_lazy_linearity.pop();

                if info.mode.locality == Locality::Local {
                    joined_locality = Locality::Local;
                }

                // Consume captured linear/once/unique handles in outer `env` AFTER checking `body`
                if target_linearity == Linearity::Once {
                    for (n, _, m, ty_opt) in &captured_owned {
                        if let Some(b) = env.get_mut(n) {
                            if b.mode.linearity == Linearity::Once
                                || matches!(b.grade, Grade::One | Grade::Aff)
                            {
                                b.runtime_uses += 1;
                                b.min_runtime_uses += 1;
                                b.is_consumed = true;
                            }
                            if m.uniqueness == Uniqueness::Unique
                                && !Self::type_crosses_uniqueness(ty_opt.as_ref())
                            {
                                b.uniqueness_state = UniquenessState::Consumed(*span);
                            }
                        }
                    }
                }

                if ctx_universe == Universe::Exec
                    && let Err(err) =
                        check_universe_flow(info.universe, Universe::Exec, "lazy thunk body")
                {
                    self.emit("E-Obs0-Isolation", err.to_string(), *span);
                }
                let lazy_mode = Mode::new(Uniqueness::Aliased, target_linearity, joined_locality);
                let inner_ty = info.ty.unwrap_or_else(TypeExpr::unit);
                let inner_ty = subtype::with_secrecy(&inner_ty, info.is_secret);
                ExprInfo {
                    ty: Some(TypeExpr {
                        grade: Grade::Omega,
                        mode: lazy_mode,
                        is_secret: false,
                        kind: TypeKind::Lazy(Box::new(inner_ty)),
                    }),
                    universe: if ctx_universe == Universe::Obs0 {
                        Universe::Obs0
                    } else {
                        info.universe
                    },
                    mode: lazy_mode,
                    cap_effect: None,
                    contains_cap: captured_cap.or(info.contains_cap),
                    tuple_elem_modes: None,
                    is_secret: false,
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
                    contains_cap: None,
                    tuple_elem_modes: None,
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
                    contains_cap: None,
                    tuple_elem_modes: None,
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
                    contains_cap: None,
                    tuple_elem_modes: None,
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
        // A guarded arm may decline any value, so it covers nothing.
        let unguarded: Vec<&Pattern> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .map(|a| &a.pattern)
            .collect();
        let decls = super::exhaustive::Decls {
            enums: &self.enums,
            structs: &self.structs,
        };
        if let Some(case) = decls.missing_case(&unguarded) {
            self.emit(
                "E-Match-NonExhaustive",
                format!("non-exhaustive `match`: `{case}` is not covered"),
                span,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_call(
        &mut self,
        callee: &str,
        args: &[Expr],
        arg_infos: &[ExprInfo],
        env: &mut BTreeMap<String, Binding>,
        allowed_effects: &BTreeSet<String>,
        ctx_universe: Universe,
        fn_meta: &mut FnZoomMeta,
        smt_facts: &mut SmtFactEnv,
        out_contains_cap: &mut Option<String>,
        span: Span,
    ) -> (Option<TypeExpr>, Mode) {
        // 1. Built-in function table (list new names in `binders::BUILTIN_FNS`)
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
                let len_expr = args.first().and_then(|len| {
                    let len = self.resolve_lengths(len, env);
                    let varies = |n: &String| env.get(n).is_some_and(|b| b.mutable);
                    if !expr_free_var_names(&len).iter().any(varies) {
                        return Some(len);
                    }
                    // The type outlives the call, so it can keep only the value a mutable variable
                    // is known to have.
                    let Expr::Var(name, span) = len else { return None };
                    let value = smt_facts.var_init.get(&name)?;
                    value.coeffs.is_empty().then_some(Expr::Int(value.constant, span))
                });
                return (
                    Some(array_type_with_len(elem_ty, len_expr)),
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
            "ct_eq" => {
                if let [a, b] = arg_infos {
                    if let (Some(a), Some(b)) = (&a.ty, &b.ty)
                        && let Err(reason) = ct_comparable(a, b)
                    {
                        self.emit("E-Type-Mismatch", format!("builtin `ct_eq` {reason}"), span);
                    }
                } else {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `ct_eq` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                }
                return (Some(TypeExpr::bool_ty()), Mode::global_shared());
            }
            "declassify_ct" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `declassify_ct` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                }
                let ret_ty = arg_infos.first().and_then(|a| a.ty.as_ref()).map(declassified);
                return (ret_ty, Mode::global_shared());
            }
            "resume" => {
                let Some(rctx) = self.resume_stack.last_mut() else {
                    self.emit(
                        "E-Effect-ResumeOutsideHandler",
                        "`resume(...)` is only allowed inside a `provide ... with { op ... }` handler clause",
                        span,
                    );
                    return (None, Mode::global_shared());
                };
                let eff_name = rctx.effect_name.clone();
                let cfl = rctx.cfl;
                let op_ret_ty = rctx.op_ret_ty.clone();
                let provide_ret_ty = rctx.provide_ret_ty.clone();
                let entry_loop_depth = rctx.entry_loop_depth;
                rctx.resume_count += 1;
                let count_after = rctx.resume_count;

                if cfl == ControlFlowLinearity::AbortiveOneShot {
                    self.emit(
                        "E-CFL-Violation",
                        format!(
                            "cannot call `resume(...)` inside an `AbortiveOneShot` handler clause for `{eff_name}`"
                        ),
                        span,
                    );
                    return (provide_ret_ty, Mode::global_shared());
                }
                if cfl == ControlFlowLinearity::LinearOneShot {
                    if self.loop_scope_stack.len() > entry_loop_depth {
                        self.emit(
                            "E-CFL-Violation",
                            format!(
                                "cannot call `resume(...)` inside a loop within a `LinearOneShot` handler clause for `{eff_name}`"
                            ),
                            span,
                        );
                    } else if count_after > 1 {
                        self.emit(
                            "E-CFL-Violation",
                            format!(
                                "`LinearOneShot` handler clause for `{eff_name}` cannot call `resume(...)` more than once"
                            ),
                            span,
                        );
                    }
                }
                let unit_ok = matches!(op_ret_ty.kind, TypeKind::Unit) && args.is_empty();
                if !unit_ok && args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("`resume` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                } else if args.len() == 1
                    && let Some(ref aty) = arg_infos[0].ty
                {
                    self.check_expr_satisfies_type(
                        &op_ret_ty,
                        &args[0],
                        aty,
                        env,
                        smt_facts,
                        args[0].span(),
                        "`resume` argument",
                    );
                }
                let ret_ty = match cfl {
                    ControlFlowLinearity::Multishot => provide_ret_ty,
                    _ => Some(op_ret_ty),
                };
                return (ret_ty, Mode::global_shared());
            }
            "read_file" => {
                fn_meta.performed_effects.insert("IO".to_string());
                if ctx_universe == Universe::Obs0 {
                    self.emit(
                        "E-Obs0-Isolation",
                        "I/O builtin `read_file` cannot be called inside Grade-0 `Obs_0` observational context",
                        span,
                    );
                } else if ctx_universe == Universe::Prop0 {
                    self.emit(
                        "E-FireTriangle",
                        "I/O builtin `read_file` cannot be called inside `Prop_0` specification/proof context",
                        span,
                    );
                } else if !allowed_effects.contains("IO") {
                    self.emit(
                        "E-Effect-Undeclared",
                        "I/O builtin `read_file` requires effect `! IO` in enclosing function signature",
                        span,
                    );
                }
                if !self.multishot_outer_ids_stack.is_empty() {
                    self.emit(
                        "E-CFL-MultishotSideEffect",
                        "cannot call I/O builtin `read_file` inside a `Multishot` handler body",
                        span,
                    );
                }
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `read_file` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                } else if let Some(ref ty) = arg_infos[0].ty
                    && !is_string_ty(ty)
                {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `read_file` expects `String`, found `{}`",
                            format_type_expr(ty)
                        ),
                        args[0].span(),
                    );
                }
                return (Some(TypeExpr::string()), Mode::global_shared());
            }
            "write_file" => {
                fn_meta.performed_effects.insert("IO".to_string());
                if ctx_universe == Universe::Obs0 {
                    self.emit(
                        "E-Obs0-Isolation",
                        "I/O builtin `write_file` cannot be called inside Grade-0 `Obs_0` observational context",
                        span,
                    );
                } else if ctx_universe == Universe::Prop0 {
                    self.emit(
                        "E-FireTriangle",
                        "I/O builtin `write_file` cannot be called inside `Prop_0` specification/proof context",
                        span,
                    );
                } else if !allowed_effects.contains("IO") {
                    self.emit(
                        "E-Effect-Undeclared",
                        "I/O builtin `write_file` requires effect `! IO` in enclosing function signature",
                        span,
                    );
                }
                if !self.multishot_outer_ids_stack.is_empty() {
                    self.emit(
                        "E-CFL-MultishotSideEffect",
                        "cannot call I/O builtin `write_file` inside a `Multishot` handler body",
                        span,
                    );
                }
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `write_file` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    for idx in 0..2 {
                        if let Some(ref ty) = arg_infos[idx].ty
                            && !is_string_ty(ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `write_file` arg {} expects `String`, found `{}`",
                                    idx + 1,
                                    format_type_expr(ty)
                                ),
                                args[idx].span(),
                            );
                        }
                    }
                }
                return (Some(TypeExpr::bool_ty()), Mode::global_shared());
            }
            "str_len" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `str_len` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                } else if let Some(ref ty) = arg_infos[0].ty
                    && !is_string_ty(ty)
                {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `str_len` expects `String`, found `{}`",
                            format_type_expr(ty)
                        ),
                        args[0].span(),
                    );
                }
                return (Some(TypeExpr::int()), Mode::global_shared());
            }
            "str_byte_at" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `str_byte_at` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    if let Some(ref ty) = arg_infos[0].ty
                        && !is_string_ty(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `str_byte_at` arg 1 expects `String`, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[0].span(),
                        );
                    }
                    if let Some(ref ty) = arg_infos[1].ty
                        && !is_int_family(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `str_byte_at` arg 2 expects `Int`/`Nat`, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[1].span(),
                        );
                    }
                    if arg_infos[1].is_secret {
                        self.emit(
                            "E-CT-SecretIndex",
                            "cannot index string with a `secret` byte offset in `str_byte_at`",
                            args[1].span(),
                        );
                    }
                }
                return (Some(TypeExpr::int()), Mode::global_shared());
            }
            "str_slice" => {
                if args.len() != 3 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `str_slice` expects 3 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    if let Some(ref ty) = arg_infos[0].ty
                        && !is_string_ty(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `str_slice` arg 1 expects `String`, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[0].span(),
                        );
                    }
                    for idx in 1..3 {
                        if let Some(ref ty) = arg_infos[idx].ty
                            && !is_int_family(ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `str_slice` arg {} expects `Int`/`Nat`, found `{}`",
                                    idx + 1,
                                    format_type_expr(ty)
                                ),
                                args[idx].span(),
                            );
                        }
                    }
                }
                return (Some(TypeExpr::string()), Mode::global_shared());
            }
            "str_concat" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `str_concat` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    for idx in 0..2 {
                        if let Some(ref ty) = arg_infos[idx].ty
                            && !is_string_ty(ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `str_concat` arg {} expects `String`, found `{}`",
                                    idx + 1,
                                    format_type_expr(ty)
                                ),
                                args[idx].span(),
                            );
                        }
                    }
                }
                return (Some(TypeExpr::string()), Mode::global_shared());
            }
            "str_eq" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `str_eq` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    for idx in 0..2 {
                        if let Some(ref ty) = arg_infos[idx].ty
                            && !is_string_ty(ty)
                        {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `str_eq` arg {} expects `String`, found `{}`",
                                    idx + 1,
                                    format_type_expr(ty)
                                ),
                                args[idx].span(),
                            );
                        }
                    }
                }
                return (Some(TypeExpr::bool_ty()), Mode::global_shared());
            }
            "vec_new" => {
                if !args.is_empty() {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `vec_new` expects 0 arg(s), got {}", args.len()),
                        span,
                    );
                }
                let vty = TypeExpr::named_with_args("Vec", vec![TypeExpr::int()]);
                return (
                    Some(vty),
                    Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global),
                );
            }
            "vec_push" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `vec_push` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else if let Some(ref vty) = arg_infos[0].ty
                    && let Some(elem_ty) = array_elem_type(vty)
                    && let Some(ref xty) = arg_infos[1].ty
                {
                    self.check_expr_satisfies_type(
                        &subtype::with_secrecy(&elem_ty, subtype::hides(xty)),
                        &args[1],
                        xty,
                        env,
                        smt_facts,
                        args[1].span(),
                        "builtin `vec_push` element",
                    );
                }
                let elem_ty = arg_infos
                    .first()
                    .and_then(|a| a.ty.as_ref())
                    .and_then(array_elem_type)
                    .or_else(|| arg_infos.get(1).and_then(|a| a.ty.clone()))
                    .unwrap_or_else(TypeExpr::int);
                return (
                    Some(TypeExpr::named_with_args("Vec", vec![elem_ty])),
                    Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global),
                );
            }
            "vec_pop" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `vec_pop` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                }
                let elem_ty = arg_infos
                    .first()
                    .and_then(|a| a.ty.as_ref())
                    .and_then(array_elem_type)
                    .unwrap_or_else(TypeExpr::int);
                let mut vec_ty = TypeExpr::named_with_args("Vec", vec![elem_ty.clone()]);
                vec_ty.mode = Mode::unique_global();
                return (
                    Some(TypeExpr::tuple(vec![vec_ty, elem_ty])),
                    Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global),
                );
            }
            "vec_len" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `vec_len` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                }
                return (Some(TypeExpr::int()), Mode::global_shared());
            }
            "vec_get" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `vec_get` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    if let Some(ref ty) = arg_infos[1].ty
                        && !is_int_family(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `vec_get` index expects `Int`/`Nat`, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[1].span(),
                        );
                    }
                    if arg_infos[1].is_secret {
                        self.emit(
                            "E-CT-SecretIndex",
                            "cannot index Vec with a `secret` index in `vec_get`",
                            args[1].span(),
                        );
                    }
                }
                let elem_ty = arg_infos
                    .first()
                    .and_then(|a| a.ty.as_ref())
                    .and_then(array_elem_type)
                    .unwrap_or_else(TypeExpr::int);
                return (Some(elem_ty), Mode::global_shared());
            }
            "vec_set" => {
                if args.len() != 3 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `vec_set` expects 3 arg(s), got {}", args.len()),
                        span,
                    );
                } else {
                    if let Some(ref ty) = arg_infos[1].ty
                        && !is_int_family(ty)
                    {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `vec_set` index expects `Int`/`Nat`, found `{}`",
                                format_type_expr(ty)
                            ),
                            args[1].span(),
                        );
                    }
                    if arg_infos[1].is_secret {
                        self.emit(
                            "E-CT-SecretIndex",
                            "cannot index Vec with a `secret` index in `vec_set`",
                            args[1].span(),
                        );
                    }
                    if let Some(ref vty) = arg_infos[0].ty
                        && let Some(elem_ty) = array_elem_type(vty)
                        && let Some(ref xty) = arg_infos[2].ty
                    {
                        self.check_expr_satisfies_type(
                            &subtype::with_secrecy(&elem_ty, subtype::hides(xty)),
                            &args[2],
                            xty,
                            env,
                            smt_facts,
                            args[2].span(),
                            "builtin `vec_set` value",
                        );
                    }
                }
                let elem_ty = arg_infos
                    .first()
                    .and_then(|a| a.ty.as_ref())
                    .and_then(array_elem_type)
                    .unwrap_or_else(TypeExpr::int);
                return (
                    Some(TypeExpr::named_with_args("Vec", vec![elem_ty])),
                    Mode::new(Uniqueness::Unique, Linearity::Many, Locality::Global),
                );
            }
            "print_str" => {
                if ctx_universe == Universe::Obs0 {
                    self.emit(
                        "E-Obs0-Isolation",
                        "I/O builtin `print_str` cannot be called inside Grade-0 `Obs_0` observational context",
                        span,
                    );
                } else if ctx_universe == Universe::Prop0 {
                    self.emit(
                        "E-FireTriangle",
                        "I/O builtin `print_str` cannot be called inside `Prop_0` specification/proof context",
                        span,
                    );
                }
                if !self.multishot_outer_ids_stack.is_empty() {
                    self.emit(
                        "E-CFL-MultishotSideEffect",
                        "cannot call `print_str` inside a `Multishot` handler body",
                        span,
                    );
                }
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
                if ctx_universe == Universe::Obs0 {
                    self.emit(
                        "E-Obs0-Isolation",
                        "I/O builtin `print_int` cannot be called inside Grade-0 `Obs_0` observational context",
                        span,
                    );
                } else if ctx_universe == Universe::Prop0 {
                    self.emit(
                        "E-FireTriangle",
                        "I/O builtin `print_int` cannot be called inside `Prop_0` specification/proof context",
                        span,
                    );
                }
                if !self.multishot_outer_ids_stack.is_empty() {
                    self.emit(
                        "E-CFL-MultishotSideEffect",
                        "cannot call `print_int` inside a `Multishot` handler body",
                        span,
                    );
                }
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
                if ctx_universe == Universe::Obs0 {
                    self.emit(
                        "E-Obs0-Isolation",
                        "I/O builtin `print_float` cannot be called inside Grade-0 `Obs_0` observational context",
                        span,
                    );
                } else if ctx_universe == Universe::Prop0 {
                    self.emit(
                        "E-FireTriangle",
                        "I/O builtin `print_float` cannot be called inside `Prop_0` specification/proof context",
                        span,
                    );
                }
                if !self.multishot_outer_ids_stack.is_empty() {
                    self.emit(
                        "E-CFL-MultishotSideEffect",
                        "cannot call `print_float` inside a `Multishot` handler body",
                        span,
                    );
                }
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
            "force" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `force` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                    return (None, Mode::global_shared());
                }
                // R6-4: Propagate effect row & impure-IO tag of pre-bound/escaped `Lazy<T>` thunks
                // into `Prop_0`, `Obs_0`, `Multishot`, and declared effect-row checks!
                let (lazy_effs, lazy_impure_io) = self.expr_lazy_purity(&args[0], env);
                if lazy_impure_io || !lazy_effs.is_empty() {
                    if ctx_universe == Universe::Obs0 {
                        self.emit(
                            "E-Obs0-Isolation",
                            "cannot `force(...)` an effectful/impure `Lazy<T>` thunk inside Grade-0 `Obs_0` context",
                            span,
                        );
                    } else if ctx_universe == Universe::Prop0 {
                        self.emit(
                            "E-FireTriangle",
                            "cannot `force(...)` an effectful/impure `Lazy<T>` thunk inside `Prop_0` specification/proof context",
                            span,
                        );
                    }
                    if !self.multishot_outer_ids_stack.is_empty() {
                        self.emit(
                            "E-CFL-MultishotSideEffect",
                            "cannot `force(...)` an effectful/impure `Lazy<T>` thunk inside a `Multishot` handler body",
                            span,
                        );
                    }
                    for eff in &lazy_effs {
                        if !allowed_effects.contains(eff) {
                            self.emit(
                                "E-Effect-Undeclared",
                                format!(
                                    "`force(...)` executes a `Lazy<T>` thunk requiring undeclared effect `{eff}`"
                                ),
                                span,
                            );
                        }
                    }
                }
                if let Some(ref ty) = arg_infos[0].ty {
                    match &unwrap_refined(ty).kind {
                        TypeKind::Lazy(inner) => {
                            return (Some((**inner).clone()), inner.mode);
                        }
                        _ => {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `force` expects `Lazy<T>`, found `{}`",
                                    format_type_expr(ty)
                                ),
                                args[0].span(),
                            );
                        }
                    }
                }
                return (None, Mode::global_shared());
            }
            "range" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `range` expects 2 arg(s), got {}", args.len()),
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
                                    "builtin `range` arg {} expects `Int`/`Nat`, found `{}`",
                                    idx + 1,
                                    format_type_expr(ty)
                                ),
                                args[idx].span(),
                            );
                        }
                    }
                }
                return (
                    Some(TypeExpr::named_with_args("Stream", vec![TypeExpr::int()])),
                    Mode::global_shared(),
                );
            }
            "filter" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `filter` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                    return (
                        Some(TypeExpr::named_with_args("Stream", vec![TypeExpr::int()])),
                        Mode::global_shared(),
                    );
                }
                let elem_ty = match arg_infos[0].ty.as_ref().and_then(stream_elem_type) {
                    Some(et) => et,
                    None => {
                        if let Some(ref sty) = arg_infos[0].ty {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `filter` expects `Stream<T>`, found `{}`",
                                    format_type_expr(sty)
                                ),
                                args[0].span(),
                            );
                        }
                        TypeExpr::int()
                    }
                };
                if let Some(ref fty) = arg_infos[1].ty {
                    match &unwrap_refined(fty).kind {
                        TypeKind::Fn {
                            params,
                            ret,
                            effects,
                            ..
                        } => {
                            if params.len() != 1 {
                                self.emit(
                                    "E-Arity-Mismatch",
                                    format!(
                                        "`filter` predicate expects 1 parameter, found {}",
                                        params.len()
                                    ),
                                    args[1].span(),
                                );
                            } else {
                                self.check_callable_params(
                                    fty, vec![elem_ty.clone()], env, smt_facts, args[1].span(), "`filter`",
                                );
                            }
                            if !is_bool_ty(ret) && !matches!(unwrap_refined(ret).kind, TypeKind::Infer) {
                                self.emit(
                                    "E-Type-Mismatch",
                                    format!(
                                        "`filter` predicate must return `Bool`, found `{}`",
                                        format_type_expr(ret)
                                    ),
                                    args[1].span(),
                                );
                            }
                            self.check_stream_callable_effects(
                                "filter",
                                &args[1],
                                effects,
                                allowed_effects,
                                ctx_universe,
                            );
                        }
                        _ => {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `filter` arg 2 expects predicate closure `|x| -> Bool`, found `{}`",
                                    format_type_expr(fty)
                                ),
                                args[1].span(),
                            );
                        }
                    }
                }
                return (
                    Some(TypeExpr::named_with_args("Stream", vec![elem_ty])),
                    Mode::global_shared(),
                );
            }
            "map" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `map` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                    return (
                        Some(TypeExpr::named_with_args("Stream", vec![TypeExpr::int()])),
                        Mode::global_shared(),
                    );
                }
                let elem_ty = match arg_infos[0].ty.as_ref().and_then(stream_elem_type) {
                    Some(et) => et,
                    None => {
                        if let Some(ref sty) = arg_infos[0].ty {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `map` expects `Stream<T>`, found `{}`",
                                    format_type_expr(sty)
                                ),
                                args[0].span(),
                            );
                        }
                        TypeExpr::int()
                    }
                };
                let out_elem = match arg_infos[1].ty.as_ref().map(unwrap_refined) {
                    Some(TypeExpr {
                        kind:
                            TypeKind::Fn {
                                params,
                                ret,
                                effects,
                                ..
                            },
                        ..
                    }) => {
                        if params.len() != 1 {
                            self.emit(
                                "E-Arity-Mismatch",
                                format!(
                                    "`map` closure expects 1 parameter, found {}",
                                    params.len()
                                ),
                                args[1].span(),
                            );
                        } else if let Some(fty) = &arg_infos[1].ty {
                            self.check_callable_params(
                                fty, vec![elem_ty], env, smt_facts, args[1].span(), "`map`",
                            );
                        }
                        self.check_stream_callable_effects(
                            "map",
                            &args[1],
                            effects,
                            allowed_effects,
                            ctx_universe,
                        );
                        (**ret).clone()
                    }
                    Some(other) => {
                        self.emit(
                            "E-Type-Mismatch",
                            format!(
                                "builtin `map` arg 2 expects closure `|x| -> U`, found `{}`",
                                format_type_expr(other)
                            ),
                            args[1].span(),
                        );
                        TypeExpr::int()
                    }
                    None => TypeExpr::int(),
                };
                return (
                    Some(TypeExpr::named_with_args("Stream", vec![out_elem])),
                    Mode::global_shared(),
                );
            }
            "take" => {
                if args.len() != 2 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `take` expects 2 arg(s), got {}", args.len()),
                        span,
                    );
                    return (
                        Some(TypeExpr::named_with_args("Stream", vec![TypeExpr::int()])),
                        Mode::global_shared(),
                    );
                }
                let elem_ty = match arg_infos[0].ty.as_ref().and_then(stream_elem_type) {
                    Some(et) => et,
                    None => {
                        if let Some(ref sty) = arg_infos[0].ty {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `take` expects `Stream<T>`, found `{}`",
                                    format_type_expr(sty)
                                ),
                                args[0].span(),
                            );
                        }
                        TypeExpr::int()
                    }
                };
                if let Some(ref nty) = arg_infos[1].ty
                    && !is_int_family(nty)
                {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `take` count expects `Int`/`Nat`, found `{}`",
                            format_type_expr(nty)
                        ),
                        args[1].span(),
                    );
                }
                return (
                    Some(TypeExpr::named_with_args("Stream", vec![elem_ty])),
                    Mode::global_shared(),
                );
            }
            "fold" => {
                if args.len() != 3 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `fold` expects 3 arg(s), got {}", args.len()),
                        span,
                    );
                    return (None, Mode::global_shared());
                }
                let elem_ty = match arg_infos[0].ty.as_ref().and_then(stream_elem_type) {
                    Some(et) => et,
                    None => {
                        if let Some(ref sty) = arg_infos[0].ty {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `fold` expects `Stream<T>`, found `{}`",
                                    format_type_expr(sty)
                                ),
                                args[0].span(),
                            );
                        }
                        TypeExpr::int()
                    }
                };
                let init_ty = arg_infos[1].ty.clone();
                let mut acc_ty = init_ty.clone();
                if let Some(ref fty) = arg_infos[2].ty {
                    match &unwrap_refined(fty).kind {
                        TypeKind::Fn {
                            params,
                            ret,
                            effects,
                            ..
                        } => {
                            if params.len() != 2 {
                                self.emit(
                                    "E-Arity-Mismatch",
                                    format!(
                                        "`fold` step closure expects 2 parameters `(acc, x)`, found {}",
                                        params.len()
                                    ),
                                    args[2].span(),
                                );
                            } else {
                                self.check_callable_params(
                                    fty,
                                    vec![params[0].clone(), elem_ty],
                                    env,
                                    smt_facts,
                                    args[2].span(),
                                    "`fold`",
                                );
                                // The accumulator starts as the initial value and then takes each
                                // result, so its type must hold for both.
                                let acc = params[0].clone();
                                if let Some(ref init_ty) = init_ty {
                                    self.check_expr_satisfies_type(
                                        &acc, &args[1], init_ty, env, smt_facts, args[1].span(),
                                        "`fold` initial value",
                                    );
                                }
                                self.check_secrecy(ret, &acc, args[2].span(), "`fold` closure result");
                                self.check_subtype(
                                    ret, &acc, env, smt_facts, args[2].span(), "`fold` closure result",
                                );
                                acc_ty = Some(acc);
                            }
                            self.check_stream_callable_effects(
                                "fold",
                                &args[2],
                                effects,
                                allowed_effects,
                                ctx_universe,
                            );
                        }
                        _ => {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `fold` arg 3 expects closure `|acc, x| -> Acc`, found `{}`",
                                    format_type_expr(fty)
                                ),
                                args[2].span(),
                            );
                        }
                    }
                }
                return (acc_ty, Mode::global_shared());
            }
            "sum" => {
                if args.len() != 1 {
                    self.emit(
                        "E-Arity-Mismatch",
                        format!("builtin `sum` expects 1 arg(s), got {}", args.len()),
                        span,
                    );
                    return (Some(TypeExpr::int()), Mode::global_shared());
                }
                let elem_ty = match arg_infos[0].ty.as_ref().and_then(stream_elem_type) {
                    Some(et) => et,
                    None => {
                        if let Some(ref sty) = arg_infos[0].ty {
                            self.emit(
                                "E-Type-Mismatch",
                                format!(
                                    "builtin `sum` expects `Stream<Int>`/`Stream<Float>`, found `{}`",
                                    format_type_expr(sty)
                                ),
                                args[0].span(),
                            );
                        }
                        TypeExpr::int()
                    }
                };
                if !is_int_family(&elem_ty) && !is_float_ty(&elem_ty) {
                    self.emit(
                        "E-Type-Mismatch",
                        format!(
                            "builtin `sum` requires numeric stream element type, found `{}`",
                            format_type_expr(&elem_ty)
                        ),
                        args[0].span(),
                    );
                }
                return (Some(elem_ty), Mode::global_shared());
            }
            _ => {}
        }

        // 2. Declared `fn`, `comptime fn`, or `extern fn`
        if let Some(sig) = self.fn_sigs.get(callee).cloned() {
            // The declared type is checked below, but a backend may run the local variable.
            if env.keys().any(|name| binders::display(name) == callee) {
                self.emit(
                    "E-Scope-Ambiguous",
                    format!("`{callee}` is both a local variable and a function here; rename one"),
                    span,
                );
            }
            // A1: Passing a capability to a helper function can invoke our enclosing handler and mutate captured vars.
            if !self.handler_mutated_stack.is_empty()
                && arg_infos.iter().any(|ai| ai.cap_effect.is_some())
            {
                self.invalidate_handler_mutated(smt_facts);
            }
            let is_impure_io = self.impure_io_fns.contains(callee);
            let mut checked_io_context = false;
            for eff in &sig.effects {
                fn_meta.performed_effects.insert(eff.clone());
                if eff == "IO" {
                    checked_io_context = true;
                    self.check_io_call(callee, allowed_effects, ctx_universe, span);
                }
            }
            // R5-4: Transitive console/I/O wrappers (`print_*` helpers) are also blocked in Obs_0, Prop_0, and Multishot!
            if is_impure_io && !checked_io_context {
                if ctx_universe == Universe::Obs0 {
                    self.emit(
                        "E-Obs0-Isolation",
                        format!("impure I/O/printing function `{callee}` cannot be called in `Obs_0` context"),
                        span,
                    );
                } else if ctx_universe == Universe::Prop0 {
                    self.emit(
                        "E-FireTriangle",
                        format!("impure I/O/printing function `{callee}` cannot be called in `Prop_0` context"),
                        span,
                    );
                }
                if !self.multishot_outer_ids_stack.is_empty() {
                    self.emit(
                        "E-CFL-MultishotSideEffect",
                        format!("cannot call impure I/O/printing function `{callee}` inside a `Multishot` handler body"),
                        span,
                    );
                }
            }
            let tp_set: BTreeSet<String> = sig.type_params.iter().cloned().collect();
            let arg_types = arg_infos.iter().map(|a| a.ty.as_ref());
            let mut subst =
                self.infer_type_args(&tp_set, BTreeMap::new(), sig.params.iter().zip(arg_types));
            // A parameter of type `T` borrows its argument, whatever mode that has.
            for ty in subst.values_mut() {
                ty.mode = Mode::global_shared();
            }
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
                let values: Vec<Expr> = args.iter().map(|a| self.resolve_lengths(a, env)).collect();
                let call_args = call_site_args(&sig.param_names, &values, smt_facts);
                let mut call_facts = Cow::Borrowed(&*smt_facts);
                for (i, (param_ty, arg_info)) in sig.params.iter().zip(arg_infos.iter()).enumerate()
                {
                    let param_ty = &subst_type(
                        &instantiate_type(param_ty, &call_args, TypePosition::Expected),
                        &subst,
                    );
                    if let Some(ref act_ty) = arg_info.ty {
                        self.check_expr_satisfies_type(
                            param_ty,
                            &args[i],
                            act_ty,
                            env,
                            &call_facts,
                            args[i].span(),
                            &format!("call to `{callee}` arg {}", i + 1),
                        );
                    }
                    record_opaque_arg(
                        &sig.param_names[i],
                        &call_args,
                        [Some(param_ty), arg_info.ty.as_ref()],
                        &mut call_facts,
                    );
                    if ctx_universe == Universe::Exec {
                        let eff_param_mode = Mode::new(
                            param_ty.mode.uniqueness,
                            param_ty.mode.linearity,
                            Self::effective_param_locality(param_ty),
                        );
                        self.check_submode(
                            &args[i].to_string(),
                            arg_info,
                            eff_param_mode,
                            Some(param_ty),
                            &format!("call to `{callee}` arg {}", i + 1),
                            args[i].span(),
                        );
                        self.apply_path_uniqueness_use(
                            &args[i],
                            arg_info.ty.as_ref().or(Some(param_ty)),
                            eff_param_mode,
                            env,
                            args[i].span(),
                        );
                    }
                }
            }
            let instantiated_ret = if subst.is_empty() {
                sig.ret_ty
            } else {
                subst_type(&sig.ret_ty, &subst)
            };
            let values: Vec<Expr> = args.iter().map(|a| self.resolve_lengths(a, env)).collect();
            let result_args = stable_args(&sig.param_names, &values, env);
            let instantiated_ret =
                instantiate_type(&instantiated_ret, &result_args, TypePosition::Result);
            let ret_mode = instantiated_ret.mode;
            return (Some(instantiated_ret), ret_mode);
        }

        // 3. Enum constructor `Enum::Variant(...)`
        if let Some((enum_name, variant_name)) = callee.rsplit_once("::")
            && let Some(edecl) = self.enums.get(enum_name).cloned()
        {
            if let Some(variant) = edecl.variants.iter().find(|v| v.name == variant_name) {
                let tp_set: BTreeSet<String> = edecl.type_params.iter().cloned().collect();
                let arg_types: Vec<_> = arg_infos.iter().map(ExprInfo::value_type).collect();
                let subst = self.infer_type_args(
                    &tp_set,
                    BTreeMap::new(),
                    variant.fields.iter().zip(arg_types.iter().map(Option::as_ref)),
                );
                self.record_parts(args, arg_types);
                let mut joined_locality = Locality::Global;
                let mut joined_linearity = Linearity::Many;
                let mut any_cap: Option<String> = None;
                let mut uniq_inputs: Vec<(&ExprInfo, Option<&TypeExpr>)> =
                    Vec::with_capacity(arg_infos.len());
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
                        if arg_info.mode.locality == Locality::Local {
                            joined_locality = Locality::Local;
                        }
                        if arg_info.mode.linearity == Linearity::Once {
                            joined_linearity = Linearity::Once;
                        }
                        if any_cap.is_none() {
                            any_cap = arg_info
                                .cap_effect
                                .clone()
                                .or_else(|| arg_info.contains_cap.clone());
                        }
                        uniq_inputs.push((arg_info, Some(fty)));
                        if let Some(ref act_ty) = arg_info.ty {
                            self.check_expr_satisfies_type(
                                &subst_type(fty, &subst),
                                &args[i],
                                act_ty,
                                env,
                                smt_facts,
                                args[i].span(),
                                &format!("enum constructor `{callee}` field {}", i + 1),
                            );
                        }
                        if ctx_universe == Universe::Exec {
                            let consume_mode = if arg_info.mode.uniqueness == Uniqueness::Unique {
                                Mode::new(Uniqueness::Unique, fty.mode.linearity, joined_locality)
                            } else {
                                Mode::new(Uniqueness::Aliased, fty.mode.linearity, Locality::Global)
                            };
                            self.apply_path_uniqueness_use(
                                &args[i],
                                arg_info.ty.as_ref().or(Some(fty)),
                                consume_mode,
                                env,
                                args[i].span(),
                            );
                        }
                    }
                }
                let result_uniqueness = self.aggregate_uniqueness(&uniq_inputs);
                if any_cap.is_some() {
                    joined_locality = Locality::Local;
                    *out_contains_cap = any_cap;
                }
                let resolved_args = type_args(&edecl.type_params, &subst);
                return (
                    Some(TypeExpr::named_with_args(enum_name, resolved_args)),
                    Mode::new(result_uniqueness, joined_linearity, joined_locality),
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
            if ctx_universe == Universe::Exec {
                if binding.universe == Universe::Obs0 {
                    if let Err(err) = check_universe_flow(
                        binding.universe,
                        Universe::Exec,
                        &format!("closure call `{callee}`"),
                    ) {
                        self.emit("E-Obs0-Isolation", err.to_string(), span);
                    }
                } else if binding.grade.is_erased() {
                    self.emit(
                        "E-QTT-ZeroLeak",
                        format!(
                            "grade-0 closure `{callee}` cannot be called in runtime `Exec` context (0 <= 1 is FALSE)"
                        ),
                        span,
                    );
                } else {
                    let single_use = binding.mode.linearity == Linearity::Once
                        || matches!(binding.grade, Grade::One | Grade::Aff);
                    if single_use && binding.is_consumed {
                        self.emit(
                            "E-QTT-Linearity",
                            format!(
                                "linear/once closure `{callee}` (grade {}, mode {}) called more than once",
                                binding.grade, binding.mode
                            ),
                            span,
                        );
                    }
                    if let Some(b_mut) = env.get_mut(callee) {
                        b_mut.runtime_uses += 1;
                        b_mut.min_runtime_uses += 1;
                        if single_use {
                            b_mut.is_consumed = true;
                        }
                    }
                }
            }
            if let Some(ref bty) = binding.ty {
                match &unwrap_refined(bty).kind {
                    TypeKind::Fn { params, ret, effects, .. } => {
                        fn_meta.performed_effects.extend(effects.iter().cloned());
                        if effects.iter().any(|e| e == "IO") {
                            self.check_io_call(callee, allowed_effects, ctx_universe, span);
                        }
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
                                if let Some(ref act_ty) = arg_info.ty {
                                    self.check_expr_satisfies_type(
                                        pty,
                                        &args[i],
                                        act_ty,
                                        env,
                                        smt_facts,
                                        args[i].span(),
                                        &format!("closure `{callee}` arg {}", i + 1),
                                    );
                                }
                                if ctx_universe == Universe::Exec {
                                    let eff_param_mode = Mode::new(
                                        pty.mode.uniqueness,
                                        pty.mode.linearity,
                                        Self::effective_param_locality(pty),
                                    );
                                    self.check_submode(
                                        &args[i].to_string(),
                                        arg_info,
                                        eff_param_mode,
                                        Some(pty),
                                        &format!("closure `{callee}` arg {}", i + 1),
                                        args[i].span(),
                                    );
                                    self.apply_path_uniqueness_use(
                                        &args[i],
                                        arg_info.ty.as_ref().or(Some(pty)),
                                        eff_param_mode,
                                        env,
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

    /// Checking an expression always records its parts again, so a lookup after the check cannot
    /// find those of an earlier expression at the same address.
    fn record_parts<T>(&mut self, parts: &[T], types: Vec<Option<TypeExpr>>) {
        self.part_types.insert(parts_key(parts), types);
    }

    fn recorded_parts<T>(&self, parts: &[T]) -> Option<Vec<Option<TypeExpr>>> {
        self.part_types.get(&parts_key(parts)).cloned()
    }

    /// Type arguments under which every argument can have its declared type. An argument that
    /// does not fit any is reported when it is checked.
    fn infer_type_args<'t>(
        &self,
        type_params: &BTreeSet<String>,
        mut subst: BTreeMap<String, TypeExpr>,
        args: impl IntoIterator<Item = (&'t TypeExpr, Option<&'t TypeExpr>)>,
    ) -> BTreeMap<String, TypeExpr> {
        if !type_params.is_empty() {
            for (declared, actual) in args {
                if let Some(actual) = actual {
                    self.unify_type_params(declared, actual, type_params, &mut subst);
                }
            }
        }
        subst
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
            let joined = match subst.get(name) {
                Some(prev) => subtype::join(prev, a, &self.variances),
                None => Some(a.clone()),
            };
            let unified = joined.is_some();
            subst.extend(joined.map(|ty| (name.clone(), ty)));
            return unified;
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
            (TypeKind::Lazy(i1), TypeKind::Lazy(i2)) => {
                self.unify_type_params(i1, i2, type_params, subst)
            }
            _ => self.types_compatible(p, a),
        }
    }

    fn types_compatible(&self, expected: &TypeExpr, actual: &TypeExpr) -> bool {
        let e = unwrap_refined(expected);
        let a = unwrap_refined(actual);
        match (&e.kind, &a.kind) {
            (TypeKind::Infer, _) | (_, TypeKind::Infer) => true,
            (TypeKind::Unit, TypeKind::Unit) => true,
            (TypeKind::Bool, TypeKind::Bool) => true,
            (TypeKind::Float, TypeKind::Float) => true,
            (TypeKind::String, TypeKind::String) => true,
            (TypeKind::View, TypeKind::View) => true,
            (
                TypeKind::Int,
                TypeKind::Int
                | TypeKind::Nat
                | TypeKind::U8
                | TypeKind::U32
                | TypeKind::U64
                | TypeKind::I64
                | TypeKind::Usize,
            ) => true,
            (TypeKind::I64, TypeKind::Int | TypeKind::Nat | TypeKind::I64) => true,
            (
                TypeKind::Nat,
                TypeKind::Nat | TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::Usize,
            ) => true,
            (TypeKind::U8, TypeKind::U8 | TypeKind::Nat)
            | (TypeKind::U32, TypeKind::U32 | TypeKind::Nat)
            | (TypeKind::U64, TypeKind::U64 | TypeKind::Nat)
            | (TypeKind::Usize, TypeKind::Usize | TypeKind::Nat) => true,
            (TypeKind::Cap(c1), TypeKind::Cap(c2)) => c1 == c2,
            (TypeKind::Lazy(i1), TypeKind::Lazy(i2)) => self.types_compatible(i1, i2),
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
                    value_indices: v1,
                },
                TypeKind::Named {
                    name: n2,
                    type_args: a2,
                    value_indices: v2,
                },
            ) => {
                let both_seq = matches!(n1.as_str(), "Array" | "Vec" | "Seq")
                    && matches!(n2.as_str(), "Array" | "Vec" | "Seq");
                if n1 != n2 && !both_seq {
                    return false;
                }
                if both_seq {
                    if let (Some(e1), Some(e2)) = (a1.first(), a2.first())
                        && !self.types_compatible(e1, e2)
                    {
                        return false;
                    }
                    if let (Some(len1), Some(len2)) = (v1.first(), v2.first())
                        && let (Some(l1), Some(l2)) =
                            (lower_linear_expr(len1), lower_linear_expr(len2))
                        && l1.coeffs.is_empty()
                        && l2.coeffs.is_empty()
                        && l1.constant != l2.constant
                    {
                        return false;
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

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn bind_pattern_vars(
        &mut self,
        pat: &Pattern,
        scrut_ty: Option<&TypeExpr>,
        env: &mut BTreeMap<String, Binding>,
        is_secret: bool,
        scrut_mode: Mode,
        tuple_elem_modes: Option<&[Mode]>,
        scrut_alias: Option<(u64, String, Vec<String>)>,
        tuple_elem_aliases: Option<&[Option<(u64, String, Vec<String>)>]>,
        recorded_bindings: &mut Vec<(String, Grade, Mode)>,
        fn_meta: &mut FnZoomMeta,
    ) {
        let hidden = scrut_ty.is_some_and(|t| subtype::hides(t) || self.is_type_param(t));
        if hidden && !is_secret && !matches!(pat, Pattern::Var(..) | Pattern::Wildcard(_)) {
            self.emit(
                "E-CT-SecretBranch",
                "cannot match a pattern against a `secret` value (timing side-channel leak; use branchless masks or `declassify_ct`)",
                pat.span(),
            );
        }
        let is_secret = is_secret || scrut_ty.is_some_and(subtype::hides);
        match pat {
            Pattern::Var(name, _) if name != "_" => {
                let mut mode = scrut_mode;
                if let Some(st) = scrut_ty
                    && st.cap_effect_name().is_some()
                {
                    mode.locality = Locality::Local;
                } else if self.type_crosses_uniqueness_ty(scrut_ty) {
                    // A scalar payload is copied out of the scrutinee, so it is not confined
                    // to the scrutinee's region (same rule as indexing an array of scalars).
                    mode.locality = Locality::Global;
                }
                let id = self.fresh_id();
                let binding = Binding {
                    id,
                    name: name.clone(),
                    mutable: false,
                    ty: scrut_ty.cloned(),
                    grade: Grade::Omega,
                    mode,
                    universe: Universe::Exec,
                    cap_effect: scrut_ty.and_then(|t| t.cap_effect_name().map(str::to_string)),
                    has_lexical_defer: false,
                    frozen_by_region: 0,
                    runtime_uses: 0,
                    min_runtime_uses: 0,
                    is_consumed: false,
                    is_secret,
                    declared_secret: is_secret,
                    uniqueness_state: UniquenessState::initial(mode),
                    alias_root: scrut_alias,
                };
                fn_meta.bindings.insert(binders::display(name), binding.clone());
                env.insert(name.clone(), binding);
                recorded_bindings.push((binders::display(name), Grade::Omega, mode));
            }
            Pattern::Tuple(pats, _) => {
                let elem_tys: Option<&[TypeExpr]> = scrut_ty.and_then(|t| match &unwrap_refined(t).kind {
                    TypeKind::Tuple(elems) => Some(elems.as_slice()),
                    _ => None,
                });
                for (i, p) in pats.iter().enumerate() {
                    let sub_ty = elem_tys.and_then(|es| es.get(i));
                    let sub_mode = tuple_elem_modes
                        .and_then(|ms| ms.get(i).copied())
                        .or_else(|| {
                            sub_ty.map(|t| {
                                Mode::new(
                                    if t.mode.uniqueness == Uniqueness::Unique
                                        || scrut_mode.uniqueness == Uniqueness::Unique
                                    {
                                        Uniqueness::Unique
                                    } else {
                                        Uniqueness::Aliased
                                    },
                                    t.mode.linearity.max(scrut_mode.linearity),
                                    t.mode.locality.max(scrut_mode.locality),
                                )
                            })
                        })
                        .unwrap_or(scrut_mode);
                    let sub_alias = tuple_elem_aliases
                        .and_then(|as_| as_.get(i).cloned())
                        .flatten();
                    self.bind_pattern_vars(
                        p,
                        sub_ty,
                        env,
                        is_secret,
                        sub_mode,
                        None,
                        sub_alias,
                        None,
                        recorded_bindings,
                        fn_meta,
                    );
                }
            }
            Pattern::Struct { name, fields, .. } => {
                let sdecl = self.structs.get(name).cloned();
                let subst: BTreeMap<String, TypeExpr> = sdecl
                    .as_ref()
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
                        .as_ref()
                        .and_then(|st| st.fields.iter().find(|f| f.name == *fname))
                        .map(|f| {
                            if subst.is_empty() {
                                f.ty.clone()
                            } else {
                                subst_type(&f.ty, &subst)
                            }
                        });
                    let sub_alias = scrut_alias.as_ref().map(|(rid, rname, rpath)| {
                        let mut next_path = rpath.clone();
                        next_path.push(fname.clone());
                        (*rid, rname.clone(), next_path)
                    });
                    let sub_mode = Mode::new(
                        scrut_mode.uniqueness,
                        scrut_mode.linearity,
                        scrut_mode.locality,
                    );
                    self.bind_pattern_vars(
                        p,
                        sub_ty.as_ref(),
                        env,
                        is_secret,
                        sub_mode,
                        None,
                        sub_alias,
                        None,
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
                let resolved_enum: Option<EnumDecl> = enum_name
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
                    })
                    .cloned();
                let subst: BTreeMap<String, TypeExpr> = resolved_enum
                    .as_ref()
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
                let field_tys: Option<Vec<TypeExpr>> = resolved_enum
                    .as_ref()
                    .and_then(|ed| ed.variants.iter().find(|v| v.name == *variant))
                    .map(|v| v.fields.clone());
                for (i, p) in fields.iter().enumerate() {
                    let sub_ty = field_tys
                        .as_ref()
                        .and_then(|fs| fs.get(i))
                        .map(|fty| {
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
                        scrut_mode,
                        None,
                        None,
                        None,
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
        // Keep IEEE-754 Float formulas strictly outside exact integer LIA lowering (ADR-019),
        // and fail closed with `E-SMT-Unproved` rather than silently accepting unverified asserts.
        if expr_mentions_float(expr, smt_facts) {
            self.emit(
                "E-SMT-Unproved",
                format!(
                    "Tier-1 SMT (`oxiz`) cannot discharge `proof {{ assert {expr}; }}`: IEEE-754 `Float` formulas are outside exact integer LIA (ADR-019)"
                ),
                span,
            );
            return;
        }
        let Some(goal_vcs) = lower_assert_vcs(expr) else {
            self.emit(
                "E-SMT-Unproved",
                format!(
                    "Tier-1 SMT (`oxiz`) could not prove `proof {{ assert {expr}; }}`: formula is outside the linear integer arithmetic (LIA) fragment"
                ),
                span,
            );
            return;
        };
        if goal_vcs.is_empty() {
            self.emit(
                "E-SMT-Unproved",
                format!(
                    "Tier-1 SMT (`oxiz`) could not prove `proof {{ assert {expr}; }}`: no verifiable linear obligations produced"
                ),
                span,
            );
            return;
        }
        let base_assumptions = smt_facts.build_assumptions();
        let solver = OxizSolver::new();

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
                    let model = binders::display_model(&model);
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
                SmtVerdict::Unknown(tel) => {
                    let reason = tel.rejection_reason().unwrap_or("unknown");
                    self.emit(
                        "E-SMT-Unproved",
                        format!(
                            "Tier-1 SMT (`oxiz`) failed to verify `proof {{ assert {expr}; }}` (verdict Unknown: {reason})"
                        ),
                        span,
                    );
                    return;
                }
            }
        }

        self.smt_discharged += 1;
        extract_linear_conjuncts(expr, &mut smt_facts.atoms);
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr_satisfies_type(
        &mut self,
        expected: &TypeExpr,
        expr: &Expr,
        actual: &TypeExpr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
        span: Span,
        context: &str,
    ) -> bool {
        if !self.check_secrecy(actual, expected, span, context) {
            return false;
        }
        // Literals are checked part by part, each against its own value (T-Sub).
        if let Some(parts) = self.literal_parts(expected, expr, actual) {
            let whole = expected;
            let mut all_ok = true;
            for (expected, part, actual) in &parts {
                let expected = &subtype::with_secrecy(expected, subtype::hides(whole));
                let crosses = |t: &TypeExpr| self.type_crosses_uniqueness_ty(Some(t));
                let decls = Decls { variances: &self.variances, crosses: &crosses };
                if let Err(reason) = subtype::check_mode(actual, expected, &decls) {
                    let part = format!("{context} expects `{}` for `{part}`: {reason}", format_type_expr(expected));
                    self.emit("E-Type-Mismatch", part, span);
                    all_ok = false;
                }
                all_ok &= self.check_expr_satisfies_type(
                    expected, part, actual, env, smt_facts, part.span(), context,
                );
            }
            if let Some(len) = array_len_expr(expected) {
                // Only the length is left to compare.
                let elem = array_elem_type(expected);
                let sup = array_type_with_len(elem.clone(), Some(len.clone()));
                let sub = array_type_with_len(elem, array_len_expr(actual).cloned());
                all_ok &= self.check_subtype(&sub, &sup, env, smt_facts, span, context);
            }
            if all_ok && matches!(expected.kind, TypeKind::Refined { .. }) {
                return self.check_refinement_predicate(
                    expected, expr, actual, env, smt_facts, span, context,
                );
            }
            return all_ok;
        }
        if self.arms_satisfy(expected, expr, env, smt_facts) {
            return true;
        }

        let expr = &self.resolve_lengths(expr, env);
        let actual = &self.self_type(expr, actual, expected, env);
        let base_expected = unwrap_refined(expected);
        let base_ok = if let (Some(_), Some((lo, hi))) = (int_range(actual), int_range(expected)) {
            self.check_int_range(lo, hi, expected, expr, actual, env, smt_facts, span, context)
        } else {
            self.check_subtype(actual, base_expected, env, smt_facts, span, context)
        };

        if !base_ok {
            return false;
        }

        if matches!(expected.kind, TypeKind::Refined { .. }) {
            return self.check_refinement_predicate(
                expected, expr, actual, env, smt_facts, span, context,
            );
        }

        true
    }

    /// S-Secret for a whole value: nothing but `declassify_ct` makes a secret public.
    fn check_secrecy(&mut self, actual: &TypeExpr, expected: &TypeExpr, span: Span, context: &str) -> bool {
        let ok = subtype::hides(expected) || !subtype::hides(actual);
        if !ok {
            self.emit(
                "E-CT-SecretFlow",
                format!("{context} is public, but its value is `secret`"),
                span,
            );
        }
        ok
    }

    /// A loop body is checked once, so an early read would miss a secret that the body stores later.
    fn check_loop_secrecy(
        &mut self,
        public_before: &BTreeSet<u64>,
        env: &BTreeMap<String, Binding>,
        span: Span,
    ) {
        for b in env.values().filter(|b| b.is_secret && public_before.contains(&b.id)) {
            self.emit(
                "E-CT-SecretFlow",
                format!(
                    "`{}` becomes `secret` inside a loop; declare it `secret`",
                    binders::display(&b.name)
                ),
                span,
            );
        }
    }

    fn emit_early_exit_comparison(&mut self, operation: &str, span: Span) {
        self.emit(
            "E-CT-VarTimeOp",
            format!(
                "{operation} may stop at the first difference, so its running time shows part of a `secret`; use `ct_eq`"
            ),
            span,
        );
    }

    /// Builtins whose effect or running time shows an argument: output, lengths and loop counts.
    fn check_public_builtin_args(&mut self, callee: &str, args: &[Expr], infos: &[ExprInfo]) {
        if callee == "str_eq"
            && let Some((arg, _)) = args.iter().zip(infos).find(|(_, i)| self.holds_secret(i))
        {
            self.emit_early_exit_comparison("`str_eq`", arg.span());
        }
        let public: &[usize] = match callee {
            "print_int" | "print_str" | "print_float" | "read_file" | "Array::fill" => &[0],
            "write_file" | "range" => &[0, 1],
            "str_slice" => &[1, 2],
            "filter" | "take" => &[1],
            _ => return,
        };
        for &i in public {
            let (Some(arg), Some(info)) = (args.get(i), infos.get(i)) else { continue };
            // `filter` branches on what its predicate returns.
            let result = info.ty.as_ref().and_then(|t| match &unwrap_refined(t).kind {
                TypeKind::Fn { ret, .. } => Some(subtype::hides(ret)),
                _ => None,
            });
            if result.unwrap_or_else(|| self.holds_secret(info)) {
                self.emit(
                    "E-CT-SecretFlow",
                    format!("builtin `{callee}` arg {} is public, but its value is `secret`", i + 1),
                    arg.span(),
                );
            }
        }
    }

    /// Whether any part of a value is secret, or could be: a type parameter may stand for a
    /// `secret` type, so a generic function cannot learn anything from a value of that type.
    fn holds_secret(&self, info: &ExprInfo) -> bool {
        info.is_secret
            || info.ty.as_ref().is_some_and(|t| self.type_holds_secret(t, &mut BTreeSet::new()))
    }

    fn type_holds_secret(&self, ty: &TypeExpr, seen: &mut BTreeSet<String>) -> bool {
        if ty.is_secret || self.is_type_param(ty) {
            return true;
        }
        let mut any = |tys: &[TypeExpr]| tys.iter().any(|t| self.type_holds_secret(t, seen));
        match &ty.kind {
            TypeKind::Refined { base, .. } => any(std::slice::from_ref(base)),
            TypeKind::Tuple(elems) => any(elems),
            TypeKind::Lazy(inner) => any(std::slice::from_ref(inner)),
            TypeKind::Fn { ret, .. } => any(std::slice::from_ref(ret)),
            TypeKind::Named { name, type_args, .. } => {
                if any(type_args) {
                    return true;
                }
                if !seen.insert(name.clone()) {
                    return false;
                }
                let (params, fields): (&[String], Vec<&TypeExpr>) =
                    if let Some(decl) = self.structs.get(name) {
                        (&decl.type_params, decl.fields.iter().map(|f| &f.ty).collect())
                    } else if let Some(decl) = self.enums.get(name) {
                        (&decl.type_params, decl.variants.iter().flat_map(|v| &v.fields).collect())
                    } else {
                        return false;
                    };
                // The declaration's own parameters were covered by `type_args`.
                let open: BTreeMap<String, TypeExpr> =
                    params.iter().map(|p| (p.clone(), TypeExpr::int())).collect();
                fields.iter().any(|f| self.type_holds_secret(&subst_type(f, &open), seen))
            }
            _ => false,
        }
    }

    fn is_type_param(&self, ty: &TypeExpr) -> bool {
        matches!(&unwrap_refined(ty).kind, TypeKind::Named { name, .. } if self.fn_type_params.contains(name))
    }

    /// Pairs each part of a literal with the type it must have and the type it was given. `None`
    /// if `expr` is not a literal of the expected shape.
    fn literal_parts<'e>(
        &self,
        expected: &TypeExpr,
        expr: &'e Expr,
        actual: &TypeExpr,
    ) -> Option<Vec<(TypeExpr, &'e Expr, TypeExpr)>> {
        let zip = |expected: Vec<TypeExpr>, exprs: Vec<&'e Expr>, actual: Vec<Option<TypeExpr>>| {
            if expected.len() != exprs.len() || actual.len() != exprs.len() {
                return None;
            }
            // A part with no known type was reported when it was checked.
            let parts = expected.into_iter().zip(exprs).zip(actual);
            Some(parts.filter_map(|((e, x), a)| Some((e, x, a?))).collect())
        };
        let expected = unwrap_refined(expected);
        match (&expected.kind, expr) {
            (TypeKind::Tuple(elems), Expr::Tuple(exprs, _)) => {
                let TypeKind::Tuple(actual) = &unwrap_refined(actual).kind else {
                    return None;
                };
                let actual = actual.iter().cloned().map(Some).collect();
                zip(elems.clone(), exprs.iter().collect(), actual)
            }
            (TypeKind::Named { type_args, .. }, Expr::ArrayLit(exprs, _)) => {
                array_len_or_elem(expected)?;
                let elem = type_args.first()?;
                let expected = vec![elem.clone(); exprs.len()];
                zip(expected, exprs.iter().collect(), self.recorded_parts(exprs)?)
            }
            (TypeKind::Named { type_args, .. }, Expr::Call { callee, args, .. })
                if callee == "Array::fill" && args.len() == 2 =>
            {
                array_len_or_elem(expected)?;
                let actual = vec![array_elem_type(actual)];
                zip(vec![type_args.first()?.clone()], vec![&args[1]], actual)
            }
            (TypeKind::Named { name, type_args, .. }, Expr::Call { callee, args, .. }) => {
                let variant = callee.strip_prefix(name.as_str())?.strip_prefix("::")?;
                let decl = self.enums.get(name)?;
                let variant = decl.variants.iter().find(|v| v.name == variant)?;
                let fields = instantiate_fields(&decl.type_params, type_args, &variant.fields)?;
                zip(fields, args.iter().collect(), self.recorded_parts(args)?)
            }
            (
                TypeKind::Named { name, type_args, .. },
                Expr::StructLit { name: lit, fields, base: None, .. },
            ) if name == lit => {
                let decl = self.structs.get(name)?;
                let declared = fields
                    .iter()
                    .map(|(f, _)| decl.fields.iter().find(|d| d.name == *f).map(|d| d.ty.clone()))
                    .collect::<Option<Vec<_>>>()?;
                let declared = instantiate_fields(&decl.type_params, type_args, &declared)?;
                let exprs = fields.iter().map(|(_, e)| e).collect();
                zip(declared, exprs, self.recorded_parts(fields)?)
            }
            _ => None,
        }
    }

    /// T-Join against an expected type: every arm of a `match` has it.
    fn arms_satisfy(
        &mut self,
        expected: &TypeExpr,
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
    ) -> bool {
        let Expr::Match { arms, .. } = expr else {
            return false;
        };
        let Some(arms) = self.recorded_parts(arms) else {
            return false;
        };
        arms.iter().all(|arm| {
            arm.as_ref().is_some_and(|arm| {
                self.subtype_errors(arm, expected, &|n| env.contains_key(n), smt_facts).is_empty()
            })
        })
    }

    /// `self(V, A)` for what the solver can say about `V` beyond its type: the length of an array
    /// variable, and the instance of a generic function that `expected` asks for.
    fn self_type(
        &self,
        expr: &Expr,
        actual: &TypeExpr,
        expected: &TypeExpr,
        env: &BTreeMap<String, Binding>,
    ) -> TypeExpr {
        let base = unwrap_refined(actual);
        match (&base.kind, expr) {
            (TypeKind::Named { .. }, _) if array_len_or_elem(base).is_some() => {
                let array = match expr {
                    Expr::MethodCall { receiver, method, .. } if method == "borrow" => receiver,
                    _ => expr,
                };
                match array {
                    Expr::Var(name, span) if env.contains_key(name) => {
                        array_type_with_len(array_elem_type(base), self.length_of(name, *span, env))
                    }
                    _ => actual.clone(),
                }
            }
            (TypeKind::Fn { params, .. }, Expr::Var(name, _)) if !env.contains_key(name) => {
                let (Some(sig), TypeKind::Fn { params: wanted, .. }) =
                    (self.fn_sigs.get(name), &unwrap_refined(expected).kind)
                else {
                    return actual.clone();
                };
                let type_params: BTreeSet<String> = sig.type_params.iter().cloned().collect();
                let mut subst = BTreeMap::new();
                for (param, wanted) in params.iter().zip(wanted) {
                    self.unify_type_params(param, wanted, &type_params, &mut subst);
                }
                subst_type(actual, &subst)
            }
            _ => actual.clone(),
        }
    }

    /// The length of array variable `name`: what its type says, or a symbol that stands for it.
    /// A mutable variable can be given an array of another length, so it has no symbol.
    fn length_of(&self, name: &str, span: Span, env: &BTreeMap<String, Binding>) -> Option<Expr> {
        let binding = env.get(name)?;
        let ty = binding.ty.as_ref()?;
        array_len_or_elem(ty)?;
        let known = array_len_expr(ty).filter(|len| in_scope(len, &|n| env.contains_key(n)));
        known.cloned().or_else(|| {
            (!binding.mutable).then(|| Expr::Var(format!("{name}{LENGTH_SYMBOL}"), span))
        })
    }

    /// Replaces `a.len()` by the length of `a`, which the solver can reason about.
    fn resolve_lengths(&self, expr: &Expr, env: &BTreeMap<String, Binding>) -> Expr {
        match expr {
            Expr::MethodCall { receiver, method, span, .. } if method == "len" => {
                match receiver.as_ref() {
                    Expr::Var(name, _) => self.length_of(name, *span, env),
                    _ => None,
                }
                .unwrap_or_else(|| expr.clone())
            }
            Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
                op: *op,
                lhs: Box::new(self.resolve_lengths(lhs, env)),
                rhs: Box::new(self.resolve_lengths(rhs, env)),
                span: *span,
            },
            _ => expr.clone(),
        }
    }

    /// S-Num at a value: `lo` and `hi` bound the expected type.
    #[allow(clippy::too_many_arguments)]
    fn check_int_range(
        &mut self,
        lo: Option<i128>,
        hi: Option<i128>,
        expected: &TypeExpr,
        expr: &Expr,
        actual: &TypeExpr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
        span: Span,
        context: &str,
    ) -> bool {
        let (actual_lo, actual_hi) = int_range(actual).unwrap_or_default();
        let value = lower_linear_expr(expr).filter(|l| l.coeffs.is_empty()).map(|l| l.constant);
        let mut facts = None;
        let mut by_type = |this: &mut Self, goal: &dyn Fn(LinearExpr) -> ArithAtom| {
            let (sym, facts) = facts.get_or_insert_with(|| {
                let sym = binders::marked("__qme_ref_v", 0);
                let facts = this.value_facts(&sym, expr, actual, env, smt_facts);
                (sym, facts)
            });
            this.proves(facts.clone(), vec![goal(LinearExpr::var(&*sym))])
        };
        if lo.is_some()
            && actual_lo.is_none()
            && let Err(reason) = self.prove_expr_non_negative(expr, env, smt_facts)
            && !by_type(self, &|v| ArithAtom::ge(v, LinearExpr::constant(0)))
        {
            self.emit(
                "E-Type-Mismatch",
                format!(
                    "{context} expects `{}`, found signed `{}` expression `{expr}` whose non-negativity (`>= 0`) could not be proved ({reason})",
                    format_type_expr(expected),
                    format_type_expr(actual),
                ),
                span,
            );
            return false;
        }
        if let Some(hi) = hi
            && actual_hi.is_none_or(|a| a > hi)
            && value.is_none_or(|v| v >= hi)
            && !by_type(self, &|v| below(v, hi))
        {
            self.emit(
                "E-Type-Mismatch",
                format!(
                    "{context} expects `{}`, found `{}` expression `{expr}` that could not be proved to fit (`< {hi}`)",
                    format_type_expr(expected),
                    format_type_expr(actual),
                ),
                span,
            );
            return false;
        }
        true
    }

    fn proves(&mut self, assumptions: Vec<ArithAtom>, goals: Vec<ArithAtom>) -> bool {
        let vc = RefinementVc::new("subtype", assumptions, goals);
        let proved = matches!(OxizSolver::new().solve_vc(&vc), SmtVerdict::Verified(_));
        self.smt_discharged += usize::from(proved);
        proved
    }

    /// Reports every way `sub` fails to be a subtype of `sup` (spec §5.4).
    fn check_subtype(
        &mut self,
        sub: &TypeExpr,
        sup: &TypeExpr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
        span: Span,
        context: &str,
    ) -> bool {
        let errors = self.subtype_errors(sub, sup, &|n| env.contains_key(n), smt_facts);
        for (code, reason) in &errors {
            let why = if reason.is_empty() { String::new() } else { format!(": {reason}") };
            self.emit(
                code,
                format!(
                    "{context} expects `{}`, found `{}`{why}",
                    format_type_expr(sup),
                    format_type_expr(sub),
                ),
                span,
            );
        }
        errors.is_empty()
    }

    /// Decides `Γ; Φ ⊢ sub <: sup`. Anything the solver does not prove is an error.
    fn subtype_errors(
        &mut self,
        sub: &TypeExpr,
        sup: &TypeExpr,
        bound: &dyn Fn(&str) -> bool,
        smt_facts: &SmtFactEnv,
    ) -> Vec<(&'static str, String)> {
        let crosses = |t: &TypeExpr| self.type_crosses_uniqueness_ty(Some(t));
        let decls = Decls { variances: &self.variances, crosses: &crosses };
        let describe = |path: &str, reason: String| match (path, reason.as_str()) {
            ("", _) => reason,
            (_, "") => format!("{path} differs"),
            _ => format!("{path}: {reason}"),
        };
        let obligations = match subtype::subtype(sub, sup, &decls) {
            Ok(obligations) => obligations,
            Err(m) => return vec![("E-Type-Mismatch", describe(&m.path, m.reason))],
        };
        obligations
            .into_iter()
            .filter_map(|Obligation { path, goal }| {
                let (code, reason) = match goal {
                    Goal::Contains { sub, sup } => self.contains(&sub, &sup, smt_facts),
                    Goal::Length { sub, sup } => self.same_length(sub, &sup, bound, smt_facts),
                }
                .err()?;
                Some((code, describe(&path, reason)))
            })
            .collect()
    }

    /// Every value of integer type `sub` is a value of `sup` (S-Refine, S-Num).
    fn contains(
        &mut self,
        sub: &TypeExpr,
        sup: &TypeExpr,
        smt_facts: &SmtFactEnv,
    ) -> Result<(), (&'static str, String)> {
        let sym = binders::marked("__qme_ref_v", 0);
        let mut assumptions = smt_facts.build_assumptions();
        type_facts(&sym, sub, &mut assumptions);
        let (sub_lo, sub_hi) = int_range(sub).unwrap_or_default();
        let (lo, hi) = int_range(sup).unwrap_or_default();
        let v = || LinearExpr::var(&sym);
        let fits = lo.is_none_or(|lo| {
            sub_lo.is_some_and(|s| s >= lo)
                || self.proves(assumptions.clone(), vec![ArithAtom::ge(v(), LinearExpr::constant(lo))])
        }) && hi.is_none_or(|hi| {
            sub_hi.is_some_and(|s| s <= hi)
                || self.proves(assumptions.clone(), vec![below(v(), hi)])
        });
        if !fits {
            let (sub, sup) = (format_type_expr(sub), format_type_expr(sup));
            return Err(("E-Type-Mismatch", format!("`{sub}` may not fit in `{sup}`")));
        }
        let mut cur = sup;
        while let TypeKind::Refined { var, base, pred } = &cur.kind {
            let proved = !expr_mentions_float(pred, smt_facts)
                && lower_assert_vcs(&subst_expr_var(pred, var, &sym)).is_some_and(|vcs| {
                    !vcs.is_empty()
                        && vcs.into_iter().all(|(extra, goals)| {
                            let facts = assumptions.iter().cloned().chain(extra).collect();
                            self.proves(facts, goals)
                        })
                });
            if !proved {
                return Err((
                    "E-SMT-RefinementFailed",
                    format!("`{pred}` does not follow from `{}`", describe_int_type(sub)),
                ));
            }
            cur = base;
        }
        Ok(())
    }

    /// S-Array. A length that names nothing in scope means "some length" (ADR-042).
    fn same_length(
        &mut self,
        sub: Option<Expr>,
        sup: &Expr,
        bound: &dyn Fn(&str) -> bool,
        smt_facts: &SmtFactEnv,
    ) -> Result<(), (&'static str, String)> {
        if !in_scope(sup, bound) {
            return Ok(());
        }
        let shown = |e: &Expr| e.to_string().replace(LENGTH_SYMBOL, ".len()").replace('@', "");
        let Some(sub) = sub.filter(|len| in_scope(len, bound)) else {
            return Err((
                "E-SMT-RefinementFailed",
                format!("the array's length is not known to be `{}`", shown(sup)),
            ));
        };
        let sides = [&sub, sup].map(|e| lower_linear_expr(e).filter(|l| !smt_facts.mentions_float(l)));
        let code = match &sides {
            [Some(a), Some(b)] if a.coeffs.is_empty() && b.coeffs.is_empty() => "E-Type-Mismatch",
            _ => "E-SMT-RefinementFailed",
        };
        if let [Some(a), Some(b)] = sides {
            let goals = vec![ArithAtom::le(a.clone(), b.clone()), ArithAtom::ge(a, b)];
            if self.proves(smt_facts.build_assumptions(), goals) {
                return Ok(());
            }
        }
        Err((code, format!("array length `{}` is not proved equal to `{}`", shown(&sub), shown(sup))))
    }

    fn prove_expr_non_negative(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
    ) -> Result<(), String> {
        match expr {
            Expr::Int(n, _) => {
                if *n >= 0 {
                    return Ok(());
                }
                return Err(format!("negative literal `{n}`"));
            }
            Expr::Var(name, _) => {
                if let Some(b) = env.get(name)
                    && let Some(ref ty) = b.ty
                    && is_non_negative_int_ty(ty)
                {
                    return Ok(());
                }
            }
            Expr::MethodCall { method, .. } if method == "len" => {
                return Ok(());
            }
            Expr::Field { base, field, .. } => {
                if let Expr::Var(bname, _) = base.as_ref()
                    && let Some(b) = env.get(bname)
                    && let Some(ref bty) = b.ty
                    && let Some(fty) = self.lookup_field_type(bty, field)
                    && is_non_negative_int_ty(&fty)
                {
                    return Ok(());
                }
            }
            Expr::Block(block) => {
                if block.stmts.is_empty()
                    && let Some(ref tail) = block.tail_expr
                {
                    return self.prove_expr_non_negative(tail, env, smt_facts);
                }
            }
            Expr::Match { arms, .. } if !arms.is_empty() => {
                for arm in arms {
                    let mut shadowed = BTreeSet::new();
                    collect_pattern_bound_vars(&arm.pattern, &mut shadowed);
                    let mut arm_env = env.clone();
                    let mut arm_smt = smt_facts.clone();
                    for v in &shadowed {
                        arm_env.remove(v);
                        arm_smt.nat_vars.remove(v);
                        arm_smt.float_vars.remove(v);
                        arm_smt.invalidate_var(v);
                    }
                    self.prove_expr_non_negative(&arm.body, &arm_env, &arm_smt)?;
                }
                return Ok(());
            }
            _ => {}
        }

        // First try Tier-1 `qme-smt` (`oxiz` + proof kernel) on linear expressions.
        if let Some(lin) = lower_linear_expr(expr)
            && !smt_facts.mentions_float(&lin)
        {
            let vc = RefinementVc::new(
                "nat_nonneg",
                smt_facts.build_assumptions(),
                vec![ArithAtom::ge(lin, LinearExpr::constant(0))],
            );
            return match OxizSolver::new().solve_vc(&vc) {
                SmtVerdict::Verified(_cert) => {
                    self.smt_discharged += 1;
                    Ok(())
                }
                SmtVerdict::Sat(model) => {
                    Err(format!("counterexample {{{}}}", binders::display_model(&model)))
                }
                SmtVerdict::Counterexample(msg) => Err(format!("counterexample {msg}")),
                SmtVerdict::Unknown(tel) => Err(format!(
                    "SMT Unknown: {}",
                    tel.rejection_reason().unwrap_or("unknown")
                )),
            };
        }

        // Sound structural closure for non-linear integer expressions.
        if let Expr::Binary { op, lhs, rhs, .. } = expr {
            match op {
                BinOp::Add | BinOp::Mul => {
                    if self.prove_expr_non_negative(lhs, env, smt_facts).is_ok()
                        && self.prove_expr_non_negative(rhs, env, smt_facts).is_ok()
                    {
                        return Ok(());
                    }
                }
                BinOp::Div => {
                    if self.prove_expr_non_negative(lhs, env, smt_facts).is_ok()
                        && self.prove_expr_positive(rhs, env, smt_facts).is_ok()
                    {
                        return Ok(());
                    }
                }
                BinOp::Rem => {
                    if self.prove_expr_non_negative(lhs, env, smt_facts).is_ok()
                        && self.is_valid_nonneg_modulus(rhs, env, smt_facts)
                    {
                        return Ok(());
                    }
                }
                BinOp::Shr | BinOp::BitAnd | BinOp::BitOr
                    if self.prove_expr_non_negative(lhs, env, smt_facts).is_ok()
                        && self.prove_expr_non_negative(rhs, env, smt_facts).is_ok() =>
                {
                    return Ok(());
                }
                _ => {}
            }
        }

        Err("expression is not provably non-negative (`>= 0`)".to_string())
    }

    fn prove_expr_positive(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
    ) -> Result<(), String> {
        if let Expr::Int(n, _) = expr {
            return if *n > 0 {
                Ok(())
            } else {
                Err(format!("literal `{n}` is not positive (`> 0`)"))
            };
        }
        if let Some(lin) = lower_linear_expr(expr)
            && !smt_facts.mentions_float(&lin)
        {
            let vc = RefinementVc::new(
                "int_positive",
                smt_facts.build_assumptions(),
                vec![ArithAtom::gt(lin, LinearExpr::constant(0))],
            );
            return match OxizSolver::new().solve_vc(&vc) {
                SmtVerdict::Verified(_cert) => Ok(()),
                SmtVerdict::Sat(model) => {
                    Err(format!("counterexample {{{}}}", binders::display_model(&model)))
                }
                SmtVerdict::Counterexample(msg) => Err(format!("counterexample {msg}")),
                SmtVerdict::Unknown(tel) => Err(format!(
                    "SMT Unknown: {}",
                    tel.rejection_reason().unwrap_or("unknown")
                )),
            };
        }
        let _ = env;
        Err("expression is not provably positive (`> 0`)".to_string())
    }

    fn is_valid_nonneg_modulus(
        &mut self,
        rhs: &Expr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
    ) -> bool {
        // Soundness: `0 <= x % m < m` requires `m > 0` to be statically proven (rejects `% 0` ex falso!).
        self.prove_expr_positive(rhs, env, smt_facts).is_ok()
    }

    /// What is known about the value of `expr` of type `actual`, stated about `sym`.
    fn value_facts(
        &mut self,
        sym: &str,
        expr: &Expr,
        actual: &TypeExpr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
    ) -> Vec<ArithAtom> {
        let mut assumptions = smt_facts.build_assumptions();
        type_facts(sym, actual, &mut assumptions);

        // Bind `sym` to `expr`'s arithmetic semantics.
        if let Some(lin) = lower_linear_expr(expr)
            && !smt_facts.mentions_float(&lin)
        {
            assumptions.push(ArithAtom::eq(LinearExpr::var(sym), lin));
        } else if let Expr::Binary {
            op: BinOp::Rem,
            lhs,
            rhs,
            ..
        } = expr
            && let Some(rhs_lin) = lower_linear_expr(rhs)
            && !smt_facts.mentions_float(&rhs_lin)
            && self.is_valid_nonneg_modulus(rhs, env, smt_facts)
        {
            if self.prove_expr_non_negative(lhs, env, smt_facts).is_ok() {
                assumptions.push(ArithAtom::ge(
                    LinearExpr::var(sym),
                    LinearExpr::constant(0),
                ));
            }
            assumptions.push(ArithAtom::lt(LinearExpr::var(sym), rhs_lin));
        } else if let Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
            ..
        } = expr
            && let Some(lhs_lin) = lower_linear_expr(lhs)
            && !smt_facts.mentions_float(&lhs_lin)
            && let Expr::Int(c, _) = rhs.as_ref()
            && *c > 0
            && self.prove_expr_non_negative(lhs, env, smt_facts).is_ok()
            && let Ok(scaled_lo) = LinearExpr::var(sym).checked_scale(*c)
            && let Ok(q_plus_1) =
                LinearExpr::var(sym).checked_add(&LinearExpr::constant(1))
            && let Ok(scaled_hi) = q_plus_1.checked_scale(*c)
        {
            assumptions.push(ArithAtom::ge(
                LinearExpr::var(sym),
                LinearExpr::constant(0),
            ));
            assumptions.push(ArithAtom::le(scaled_lo, lhs_lin.clone()));
            assumptions.push(ArithAtom::lt(lhs_lin, scaled_hi));
        } else if let Expr::Binary { op: BinOp::BitAnd, lhs, rhs, .. } = expr
            && let (Expr::Int(mask, _), _) | (_, Expr::Int(mask, _)) = (lhs.as_ref(), rhs.as_ref())
            && *mask >= 0
        {
            // `x & mask` keeps only bits of `mask`.
            assumptions.push(ArithAtom::ge(LinearExpr::var(sym), LinearExpr::constant(0)));
            assumptions.push(ArithAtom::le(LinearExpr::var(sym), LinearExpr::constant(*mask)));
        }
        assumptions
    }

    #[allow(clippy::too_many_arguments)]
    fn check_refinement_predicate(
        &mut self,
        expected: &TypeExpr,
        expr: &Expr,
        actual: &TypeExpr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
        span: Span,
        context: &str,
    ) -> bool {
        let mut cur = expected;
        let mut all_ok = true;
        let solver = OxizSolver::new();

        while let TypeKind::Refined { var, base, pred } = &cur.kind {
            if is_float_ty(base) || expr_mentions_float(pred, smt_facts) {
                self.emit(
                    "E-SMT-RefinementFailed",
                    format!(
                        "cannot verify refinement `{{ {var}: {} | {pred} }}` in {context}: IEEE-754 `Float` predicates are outside exact integer Tier-1 LIA (ADR-019)",
                        format_type_expr(base),
                    ),
                    span,
                );
                all_ok = false;
                cur = base;
                continue;
            }

            // Displays as `__qme_ref_v`; the mark keeps a variable of that name from matching it.
            let fresh_sym = binders::marked(&format!("__qme_ref_{var}"), 0);
            let mut assumptions = self.value_facts(&fresh_sym, expr, actual, env, smt_facts);
            if is_non_negative_int_ty(base) {
                let zero = LinearExpr::constant(0);
                assumptions.push(ArithAtom::ge(LinearExpr::var(&fresh_sym), zero));
            }

            let subst_pred = subst_expr_var(pred, var, &fresh_sym);
            let Some(goal_vcs) = lower_assert_vcs(&subst_pred) else {
                self.emit(
                    "E-SMT-RefinementFailed",
                    format!(
                        "cannot verify refinement `{{ {var}: {} | {pred} }}` in {context}: predicate is outside Tier-1 LIA fragment",
                        format_type_expr(base),
                    ),
                    span,
                );
                all_ok = false;
                cur = base;
                continue;
            };

            let mut layer_ok = true;
            for (idx, (extra, goals)) in goal_vcs.iter().enumerate() {
                let mut vc_assumptions = assumptions.clone();
                vc_assumptions.extend(extra.iter().cloned());
                let vc = RefinementVc::new(
                    format!("refinement_{}_{}_{}", span.line, span.col, idx),
                    vc_assumptions,
                    goals.clone(),
                );
                match solver.solve_vc(&vc) {
                    SmtVerdict::Verified(_cert) => {}
                    SmtVerdict::Sat(model) => {
                        let model = binders::display_model(&model);
                        self.emit(
                            "E-SMT-RefinementFailed",
                            format!(
                                "refinement `{{ {var}: {} | {pred} }}` violated by `{expr}` in {context} (counterexample {{{model}}})",
                                format_type_expr(base),
                            ),
                            span,
                        );
                        layer_ok = false;
                        break;
                    }
                    SmtVerdict::Counterexample(msg) => {
                        self.emit(
                            "E-SMT-RefinementFailed",
                            format!(
                                "refinement `{{ {var}: {} | {pred} }}` violated by `{expr}` in {context} (counterexample {msg})",
                                format_type_expr(base),
                            ),
                            span,
                        );
                        layer_ok = false;
                        break;
                    }
                    SmtVerdict::Unknown(tel) => {
                        let reason = tel.rejection_reason().unwrap_or("unknown");
                        self.emit(
                            "E-SMT-RefinementFailed",
                            format!(
                                "refinement `{{ {var}: {} | {pred} }}` unproved for `{expr}` in {context} (SMT Unknown: {reason})",
                                format_type_expr(base),
                            ),
                            span,
                        );
                        layer_ok = false;
                        break;
                    }
                }
            }
            if layer_ok {
                self.smt_discharged += 1;
            } else {
                all_ok = false;
            }
            cur = base;
        }

        all_ok
    }

    fn check_array_bounds(
        &mut self,
        base_ty: Option<&TypeExpr>,
        index: &Expr,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
        span: Span,
    ) {
        let Some(idx_lin) = lower_linear_expr(index) else {
            return;
        };
        if smt_facts.mentions_float(&idx_lin) {
            return;
        }
        let assumptions = smt_facts.build_assumptions();
        let solver = OxizSolver::new();

        // 1. ALWAYS reject provably negative indices (`assumptions => idx < 0`).
        let vc_provably_neg = RefinementVc::new(
            format!("bounds_neg_{}_{}", span.line, span.col),
            assumptions.clone(),
            vec![ArithAtom::lt(idx_lin.clone(), LinearExpr::constant(0))],
        );
        if matches!(solver.solve_vc(&vc_provably_neg), SmtVerdict::Verified(_)) {
            self.emit(
                "E-SMT-BoundsViolation",
                format!("array index `{index}` is provably negative (`< 0`)"),
                span,
            );
            return;
        }

        // 2. If the array has a known length `N` (constant, literal, or symbolic bound in scope),
        //    reject any provably out-of-bounds index (`assumptions => idx >= N`).
        let len_expr_opt = base_ty.and_then(array_len_expr);
        let len_lin_opt = len_expr_opt
            .and_then(lower_linear_expr)
            .filter(|l| !smt_facts.mentions_float(l));

        if let (Some(len_expr), Some(len_lin)) = (len_expr_opt, len_lin_opt)
            && (len_lin.coeffs.is_empty() || len_lin.coeffs.keys().all(|v| env.contains_key(v)))
        {
            let vc_provably_oob = RefinementVc::new(
                format!("bounds_oob_{}_{}", span.line, span.col),
                assumptions.clone(),
                vec![ArithAtom::ge(idx_lin.clone(), len_lin.clone())],
            );
            if matches!(solver.solve_vc(&vc_provably_oob), SmtVerdict::Verified(_)) {
                self.emit(
                    "E-SMT-BoundsViolation",
                    format!(
                        "array index `{index}` is provably out of bounds for array of length `{len_expr}` (`{index} >= {len_expr}`)"
                    ),
                    span,
                );
                return;
            }
            // Count verified in-bounds proofs when `0 <= idx && idx < N` is provable by `qme-smt`.
            let vc_safe = RefinementVc::new(
                format!("bounds_safe_{}_{}", span.line, span.col),
                assumptions,
                vec![
                    ArithAtom::ge(idx_lin.clone(), LinearExpr::constant(0)),
                    ArithAtom::lt(idx_lin, len_lin),
                ],
            );
            if matches!(solver.solve_vc(&vc_safe), SmtVerdict::Verified(_)) {
                self.smt_discharged += 1;
            }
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
                    id: 0,
                        name: var.clone(),
                        mutable: false,
                        ty: Some((**base).clone()),
                        grade: Grade::Omega,
                        mode: Mode::global_shared(),
                        universe: Universe::Exec,
                        cap_effect: None,
                        has_lexical_defer: false,
                        frozen_by_region: 0,
                        runtime_uses: 0,
                    min_runtime_uses: 0,
                        is_consumed: false,
                        is_secret: false,
                        declared_secret: false,
                        uniqueness_state: UniquenessState::Aliased(Span::default()),
                        alias_root: None,
                    },
                );
                self.check_prop0_expr(pred, &r_env, "refinement predicate");
                let mut free_vars = Vec::new();
                collect_expr_free_vars_with_spans(pred, &mut BTreeSet::new(), &mut free_vars);
                for (name, vspan) in free_vars {
                    if !r_env.contains_key(&name)
                        && !self.fn_sigs.contains_key(&name)
                        && !self.structs.contains_key(&name)
                        && !self.enums.contains_key(&name)
                        && !self.specs.contains_key(&name)
                    {
                        self.emit(
                            "E-Scope-Unknown",
                            format!("unknown variable `{name}` in refinement predicate"),
                            vspan,
                        );
                    }
                }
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
            TypeKind::Lazy(inner) => {
                self.check_type_expr(inner, env, _span);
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
            classify_for_prop0(expr, env, &self.effectful_fns);
        let (term_kind, has_thunk_effects) = if self.expr_mentions_impure_lazy(expr, env) {
            (TermKind::EffectfulComp, true)
        } else {
            (term_kind, has_thunk_effects)
        };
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

    /// T-Clause: the clause accepts everything the operation can be performed with.
    fn check_clause_params(
        &mut self,
        op: &EffectOp,
        clause: &HandlerOpClause,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
    ) {
        // Comparing the two as functions covers modes, grades and secrecy as well as types.
        let as_fn = |params: Vec<TypeExpr>| TypeExpr {
            kind: TypeKind::Fn {
                closure_mode: Mode::global_shared(),
                params,
                ret: Box::new(TypeExpr::unit()),
                effects: Vec::new(),
            },
            ..TypeExpr::unit()
        };
        for (i, (cp, ep)) in clause.params.iter().zip(&op.params).enumerate() {
            let given = clause_view(&ep.ty, op, clause);
            let bound = |n: &str| {
                env.contains_key(n) || clause.params[..i].iter().any(|p| p.name == n)
            };
            let (sub, sup) = (as_fn(vec![cp.ty.clone()]), as_fn(vec![given.clone()]));
            for (code, reason) in self.subtype_errors(&sub, &sup, &bound, smt_facts) {
                self.emit(
                    code,
                    format!(
                        "handler clause `op {}` param `{}` has type `{}`, but the operation passes `{}` ({reason})",
                        clause.name,
                        cp.name,
                        format_type_expr(&cp.ty),
                        format_type_expr(&given),
                    ),
                    cp.span,
                );
            }
        }
    }

    /// The rules for using a function with effect `IO`, named or held in a variable.
    fn check_io_call(
        &mut self,
        callee: &str,
        allowed_effects: &BTreeSet<String>,
        ctx_universe: Universe,
        span: Span,
    ) {
        if ctx_universe == Universe::Obs0 {
            self.emit(
                "E-Obs0-Isolation",
                format!("effectful `! IO` function `{callee}` cannot be called in `Obs_0` context"),
                span,
            );
        } else if ctx_universe == Universe::Prop0 {
            self.emit(
                "E-FireTriangle",
                format!("effectful `! IO` function `{callee}` cannot be called in `Prop_0` context"),
                span,
            );
        } else if !allowed_effects.contains("IO") {
            self.emit(
                "E-Effect-Undeclared",
                format!("calling `{callee}` requires effect `! IO` in enclosing function signature"),
                span,
            );
        }
        if !self.multishot_outer_ids_stack.is_empty() {
            self.emit(
                "E-CFL-MultishotSideEffect",
                format!("cannot call `! IO` function `{callee}` inside a `Multishot` handler body"),
                span,
            );
        }
    }

    /// A stream combinator passes its callable values of `given` types.
    fn check_callable_params(
        &mut self,
        callable: &TypeExpr,
        given: Vec<TypeExpr>,
        env: &BTreeMap<String, Binding>,
        smt_facts: &SmtFactEnv,
        span: Span,
        context: &str,
    ) {
        let mut wanted = unwrap_refined(callable).clone();
        if let TypeKind::Fn { params, .. } = &mut wanted.kind {
            *params = given;
        }
        self.check_subtype(callable, &wanted, env, smt_facts, span, context);
    }

    fn check_stream_callable_effects(
        &mut self,
        combinator: &str,
        callable_arg: &Expr,
        effects: &[String],
        allowed_effects: &BTreeSet<String>,
        ctx_universe: Universe,
    ) {
        let span = callable_arg.span();
        for eff in effects {
            if !allowed_effects.contains(eff) {
                self.emit(
                    "E-Effect-Undeclared",
                    format!(
                        "`{combinator}` callable requires undeclared effect `{eff}`"
                    ),
                    span,
                );
            }
        }
        if let Expr::Var(fn_name, _) = callable_arg
            && self.impure_io_fns.contains(fn_name)
        {
            if ctx_universe == Universe::Obs0 {
                self.emit(
                    "E-Obs0-Isolation",
                    format!(
                        "`{combinator}` cannot invoke impure I/O function `{fn_name}` in `Obs_0` context"
                    ),
                    span,
                );
            } else if ctx_universe == Universe::Prop0 {
                self.emit(
                    "E-FireTriangle",
                    format!(
                        "`{combinator}` cannot invoke impure I/O function `{fn_name}` in `Prop_0` context"
                    ),
                    span,
                );
            }
            if !self.multishot_outer_ids_stack.is_empty() {
                self.emit(
                    "E-CFL-MultishotSideEffect",
                    format!(
                        "`{combinator}` cannot invoke impure I/O function `{fn_name}` inside a `Multishot` handler body"
                    ),
                    span,
                );
            }
        }
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn expr_mentions_impure_lazy(&self, expr: &Expr, env: &BTreeMap<String, Binding>) -> bool {
        match expr {
            Expr::Unit(_) | Expr::Int(_, _) | Expr::Float(_, _) | Expr::Bool(_, _)
            | Expr::Str(_, _) => false,
            Expr::Var(name, _) => env
                .get(name)
                .and_then(|b| self.lazy_purity_by_binding.get(&b.id))
                .is_some_and(|(effs, io)| *io || !effs.is_empty()),
            Expr::Call { callee, args, .. } => {
                self.fn_ret_lazy_purity
                    .get(callee)
                    .is_some_and(|(effs, io)| *io || !effs.is_empty())
                    || args.iter().any(|a| self.expr_mentions_impure_lazy(a, env))
            }
            Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
                self.expr_mentions_impure_lazy(lhs, env) || self.expr_mentions_impure_lazy(rhs, env)
            }
            Expr::Unary { operand, .. }
            | Expr::Field { base: operand, .. }
            | Expr::Thunk { body: operand, .. }
            | Expr::Lazy { body: operand, .. }
            | Expr::Closure { body: operand, .. }
            | Expr::Forall { body: operand, .. }
            | Expr::Exists { body: operand, .. } => self.expr_mentions_impure_lazy(operand, env),
            Expr::Index { base, index, .. } => {
                self.expr_mentions_impure_lazy(base, env)
                    || self.expr_mentions_impure_lazy(index, env)
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.expr_mentions_impure_lazy(receiver, env)
                    || args.iter().any(|a| self.expr_mentions_impure_lazy(a, env))
            }
            Expr::Tuple(args, _)
            | Expr::ArrayLit(args, _)
            | Expr::Perform { args, .. }
            | Expr::ObsProbe { args, .. }
            | Expr::ObsDiagram { args, .. } => {
                args.iter().any(|a| self.expr_mentions_impure_lazy(a, env))
            }
            Expr::StructLit { fields, base, .. } => {
                base.as_deref()
                    .is_some_and(|b| self.expr_mentions_impure_lazy(b, env))
                    || fields
                        .iter()
                        .any(|(_, v)| self.expr_mentions_impure_lazy(v, env))
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr_mentions_impure_lazy(scrutinee, env)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| self.expr_mentions_impure_lazy(g, env))
                            || self.expr_mentions_impure_lazy(&a.body, env)
                    })
            }
            Expr::Block(b) | Expr::Region { body: b, .. } => {
                self.block_mentions_impure_lazy(b, env)
            }
            Expr::Provide { clauses, body, .. } => {
                clauses
                    .iter()
                    .any(|c| self.block_mentions_impure_lazy(&c.body, env))
                    || self.block_mentions_impure_lazy(body, env)
            }
        }
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn block_mentions_impure_lazy(&self, block: &Block, env: &BTreeMap<String, Binding>) -> bool {
        let in_stmts = block.stmts.iter().any(|s| match s {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => self.expr_mentions_impure_lazy(value, env),
            Stmt::IndexAssign { index, value, .. } => {
                self.expr_mentions_impure_lazy(index, env)
                    || self.expr_mentions_impure_lazy(value, env)
            }
            Stmt::Defer { cleanup, body, .. } => {
                self.expr_mentions_impure_lazy(cleanup, env)
                    || self.block_mentions_impure_lazy(body, env)
            }
            Stmt::For {
                start, end, body, ..
            } => {
                self.expr_mentions_impure_lazy(start, env)
                    || self.expr_mentions_impure_lazy(end, env)
                    || self.block_mentions_impure_lazy(body, env)
            }
            Stmt::While { cond, body, .. } => {
                self.expr_mentions_impure_lazy(cond, env)
                    || self.block_mentions_impure_lazy(body, env)
            }
            Stmt::Loop { body, .. } => self.block_mentions_impure_lazy(body, env),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                self.expr_mentions_impure_lazy(cond, env)
                    || self.block_mentions_impure_lazy(then_block, env)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| self.block_mentions_impure_lazy(eb, env))
            }
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::ObsBlock { .. } => false,
        });
        in_stmts
            || block
                .tail_expr
                .as_deref()
                .is_some_and(|t| self.expr_mentions_impure_lazy(t, env))
    }

    /// Computes `(unhandled_effects, is_impure_io)` carried by a `Lazy<T>` expression or binding.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn expr_lazy_purity(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
    ) -> (BTreeSet<String>, bool) {
        let mut effs = BTreeSet::new();
        let mut impure_io = false;
        let mut merge = |(e, io): (BTreeSet<String>, bool)| {
            effs.extend(e);
            impure_io |= io;
        };
        match expr {
            Expr::Unit(_)
            | Expr::Int(_, _)
            | Expr::Float(_, _)
            | Expr::Bool(_, _)
            | Expr::Str(_, _)
            | Expr::ObsProbe { .. }
            | Expr::ObsDiagram { .. } => {}
            Expr::Lazy { body, .. } => {
                impure_io = expr_calls_impure_io(body, &self.impure_io_fns);
                let handled = BTreeSet::new();
                self.collect_unhandled_effects_expr(body, env, &handled, &mut effs, &mut impure_io);
            }
            Expr::Var(name, _) => {
                if let Some(p) = env
                    .get(name)
                    .and_then(|b| self.lazy_purity_by_binding.get(&b.id))
                    .cloned()
                {
                    merge(p);
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Some(p) = self.fn_ret_lazy_purity.get(callee).cloned() {
                    merge(p);
                }
                for a in args {
                    merge(self.expr_lazy_purity(a, env));
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                merge(self.expr_lazy_purity(receiver, env));
                for a in args {
                    merge(self.expr_lazy_purity(a, env));
                }
            }
            Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
                merge(self.expr_lazy_purity(lhs, env));
                merge(self.expr_lazy_purity(rhs, env));
            }
            Expr::Unary { operand, .. }
            | Expr::Field { base: operand, .. }
            | Expr::Closure { body: operand, .. }
            | Expr::Thunk { body: operand, .. }
            | Expr::Forall { body: operand, .. }
            | Expr::Exists { body: operand, .. } => {
                merge(self.expr_lazy_purity(operand, env));
            }
            Expr::Index { base, index, .. } => {
                merge(self.expr_lazy_purity(base, env));
                merge(self.expr_lazy_purity(index, env));
            }
            Expr::Tuple(args, _) | Expr::ArrayLit(args, _) | Expr::Perform { args, .. } => {
                for a in args {
                    merge(self.expr_lazy_purity(a, env));
                }
            }
            Expr::StructLit { fields, base, .. } => {
                if let Some(b) = base.as_deref() {
                    merge(self.expr_lazy_purity(b, env));
                }
                for (_, v) in fields {
                    merge(self.expr_lazy_purity(v, env));
                }
            }
            Expr::Block(b) | Expr::Region { body: b, .. } => {
                merge(self.block_lazy_purity(b, env));
            }
            Expr::Provide { clauses, body, .. } => {
                for c in clauses {
                    merge(self.block_lazy_purity(&c.body, env));
                }
                merge(self.block_lazy_purity(body, env));
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                merge(self.expr_lazy_purity(scrutinee, env));
                for a in arms {
                    if let Some(g) = &a.guard {
                        merge(self.expr_lazy_purity(g, env));
                    }
                    merge(self.expr_lazy_purity(&a.body, env));
                }
            }
        }
        (effs, impure_io)
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn block_lazy_purity(
        &self,
        block: &Block,
        env: &BTreeMap<String, Binding>,
    ) -> (BTreeSet<String>, bool) {
        let mut effs = BTreeSet::new();
        let mut impure_io = false;
        let mut merge = |(e, io): (BTreeSet<String>, bool)| {
            effs.extend(e);
            impure_io |= io;
        };
        for s in &block.stmts {
            match s {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::Assign { value, .. }
                | Stmt::FieldAssign { value, .. }
                | Stmt::Return { value, .. }
                | Stmt::Expr { expr: value, .. } => {
                    merge(self.expr_lazy_purity(value, env));
                }
                Stmt::IndexAssign { index, value, .. } => {
                    merge(self.expr_lazy_purity(index, env));
                    merge(self.expr_lazy_purity(value, env));
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_block,
                    ..
                } => {
                    merge(self.expr_lazy_purity(cond, env));
                    merge(self.block_lazy_purity(then_block, env));
                    if let Some(eb) = else_block {
                        merge(self.block_lazy_purity(eb, env));
                    }
                }
                Stmt::Defer { cleanup, body, .. } => {
                    merge(self.expr_lazy_purity(cleanup, env));
                    merge(self.block_lazy_purity(body, env));
                }
                Stmt::For {
                    start, end, body, ..
                } => {
                    merge(self.expr_lazy_purity(start, env));
                    merge(self.expr_lazy_purity(end, env));
                    merge(self.block_lazy_purity(body, env));
                }
                Stmt::While { cond, body, .. } => {
                    merge(self.expr_lazy_purity(cond, env));
                    merge(self.block_lazy_purity(body, env));
                }
                Stmt::Loop { body, .. } => {
                    merge(self.block_lazy_purity(body, env));
                }
                Stmt::Break { .. }
                | Stmt::Continue { .. }
                | Stmt::ProofBlock { .. }
                | Stmt::ObsBlock { .. } => {}
            }
        }
        if let Some(tail) = &block.tail_expr {
            merge(self.expr_lazy_purity(tail, env));
        }
        (effs, impure_io)
    }

    fn collect_unhandled_effects_block(
        &self,
        block: &Block,
        env: &BTreeMap<String, Binding>,
        handled_caps: &BTreeSet<String>,
        effs: &mut BTreeSet<String>,
        impure_io: &mut bool,
    ) {
        for s in &block.stmts {
            match s {
                Stmt::Let { value, .. }
                | Stmt::LetTuple { value, .. }
                | Stmt::Assign { value, .. }
                | Stmt::FieldAssign { value, .. }
                | Stmt::Return { value, .. }
                | Stmt::Expr { expr: value, .. } => {
                    self.collect_unhandled_effects_expr(value, env, handled_caps, effs, impure_io);
                }
                Stmt::IndexAssign { index, value, .. } => {
                    self.collect_unhandled_effects_expr(index, env, handled_caps, effs, impure_io);
                    self.collect_unhandled_effects_expr(value, env, handled_caps, effs, impure_io);
                }
                Stmt::Defer { cleanup, body, .. } => {
                    self.collect_unhandled_effects_expr(
                        cleanup,
                        env,
                        handled_caps,
                        effs,
                        impure_io,
                    );
                    self.collect_unhandled_effects_block(body, env, handled_caps, effs, impure_io);
                }
                Stmt::For {
                    start, end, body, ..
                } => {
                    self.collect_unhandled_effects_expr(start, env, handled_caps, effs, impure_io);
                    self.collect_unhandled_effects_expr(end, env, handled_caps, effs, impure_io);
                    self.collect_unhandled_effects_block(body, env, handled_caps, effs, impure_io);
                }
                Stmt::While { cond, body, .. } => {
                    self.collect_unhandled_effects_expr(cond, env, handled_caps, effs, impure_io);
                    self.collect_unhandled_effects_block(body, env, handled_caps, effs, impure_io);
                }
                Stmt::Loop { body, .. } => {
                    self.collect_unhandled_effects_block(body, env, handled_caps, effs, impure_io);
                }
                Stmt::If {
                    cond,
                    then_block,
                    else_block,
                    ..
                } => {
                    self.collect_unhandled_effects_expr(cond, env, handled_caps, effs, impure_io);
                    self.collect_unhandled_effects_block(
                        then_block,
                        env,
                        handled_caps,
                        effs,
                        impure_io,
                    );
                    if let Some(eb) = else_block {
                        self.collect_unhandled_effects_block(
                            eb,
                            env,
                            handled_caps,
                            effs,
                            impure_io,
                        );
                    }
                }
                Stmt::Break { .. }
                | Stmt::Continue { .. }
                | Stmt::ObsBlock { .. }
                | Stmt::ProofBlock { .. } => {}
            }
        }
        if let Some(tail) = &block.tail_expr {
            self.collect_unhandled_effects_expr(tail, env, handled_caps, effs, impure_io);
        }
    }

    fn collect_unhandled_effects_expr(
        &self,
        expr: &Expr,
        env: &BTreeMap<String, Binding>,
        handled_caps: &BTreeSet<String>,
        effs: &mut BTreeSet<String>,
        impure_io: &mut bool,
    ) {
        match expr {
            Expr::Perform { cap, args, .. } => {
                if !handled_caps.contains(cap)
                    && let Some(eff_name) = env.get(cap).and_then(|b| b.cap_effect.as_deref())
                {
                    effs.insert(eff_name.to_string());
                    *impure_io = true;
                }
                for a in args {
                    self.collect_unhandled_effects_expr(a, env, handled_caps, effs, impure_io);
                }
            }
            Expr::Call { callee, args, .. } => {
                if matches!(callee.as_str(), "read_file" | "write_file") {
                    effs.insert("IO".to_string());
                    *impure_io = true;
                } else if matches!(callee.as_str(), "print_str" | "print_int" | "print_float") {
                    *impure_io = true;
                } else if callee == "force"
                    && let Some(a0) = args.first()
                {
                    let (fe, fio) = self.expr_lazy_purity(a0, env);
                    effs.extend(fe);
                    *impure_io |= fio;
                } else if let Some(sig) = self.fn_sigs.get(callee) {
                    for e in &sig.effects {
                        effs.insert(e.clone());
                        *impure_io = true;
                    }
                    if self.impure_io_fns.contains(callee) {
                        *impure_io = true;
                    }
                }
                for a in args {
                    self.collect_unhandled_effects_expr(a, env, handled_caps, effs, impure_io);
                }
            }
            Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
                self.collect_unhandled_effects_expr(lhs, env, handled_caps, effs, impure_io);
                self.collect_unhandled_effects_expr(rhs, env, handled_caps, effs, impure_io);
            }
            Expr::Unary { operand, .. }
            | Expr::Field { base: operand, .. }
            | Expr::Thunk { body: operand, .. }
            | Expr::Lazy { body: operand, .. }
            | Expr::Closure { body: operand, .. } => {
                self.collect_unhandled_effects_expr(operand, env, handled_caps, effs, impure_io);
            }
            Expr::Index { base, index, .. } => {
                self.collect_unhandled_effects_expr(base, env, handled_caps, effs, impure_io);
                self.collect_unhandled_effects_expr(index, env, handled_caps, effs, impure_io);
            }
            Expr::MethodCall { receiver, args, .. } => {
                self.collect_unhandled_effects_expr(receiver, env, handled_caps, effs, impure_io);
                for a in args {
                    self.collect_unhandled_effects_expr(a, env, handled_caps, effs, impure_io);
                }
            }
            Expr::Tuple(args, _) | Expr::ArrayLit(args, _) => {
                for a in args {
                    self.collect_unhandled_effects_expr(a, env, handled_caps, effs, impure_io);
                }
            }
            Expr::StructLit { fields, base, .. } => {
                if let Some(b) = base {
                    self.collect_unhandled_effects_expr(b, env, handled_caps, effs, impure_io);
                }
                for (_, v) in fields {
                    self.collect_unhandled_effects_expr(v, env, handled_caps, effs, impure_io);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.collect_unhandled_effects_expr(scrutinee, env, handled_caps, effs, impure_io);
                for a in arms {
                    if let Some(g) = &a.guard {
                        self.collect_unhandled_effects_expr(g, env, handled_caps, effs, impure_io);
                    }
                    self.collect_unhandled_effects_expr(&a.body, env, handled_caps, effs, impure_io);
                }
            }
            Expr::Region { body, .. } | Expr::Block(body) => {
                self.collect_unhandled_effects_block(body, env, handled_caps, effs, impure_io);
            }
            Expr::Provide {
                cap_name,
                clauses,
                body,
                ..
            } => {
                for c in clauses {
                    self.collect_unhandled_effects_block(&c.body, env, handled_caps, effs, impure_io);
                }
                let mut inner_handled = handled_caps.clone();
                inner_handled.insert(cap_name.clone());
                self.collect_unhandled_effects_block(body, env, &inner_handled, effs, impure_io);
            }
            _ => {}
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
            Expr::StructLit { fields, base, .. } => {
                if let Some(b) = base {
                    self.collect_expr_effects_inner(b, env, out);
                }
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
                clauses,
                body,
                ..
            } => {
                for c in clauses {
                    self.collect_expr_effects_inner(&Expr::Block(c.body.clone()), env, out);
                }
                let mut inner_env = env.clone();
                inner_env.insert(
                    cap_name.clone(),
                    Binding {
                    id: 0,
                        name: cap_name.clone(),
                        mutable: false,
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
                    min_runtime_uses: 0,
                        is_consumed: false,
                        is_secret: false,
                        declared_secret: false,
                        uniqueness_state: UniquenessState::Aliased(Span::default()),
                        alias_root: None,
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
                        | Stmt::FieldAssign { value, .. }
                        | Stmt::Return { value, .. } => {
                            self.collect_expr_effects_inner(value, env, out);
                        }
                        Stmt::Break { .. } | Stmt::Continue { .. } => {}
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
            | Expr::Lazy { .. }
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

        // 3. Derive `lexical_discharge_proved` and truthful `low_mode` from the actual checked source function AST!
        let mut mode_boundaries = Vec::with_capacity(zoom.mode_rules.len());
        for m in &zoom.mode_rules {
            let mut effective_low_mode = m.low_mode;
            let lexical_discharge_proved = if let Some(ref fn_meta) = fn_meta_opt {
                if let Some(actual_b) = fn_meta.bindings.get(&m.binding) {
                    // Anti-laundering (CertiKOS / Asymmetric Mode Collapse): a `once` or grade-1
                    // binding in the source function cannot be declared as `many` (`unique -> pure`)
                    // in a zoom rule to bypass lexical discharge verification!
                    if actual_b.mode.linearity == Linearity::Once
                        || matches!(actual_b.grade, Grade::One)
                    {
                        effective_low_mode.linearity = Linearity::Once;
                    }
                } else {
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
                low_mode: effective_low_mode,
                high_mode: m.high_mode,
                lexical_discharge_proved,
            });
        }

        // 4. Derive `outer_context_cannot_intercept` from actual checked `provide`/effect row!
        let mut effect_boundaries = Vec::with_capacity(zoom.effect_rules.len());
        for e in &zoom.effect_rules {
            let outer_context_cannot_intercept = if !e.retained_in_high {
                if let Some(ref fn_meta) = fn_meta_opt {
                    let uses_effect = fn_meta.provided_effects.contains(&e.effect)
                        || fn_meta.performed_effects.contains(&e.effect);
                    if !uses_effect {
                        self.emit(
                            "E-Zoom-UnusedEffect",
                            format!(
                                "zoom `{}` cannot collapse effect `{}` via `context_local`: source layer `{}` neither provides nor performs `{}`",
                                zoom.name, e.effect, zoom.source_layer, e.effect
                            ),
                            e.span,
                        );
                    }
                    let locally_contained = fn_meta.provided_effects.contains(&e.effect)
                        && !fn_meta.outer_effects.contains(&e.effect);
                    e.outer_context_cannot_intercept && uses_effect && locally_contained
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

/// Whether `ct_eq` can compare an `a` with a `b`. It converts nothing, so both must be stored the
/// same way.
fn ct_comparable(a: &TypeExpr, b: &TypeExpr) -> Result<(), String> {
    let (a, b) = (unwrap_refined(a), unwrap_refined(b));
    let integer = |t: &TypeExpr| matches!(t.kind, TypeKind::Int | TypeKind::Nat);
    if let (Some(x), Some(y)) = (array_elem_type(a), array_elem_type(b)) {
        return ct_comparable(&x, &y);
    }
    match (&a.kind, &b.kind) {
        (TypeKind::Tuple(xs), TypeKind::Tuple(ys)) if xs.len() == ys.len() => {
            xs.iter().zip(ys).try_for_each(|(x, y)| ct_comparable(x, y))
        }
        (TypeKind::Bool, TypeKind::Bool) | (TypeKind::String, TypeKind::String) => Ok(()),
        _ if integer(a) && integer(b) || is_int_family(a) && a.kind == b.kind => Ok(()),
        _ => Err(format!(
            "cannot compare `{}` with `{}`; it compares integers of the same type, `Bool`, `String`, and arrays and tuples of them (for a struct, compare tuples of its fields)",
            format_type_expr(a),
            format_type_expr(b)
        )),
    }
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

/// `ty` with every `secret` removed that `declassify_ct` can remove: not those a struct or enum
/// declares for its own fields, nor those a function promises.
fn declassified(ty: &TypeExpr) -> TypeExpr {
    let all = |tys: &[TypeExpr]| tys.iter().map(declassified).collect();
    let kind = match &ty.kind {
        TypeKind::Tuple(elems) => TypeKind::Tuple(all(elems)),
        TypeKind::Refined { var, base, pred } => TypeKind::Refined {
            var: var.clone(),
            base: Box::new(declassified(base)),
            pred: pred.clone(),
        },
        TypeKind::Named { name, type_args, value_indices } => TypeKind::Named {
            name: name.clone(),
            type_args: all(type_args),
            value_indices: value_indices.clone(),
        },
        kind => kind.clone(),
    };
    TypeExpr { is_secret: false, kind, ..ty.clone() }
}

fn public_bindings(env: &BTreeMap<String, Binding>) -> BTreeSet<u64> {
    env.values().filter(|b| !b.is_secret).map(|b| b.id).collect()
}

fn parts_key<T>(parts: &[T]) -> usize {
    parts.as_ptr() as usize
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
                // `T` is the argument with its mode, unless the use of `T` states another.
                let unstated = ty.mode == Mode::global_shared();
                return TypeExpr {
                    grade: ty.grade,
                    mode: if unstated { replacement.mode } else { ty.mode },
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
        TypeKind::Lazy(inner) => TypeExpr {
            grade: ty.grade,
            mode: ty.mode,
            is_secret: ty.is_secret,
            kind: TypeKind::Lazy(Box::new(subst_type(inner, subst))),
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
        } if subtype::is_array(name) => {
            type_args.first().map(|t| subtype::with_secrecy(t, subtype::hides(ty)))
        }
        _ => None,
    }
}

fn stream_elem_type(ty: &TypeExpr) -> Option<TypeExpr> {
    match &unwrap_refined(ty).kind {
        TypeKind::Named {
            name, type_args, ..
        } if name == "Stream" => Some(type_args.first().cloned().unwrap_or_else(TypeExpr::int)),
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
        TypeKind::Lazy(inner) => format!("Lazy<{}>", format_type_expr(inner)),
        TypeKind::Infer => "_".to_string(),
    }
}

fn is_non_negative_int_ty(ty: &TypeExpr) -> bool {
    matches!(
        unwrap_refined(ty).kind,
        TypeKind::Nat | TypeKind::U8 | TypeKind::U32 | TypeKind::U64 | TypeKind::Usize
    )
}

fn array_len_expr(ty: &TypeExpr) -> Option<&Expr> {
    match &unwrap_refined(ty).kind {
        TypeKind::Named {
            name,
            value_indices,
            ..
        } if matches!(name.as_str(), "Array" | "Vec" | "Seq") => value_indices.first(),
        _ => None,
    }
}

/// Follows an array variable's name in the symbol for its length. `@` keeps programs from spelling
/// it, as in [`opaque_symbol`].
const LENGTH_SYMBOL: &str = ".len@";

/// `Some` if `ty` is an array, whether or not its type says anything more.
fn array_len_or_elem(ty: &TypeExpr) -> Option<()> {
    matches!(
        &unwrap_refined(ty).kind,
        TypeKind::Named { name, .. } if matches!(name.as_str(), "Array" | "Vec" | "Seq")
    )
    .then_some(())
}

/// `v < hi`, or something stronger: the solver gives up on constants that do not fit in 64 bits.
fn below(v: LinearExpr, hi: i128) -> ArithAtom {
    ArithAtom::lt(v, LinearExpr::constant(hi.min(1 << 62)))
}

/// Whether every name in `expr` means something here: a variable in scope or a checker symbol.
fn in_scope(expr: &Expr, bound: &dyn Fn(&str) -> bool) -> bool {
    expr_free_var_names(expr).iter().all(|name| name.contains('@') || bound(name))
}

/// A type from `op`'s declaration, stated in terms of the clause's own parameter names.
fn clause_view(ty: &TypeExpr, op: &EffectOp, clause: &HandlerOpClause) -> TypeExpr {
    let names = op
        .params
        .iter()
        .zip(&clause.params)
        .map(|(o, c)| (o.name.clone(), Some(Expr::Var(c.name.clone(), c.span))))
        .collect();
    instantiate_type(ty, &names, TypePosition::Expected)
}

/// Type arguments for a value of a generic type. One that nothing determines is left open, and
/// the list is empty when none is known.
fn type_args(type_params: &[String], subst: &BTreeMap<String, TypeExpr>) -> Vec<TypeExpr> {
    if !type_params.iter().any(|p| subst.contains_key(p)) {
        return Vec::new();
    }
    let open = TypeExpr { kind: TypeKind::Infer, ..TypeExpr::unit() };
    type_params.iter().map(|p| subst.get(p).unwrap_or(&open).clone()).collect()
}

/// Declared field types at the given type arguments, or `None` if some argument is missing.
fn instantiate_fields(
    type_params: &[String],
    type_args: &[TypeExpr],
    fields: &[TypeExpr],
) -> Option<Vec<TypeExpr>> {
    if type_params.len() != type_args.len() {
        return None;
    }
    let subst = type_params.iter().cloned().zip(type_args.iter().cloned()).collect();
    Some(fields.iter().map(|f| subst_type(f, &subst)).collect())
}

/// What an integer type says about its value `sym`. An upper bound is left out: arithmetic on
/// fixed-width operands is typed at that width without a range proof, so it may not hold.
fn type_facts(sym: &str, ty: &TypeExpr, out: &mut Vec<ArithAtom>) {
    if is_non_negative_int_ty(ty) {
        out.push(ArithAtom::ge(LinearExpr::var(sym), LinearExpr::constant(0)));
    }
    let mut cur = ty;
    while let TypeKind::Refined { var, base, pred } = &cur.kind {
        if !is_float_ty(base) {
            extract_linear_conjuncts(&subst_expr_var(pred, var, sym), out);
        }
        cur = base;
    }
}

fn describe_int_type(ty: &TypeExpr) -> String {
    match &ty.kind {
        TypeKind::Refined { var, base, pred } => {
            format!("{{ {var}: {} | {pred} }}", describe_int_type(base))
        }
        _ => format_type_expr(ty),
    }
}

fn array_type_with_len(elem: Option<TypeExpr>, len: Option<Expr>) -> TypeExpr {
    TypeExpr {
        grade: Grade::Omega,
        mode: Mode::global_shared(),
        is_secret: false,
        kind: TypeKind::Named {
            name: "Array".to_string(),
            type_args: elem.into_iter().collect(),
            value_indices: len.into_iter().collect(),
        },
    }
}

/// What each callee parameter stands for at one call site. `None` marks an argument that has no
/// usable expression there.
type ParamArgs = BTreeMap<String, Option<Expr>>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TypePosition {
    /// The type is an obligation, so nothing in it may be dropped.
    Expected,
    /// The type is a fact, so any part that cannot be stated is dropped.
    Result,
}

/// Stands for an argument the solver cannot express. `@` is not a token, so no program can
/// declare a variable with this name.
fn opaque_symbol(param: &str) -> String {
    format!("{param}@")
}

/// Arguments for checking a call's parameter types, which happens in the caller's current state.
fn call_site_args(names: &[String], args: &[Expr], facts: &SmtFactEnv) -> ParamArgs {
    let linear = |arg: &Expr| lower_linear_expr(arg).is_some_and(|l| !facts.mentions_float(&l));
    names
        .iter()
        .zip(args)
        .map(|(name, arg)| (name.clone(), linear(arg).then(|| arg.clone())))
        .collect()
}

/// Arguments for a call's result type. The type outlives the call, so only literals and immutable
/// variables qualify.
fn stable_args(names: &[String], args: &[Expr], env: &BTreeMap<String, Binding>) -> ParamArgs {
    let stable = |arg: &Expr| match arg {
        Expr::Int(..) => true,
        Expr::Var(v, _) => v.ends_with(LENGTH_SYMBOL) || env.get(v).is_some_and(|b| !b.mutable),
        _ => false,
    };
    names
        .iter()
        .zip(args)
        .map(|(name, arg)| (name.clone(), stable(arg).then(|| arg.clone())))
        .collect()
}

/// Keeps what the types say about an argument that is only known by its opaque symbol.
fn record_opaque_arg(
    name: &str,
    args: &ParamArgs,
    types: [Option<&TypeExpr>; 2],
    facts: &mut Cow<'_, SmtFactEnv>,
) {
    if !matches!(args.get(name), Some(None)) {
        return;
    }
    for ty in types.into_iter().flatten() {
        if is_int_family(ty) || is_float_ty(ty) {
            record_type_smt_facts(&opaque_symbol(name), ty, facts.to_mut());
        }
    }
}

/// A function type has no parameter names, so its types must not mention them.
fn hide_param_names(
    names: &[String],
    params: &[TypeExpr],
    ret: &TypeExpr,
) -> (Vec<TypeExpr>, TypeExpr) {
    let hidden: ParamArgs = names.iter().map(|n| (n.clone(), None)).collect();
    let params = params
        .iter()
        .map(|p| instantiate_type(p, &hidden, TypePosition::Expected))
        .collect();
    (params, instantiate_type(ret, &hidden, TypePosition::Result))
}

/// A field's type is read wherever the field is used, so it forgets any length it cannot resolve:
/// `cap` in `struct S { buf: Array<Int, cap>, cap: Nat }` is not the reader's `cap`.
fn close_type(ty: &TypeExpr) -> TypeExpr {
    instantiate_type(ty, &ParamArgs::new(), TypePosition::Result)
}

/// Restates `ty` in the caller's scope: array lengths and refinement predicates that name a callee
/// parameter use the argument instead. Substitution is simultaneous and avoids capture.
fn instantiate_type(ty: &TypeExpr, args: &ParamArgs, pos: TypePosition) -> TypeExpr {
    fn instantiate_expr(expr: &Expr, args: &ParamArgs, pos: TypePosition) -> Option<Expr> {
        match expr {
            Expr::Int(..) | Expr::Bool(..) => Some(expr.clone()),
            Expr::Var(name, span) => match args.get(name) {
                Some(Some(arg)) => Some(arg.clone()),
                Some(None) if pos == TypePosition::Expected => {
                    Some(Expr::Var(opaque_symbol(name), *span))
                }
                Some(None) => None,
                None => Some(expr.clone()),
            },
            Expr::Unary { op, operand, span } => Some(Expr::Unary {
                op: *op,
                operand: Box::new(instantiate_expr(operand, args, pos)?),
                span: *span,
            }),
            Expr::Binary { op, lhs, rhs, span } => Some(Expr::Binary {
                op: *op,
                lhs: Box::new(instantiate_expr(lhs, args, pos)?),
                rhs: Box::new(instantiate_expr(rhs, args, pos)?),
                span: *span,
            }),
            _ => None,
        }
    }
    fn resolves(expr: &Expr, args: &ParamArgs) -> bool {
        expr_free_var_names(expr).iter().all(|name| args.contains_key(name))
    }
    let recur = |t: &TypeExpr| instantiate_type(t, args, pos);
    let kind = match &ty.kind {
        TypeKind::Named {
            name,
            type_args,
            value_indices,
        } => TypeKind::Named {
            name: name.clone(),
            type_args: type_args.iter().map(recur).collect(),
            // An unbound `n` means "some length", not the caller's `n`.
            value_indices: value_indices
                .iter()
                .filter(|e| resolves(e, args))
                .map(|e| instantiate_expr(e, args, pos))
                .collect::<Option<Vec<_>>>()
                .unwrap_or_default(),
        },
        TypeKind::Refined { var, base, pred } => {
            let base = recur(base);
            // Rename the binder if an argument mentions a caller variable of the same name.
            let captures = |arg: &Expr| expr_free_var_names(arg).contains(var);
            let binder = if args.values().flatten().any(captures) {
                opaque_symbol(var)
            } else {
                var.clone()
            };
            let mut inner = args.clone();
            inner.insert(var.clone(), Some(Expr::Var(binder.clone(), pred.span())));
            let pred = match instantiate_expr(pred, &inner, pos) {
                Some(pred) => pred,
                None if pos == TypePosition::Result => return base,
                // Outside the linear fragment: the solver rejects the whole predicate.
                None => (**pred).clone(),
            };
            TypeKind::Refined {
                var: binder,
                base: Box::new(base),
                pred: Box::new(pred),
            }
        }
        TypeKind::Tuple(elems) => TypeKind::Tuple(elems.iter().map(recur).collect()),
        TypeKind::Lazy(inner) => TypeKind::Lazy(Box::new(recur(inner))),
        // A function type's parameters are obligations on whoever calls it, in either position.
        TypeKind::Fn {
            closure_mode,
            params,
            ret,
            effects,
        } => TypeKind::Fn {
            closure_mode: *closure_mode,
            params: params
                .iter()
                .map(|p| instantiate_type(p, args, TypePosition::Expected))
                .collect(),
            ret: Box::new(instantiate_type(ret, args, TypePosition::Result)),
            effects: effects.clone(),
        },
        other => other.clone(),
    };
    TypeExpr { kind, ..ty.clone() }
}

pub(crate) fn subst_expr_var(expr: &Expr, from: &str, to: &str) -> Expr {
    if from == to {
        return expr.clone();
    }
    match expr {
        Expr::Var(name, span) if name == from => Expr::Var(to.to_string(), *span),
        Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
            op: *op,
            lhs: Box::new(subst_expr_var(lhs, from, to)),
            rhs: Box::new(subst_expr_var(rhs, from, to)),
            span: *span,
        },
        Expr::Unary { op, operand, span } => Expr::Unary {
            op: *op,
            operand: Box::new(subst_expr_var(operand, from, to)),
            span: *span,
        },
        Expr::Call { callee, args, span } => Expr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| subst_expr_var(a, from, to)).collect(),
            span: *span,
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
            span,
        } => Expr::MethodCall {
            receiver: Box::new(subst_expr_var(receiver, from, to)),
            method: method.clone(),
            args: args.iter().map(|a| subst_expr_var(a, from, to)).collect(),
            span: *span,
        },
        Expr::Field { base, field, span } => Expr::Field {
            base: Box::new(subst_expr_var(base, from, to)),
            field: field.clone(),
            span: *span,
        },
        Expr::Index { base, index, span } => Expr::Index {
            base: Box::new(subst_expr_var(base, from, to)),
            index: Box::new(subst_expr_var(index, from, to)),
            span: *span,
        },
        Expr::Forall {
            var,
            ty,
            body,
            span,
        } if var != from => Expr::Forall {
            var: var.clone(),
            ty: ty.clone(),
            body: Box::new(subst_expr_var(body, from, to)),
            span: *span,
        },
        _ => expr.clone(),
    }
}

fn collect_expr_free_vars_with_spans(
    expr: &Expr,
    bound: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match expr {
        Expr::Unit(_) | Expr::Int(_, _) | Expr::Float(_, _) | Expr::Bool(_, _) | Expr::Str(_, _) => {
        }
        Expr::Var(name, span) => {
            if !bound.contains(name) {
                out.push((name.clone(), *span));
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_expr_free_vars_with_spans(lhs, bound, out);
            collect_expr_free_vars_with_spans(rhs, bound, out);
        }
        Expr::Unary { operand, .. } => collect_expr_free_vars_with_spans(operand, bound, out),
        Expr::Call { args, .. }
        | Expr::Perform { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::ObsProbe { args, .. }
        | Expr::ObsDiagram { args, .. } => {
            for a in args {
                collect_expr_free_vars_with_spans(a, bound, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_free_vars_with_spans(receiver, bound, out);
            for a in args {
                collect_expr_free_vars_with_spans(a, bound, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_free_vars_with_spans(base, bound, out),
        Expr::Index { base, index, .. } => {
            collect_expr_free_vars_with_spans(base, bound, out);
            collect_expr_free_vars_with_spans(index, bound, out);
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_expr_free_vars_with_spans(b, bound, out);
            }
            for (_, v) in fields {
                collect_expr_free_vars_with_spans(v, bound, out);
            }
        }
        Expr::Forall { var, body, .. } | Expr::Exists { var, body, .. } => {
            let inserted = bound.insert(var.clone());
            collect_expr_free_vars_with_spans(body, bound, out);
            if inserted {
                bound.remove(var);
            }
        }
        Expr::Closure { params, body, .. } => {
            let mut added = Vec::new();
            for p in params {
                if bound.insert(p.name.clone()) {
                    added.push(p.name.clone());
                }
            }
            collect_expr_free_vars_with_spans(body, bound, out);
            for a in added {
                bound.remove(&a);
            }
        }
        Expr::Thunk { body, .. } | Expr::Lazy { body, .. } => {
            collect_expr_free_vars_with_spans(body, bound, out);
        }
        Expr::Match { .. } | Expr::Region { .. } | Expr::Provide { .. } | Expr::Block(_) => {}
    }
}

pub(crate) fn expr_free_var_names(expr: &Expr) -> BTreeSet<String> {
    let mut vars = Vec::new();
    collect_expr_free_vars_with_spans(expr, &mut BTreeSet::new(), &mut vars);
    vars.into_iter().map(|(n, _)| n).collect()
}

fn expr_mentions_float(expr: &Expr, smt_facts: &SmtFactEnv) -> bool {
    match expr {
        Expr::Float(_, _) => true,
        Expr::Var(name, _) => smt_facts.float_vars.contains(name),
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            expr_mentions_float(lhs, smt_facts) || expr_mentions_float(rhs, smt_facts)
        }
        Expr::Unary { operand, .. } => expr_mentions_float(operand, smt_facts),
        Expr::Call { args, .. } | Expr::Tuple(args, _) | Expr::ArrayLit(args, _) => {
            args.iter().any(|a| expr_mentions_float(a, smt_facts))
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_mentions_float(receiver, smt_facts)
                || args.iter().any(|a| expr_mentions_float(a, smt_facts))
        }
        Expr::Field { base, .. } => expr_mentions_float(base, smt_facts),
        Expr::Index { base, index, .. } => {
            expr_mentions_float(base, smt_facts) || expr_mentions_float(index, smt_facts)
        }
        Expr::Forall { body, .. } => expr_mentions_float(body, smt_facts),
        _ => false,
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
                if !is_float_ty(base) {
                    let renamed = subst_expr_var(pred, var, name);
                    extract_linear_conjuncts(&renamed, &mut facts.atoms);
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

pub(super) fn collect_assigned_vars_block(block: &Block) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    collect_assigned_vars_block_inner(block, &mut out);
    out
}

#[deny(clippy::wildcard_enum_match_arm)]
pub(super) fn collect_assigned_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. } => {}
        Expr::Block(b) | Expr::Region { body: b, .. } => {
            collect_assigned_vars_block_inner(b, out);
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                collect_assigned_vars_block_inner(&c.body, out);
            }
            collect_assigned_vars_block_inner(body, out);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_assigned_vars_expr(scrutinee, out);
            for arm in arms {
                if let Some(ref g) = arm.guard {
                    collect_assigned_vars_expr(g, out);
                }
                collect_assigned_vars_expr(&arm.body, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_assigned_vars_expr(lhs, out);
            collect_assigned_vars_expr(rhs, out);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. }
        | Expr::Forall { body: operand, .. }
        | Expr::Exists { body: operand, .. } => {
            collect_assigned_vars_expr(operand, out);
        }
        Expr::Index { base, index, .. } => {
            collect_assigned_vars_expr(base, out);
            collect_assigned_vars_expr(index, out);
        }
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => {
            for a in args {
                collect_assigned_vars_expr(a, out);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_assigned_vars_expr(receiver, out);
            for a in args {
                collect_assigned_vars_expr(a, out);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_assigned_vars_expr(b, out);
            }
            for (_, v) in fields {
                collect_assigned_vars_expr(v, out);
            }
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_assigned_vars_block_inner(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Assign { name, value, .. } => {
                out.insert(name.clone());
                collect_assigned_vars_expr(value, out);
            }
            Stmt::FieldAssign {
                target,
                field,
                value,
                ..
            } => {
                out.insert(target.clone());
                out.insert(format!("{target}.{field}"));
                collect_assigned_vars_expr(value, out);
            }
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Return { value, .. } => {
                collect_assigned_vars_expr(value, out);
            }
            Stmt::IndexAssign { index, value, .. } => {
                collect_assigned_vars_expr(index, out);
                collect_assigned_vars_expr(value, out);
            }
            Stmt::Expr { expr, .. } => {
                collect_assigned_vars_expr(expr, out);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_assigned_vars_expr(cleanup, out);
                collect_assigned_vars_block_inner(body, out);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_assigned_vars_expr(start, out);
                collect_assigned_vars_expr(end, out);
                collect_assigned_vars_block_inner(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_assigned_vars_expr(cond, out);
                collect_assigned_vars_block_inner(body, out);
            }
            Stmt::Loop { body, .. } => {
                collect_assigned_vars_block_inner(body, out);
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_assigned_vars_expr(cond, out);
                collect_assigned_vars_block_inner(then_block, out);
                if let Some(eb) = else_block {
                    collect_assigned_vars_block_inner(eb, out);
                }
            }
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::ObsBlock { .. } => {}
        }
    }
    if let Some(ref tail) = block.tail_expr {
        collect_assigned_vars_expr(tail, out);
    }
}

type VarAssignList<'a> = Vec<(&'a Expr, BTreeMap<String, &'a Expr>)>;

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_var_assigns_in_expr<'a>(
    expr: &'a Expr,
    var: &str,
    assigned: &BTreeSet<String>,
    let_defs: &BTreeMap<String, &'a Expr>,
    assigns: &mut VarAssignList<'a>,
) {
    match expr {
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. } => {}
        Expr::Block(b) | Expr::Region { body: b, .. } => {
            let mut sub_defs = let_defs.clone();
            collect_var_assigns_in_block(b, var, assigned, &mut sub_defs, assigns);
        }
        Expr::Provide { clauses, body, .. } => {
            for c in clauses {
                let mut c_defs = let_defs.clone();
                for p in &c.params {
                    c_defs.remove(&p.name);
                }
                collect_var_assigns_in_block(&c.body, var, assigned, &mut c_defs, assigns);
            }
            let mut sub_defs = let_defs.clone();
            collect_var_assigns_in_block(body, var, assigned, &mut sub_defs, assigns);
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_var_assigns_in_expr(scrutinee, var, assigned, let_defs, assigns);
            for arm in arms {
                let mut sub_defs = let_defs.clone();
                let mut bound = BTreeSet::new();
                collect_pattern_bound_vars(&arm.pattern, &mut bound);
                for b in &bound {
                    sub_defs.remove(b);
                }
                if let Some(ref g) = arm.guard {
                    collect_var_assigns_in_expr(g, var, assigned, &sub_defs, assigns);
                }
                collect_var_assigns_in_expr(&arm.body, var, assigned, &sub_defs, assigns);
            }
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_var_assigns_in_expr(lhs, var, assigned, let_defs, assigns);
            collect_var_assigns_in_expr(rhs, var, assigned, let_defs, assigns);
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. }
        | Expr::Forall { body: operand, .. }
        | Expr::Exists { body: operand, .. } => {
            collect_var_assigns_in_expr(operand, var, assigned, let_defs, assigns);
        }
        Expr::Index { base, index, .. } => {
            collect_var_assigns_in_expr(base, var, assigned, let_defs, assigns);
            collect_var_assigns_in_expr(index, var, assigned, let_defs, assigns);
        }
        Expr::Call { args, .. }
        | Expr::Tuple(args, _)
        | Expr::ArrayLit(args, _)
        | Expr::Perform { args, .. } => {
            for a in args {
                collect_var_assigns_in_expr(a, var, assigned, let_defs, assigns);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_var_assigns_in_expr(receiver, var, assigned, let_defs, assigns);
            for a in args {
                collect_var_assigns_in_expr(a, var, assigned, let_defs, assigns);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_var_assigns_in_expr(b, var, assigned, let_defs, assigns);
            }
            for (_, v) in fields {
                collect_var_assigns_in_expr(v, var, assigned, let_defs, assigns);
            }
        }
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
fn collect_var_assigns_in_block<'a>(
    block: &'a Block,
    var: &str,
    assigned: &BTreeSet<String>,
    let_defs: &mut BTreeMap<String, &'a Expr>,
    assigns: &mut VarAssignList<'a>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let {
                name,
                mutable,
                value,
                ..
            } => {
                collect_var_assigns_in_expr(value, var, assigned, let_defs, assigns);
                if !*mutable && !assigned.contains(name) {
                    let_defs.insert(name.clone(), value);
                } else {
                    let_defs.remove(name);
                }
            }
            Stmt::LetTuple {
                bindings, value, ..
            } => {
                collect_var_assigns_in_expr(value, var, assigned, let_defs, assigns);
                for b in bindings {
                    let_defs.remove(&b.name);
                }
            }
            Stmt::Assign { name, value, .. } => {
                collect_var_assigns_in_expr(value, var, assigned, let_defs, assigns);
                if name == var {
                    assigns.push((value, let_defs.clone()));
                }
                let_defs.remove(name);
            }
            Stmt::FieldAssign { target, value, .. } => {
                collect_var_assigns_in_expr(value, var, assigned, let_defs, assigns);
                let_defs.remove(target);
            }
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::ObsBlock { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                collect_var_assigns_in_expr(index, var, assigned, let_defs, assigns);
                collect_var_assigns_in_expr(value, var, assigned, let_defs, assigns);
            }
            Stmt::Return { value, .. } => {
                collect_var_assigns_in_expr(value, var, assigned, let_defs, assigns);
            }
            Stmt::Expr { expr, .. } => {
                collect_var_assigns_in_expr(expr, var, assigned, let_defs, assigns);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_var_assigns_in_expr(cleanup, var, assigned, let_defs, assigns);
                let mut sub = let_defs.clone();
                collect_var_assigns_in_block(body, var, assigned, &mut sub, assigns);
            }
            Stmt::For {
                var: loop_v,
                start,
                end,
                body,
                ..
            } => {
                collect_var_assigns_in_expr(start, var, assigned, let_defs, assigns);
                collect_var_assigns_in_expr(end, var, assigned, let_defs, assigns);
                let mut sub = let_defs.clone();
                sub.remove(loop_v);
                collect_var_assigns_in_block(body, var, assigned, &mut sub, assigns);
            }
            Stmt::While { cond, body, .. } => {
                collect_var_assigns_in_expr(cond, var, assigned, let_defs, assigns);
                let mut sub = let_defs.clone();
                collect_var_assigns_in_block(body, var, assigned, &mut sub, assigns);
            }
            Stmt::Loop { body, .. } => {
                let mut sub = let_defs.clone();
                collect_var_assigns_in_block(body, var, assigned, &mut sub, assigns);
            }
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_var_assigns_in_expr(cond, var, assigned, let_defs, assigns);
                let mut then_defs = let_defs.clone();
                collect_var_assigns_in_block(then_block, var, assigned, &mut then_defs, assigns);
                if let Some(eb) = else_block {
                    let mut else_defs = let_defs.clone();
                    collect_var_assigns_in_block(eb, var, assigned, &mut else_defs, assigns);
                }
            }
        }
    }
    if let Some(ref tail) = block.tail_expr {
        collect_var_assigns_in_expr(tail, var, assigned, let_defs, assigns);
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

fn expr_is_pre_nonneg(expr: &Expr, pre: &SmtFactEnv, assigned: &BTreeSet<String>) -> bool {
    let Some(lin) = lower_linear_expr(expr) else {
        return false;
    };
    if pre.mentions_float(&lin) {
        return false;
    }
    if !lin.coeffs.keys().all(|k| !assigned.contains(k)) {
        return false;
    }
    if lin.coeffs.is_empty() {
        return lin.constant >= 0;
    }
    let vc = RefinementVc::new(
        "loop_delta_nonneg",
        pre.build_assumptions(),
        vec![ArithAtom::ge(lin, LinearExpr::constant(0))],
    );
    matches!(OxizSolver::new().solve_vc(&vc), SmtVerdict::Verified(_))
}

fn expr_nonneg_in_loop(
    expr: &Expr,
    pre: &SmtFactEnv,
    let_defs: &BTreeMap<String, &Expr>,
    assigned: &BTreeSet<String>,
    nonneg_vars: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Int(n, _) => *n >= 0,
        Expr::Var(name, _) => {
            if let Some(def) = let_defs.get(name) {
                return expr_nonneg_in_loop(def, pre, let_defs, assigned, nonneg_vars);
            }
            if nonneg_vars.contains(name) || pre.nat_vars.contains(name) {
                return true;
            }
            expr_is_pre_nonneg(expr, pre, assigned)
        }
        Expr::Binary {
            op: BinOp::Add | BinOp::Mul,
            lhs,
            rhs,
            ..
        } => {
            expr_nonneg_in_loop(lhs, pre, let_defs, assigned, nonneg_vars)
                && expr_nonneg_in_loop(rhs, pre, let_defs, assigned, nonneg_vars)
        }
        Expr::Binary {
            op: BinOp::Rem | BinOp::Div,
            lhs,
            rhs,
            ..
        } => {
            matches!(rhs.as_ref(), Expr::Int(c, _) if *c > 0)
                && expr_nonneg_in_loop(lhs, pre, let_defs, assigned, nonneg_vars)
        }
        _ => expr_is_pre_nonneg(expr, pre, assigned),
    }
}

fn is_monotone_non_decreasing(
    var: &str,
    expr: &Expr,
    init_nonneg: bool,
    pre: &SmtFactEnv,
    let_defs: &BTreeMap<String, &Expr>,
    assigned: &BTreeSet<String>,
    nonneg_vars: &BTreeSet<String>,
) -> bool {
    if let Expr::Var(alias, _) = expr
        && let Some(def) = let_defs.get(alias)
    {
        return is_monotone_non_decreasing(
            var,
            def,
            init_nonneg,
            pre,
            let_defs,
            assigned,
            nonneg_vars,
        );
    }
    if let Some(lin) = lower_linear_expr(expr)
        && let Some(&coeff) = lin.coeffs.get(var)
    {
        // `var + delta` where `delta` is loop-invariant (not shadowed in `let_defs`) and proven `>= 0` in `pre`
        if coeff == 1 {
            let mut delta = lin.clone();
            delta.coeffs.remove(var);
            if delta.coeffs.is_empty() {
                return delta.constant >= 0;
            }
            let no_local_shadow = delta.coeffs.keys().all(|k| !let_defs.contains_key(k));
            if no_local_shadow
                && delta.coeffs.keys().all(|k| !assigned.contains(k))
                && !pre.mentions_float(&delta)
            {
                let vc = RefinementVc::new(
                    "loop_step_nonneg",
                    pre.build_assumptions(),
                    vec![ArithAtom::ge(delta, LinearExpr::constant(0))],
                );
                if matches!(OxizSolver::new().solve_vc(&vc), SmtVerdict::Verified(_)) {
                    return true;
                }
            }
        }
        // `k * var + delta` with `k >= 1`, `init >= 0`, and `delta >= 0`
        if coeff >= 1 && init_nonneg {
            let mut delta = lin.clone();
            delta.coeffs.remove(var);
            if delta.coeffs.is_empty() && delta.constant >= 0 {
                return true;
            }
        }
    }
    // Structural cases: `var + nonneg_expr`, `var * k + nonneg_expr`, etc.
    if let Expr::Binary {
        op: BinOp::Add,
        lhs,
        rhs,
        ..
    } = expr
    {
        if is_monotone_non_decreasing(
            var,
            lhs,
            init_nonneg,
            pre,
            let_defs,
            assigned,
            nonneg_vars,
        ) && expr_nonneg_in_loop(rhs, pre, let_defs, assigned, nonneg_vars)
        {
            return true;
        }
        if is_monotone_non_decreasing(
            var,
            rhs,
            init_nonneg,
            pre,
            let_defs,
            assigned,
            nonneg_vars,
        ) && expr_nonneg_in_loop(lhs, pre, let_defs, assigned, nonneg_vars)
        {
            return true;
        }
    }
    if init_nonneg
        && let Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
            ..
        } = expr
    {
        let left_is_var = matches!(lhs.as_ref(), Expr::Var(v, _) if v == var);
        let right_is_var = matches!(rhs.as_ref(), Expr::Var(v, _) if v == var);
        if (left_is_var && matches!(rhs.as_ref(), Expr::Int(k, _) if *k >= 1))
            || (right_is_var && matches!(lhs.as_ref(), Expr::Int(k, _) if *k >= 1))
        {
            return true;
        }
    }
    false
}

/// Widens pre-loop SMT facts safely for a loop body: drops exact equalities for loop-mutated
/// variables while preserving sound inductive upper/lower bounds from monotone updates.
/// Returns `(widened_body_env, inductive_bounds)` where `inductive_bounds` remain sound after loop exit.
fn widen_smt_for_loop(
    pre: &SmtFactEnv,
    loop_cond: Option<&Expr>,
    body: &Block,
    assigned: &BTreeSet<String>,
) -> (SmtFactEnv, Vec<ArithAtom>) {
    let mut widened = pre.clone();
    let mut inductive_bounds = Vec::new();
    let mut nonneg_vars: BTreeSet<String> = pre.nat_vars.clone();

    // Pass 1: identify loop-assigned variables that inductively preserve `>= 0` (e.g. `v = v / 2` from `v >= 0`).
    for v in assigned {
        if let Some(init_expr) = pre.var_init.get(v) {
            let init_is_invariant = init_expr.coeffs.keys().all(|k| !assigned.contains(k));
            let init_nonneg = init_is_invariant
                && !pre.mentions_float(init_expr)
                && matches!(
                    OxizSolver::new().solve_vc(&RefinementVc::new(
                        "loop_init_nonneg",
                        pre.build_assumptions(),
                        vec![ArithAtom::ge(init_expr.clone(), LinearExpr::constant(0))],
                    )),
                    SmtVerdict::Verified(_)
                );
            if init_nonneg {
                let mut let_defs = BTreeMap::new();
                let mut assigns = Vec::new();
                collect_var_assigns_in_block(body, v, assigned, &mut let_defs, &mut assigns);
                let preserves_nonneg = !assigns.is_empty()
                    && assigns.iter().all(|(rhs, _)| {
                        matches!(
                            rhs,
                            Expr::Binary {
                                op: BinOp::Div,
                                lhs,
                                rhs: div_rhs,
                                ..
                            } if matches!(lhs.as_ref(), Expr::Var(u, _) if u == v)
                                && matches!(div_rhs.as_ref(), Expr::Int(c, _) if *c > 0)
                        )
                    });
                if preserves_nonneg {
                    nonneg_vars.insert(v.clone());
                    inductive_bounds.push(ArithAtom::ge(
                        LinearExpr::var(v),
                        LinearExpr::constant(0),
                    ));
                }
            }
        }
    }

    // Pass 2: monotone non-increasing / non-decreasing inductive bounds using point-in-time `let_defs`.
    for v in assigned {
        if let Some(init_expr) = pre.var_init.get(v) {
            let init_is_invariant = init_expr.coeffs.keys().all(|k| !assigned.contains(k));
            if init_is_invariant {
                let init_nonneg = !pre.mentions_float(init_expr)
                    && matches!(
                        OxizSolver::new().solve_vc(&RefinementVc::new(
                            "loop_init_nonneg2",
                            pre.build_assumptions(),
                            vec![ArithAtom::ge(init_expr.clone(), LinearExpr::constant(0))],
                        )),
                        SmtVerdict::Verified(_)
                    );
                let mut let_defs = BTreeMap::new();
                let mut assigns = Vec::new();
                collect_var_assigns_in_block(body, v, assigned, &mut let_defs, &mut assigns);
                if !assigns.is_empty() {
                    if assigns
                        .iter()
                        .all(|(rhs, defs)| is_monotone_non_increasing(v, rhs, defs, loop_cond))
                    {
                        inductive_bounds.push(ArithAtom::le(LinearExpr::var(v), init_expr.clone()));
                    } else if assigns.iter().all(|(rhs, defs)| {
                        is_monotone_non_decreasing(
                            v,
                            rhs,
                            init_nonneg,
                            pre,
                            defs,
                            assigned,
                            &nonneg_vars,
                        )
                    }) {
                        inductive_bounds.push(ArithAtom::ge(LinearExpr::var(v), init_expr.clone()));
                    }
                }
            }
        }
        widened.invalidate_var(v);
    }
    widened.atoms.extend(inductive_bounds.iter().cloned());
    (widened, inductive_bounds)
}

/// Strengthens a disequality `lhs != rhs` into `lhs > rhs` (if `smt_facts` proves `lhs >= rhs`)
/// or `lhs < rhs` (if `smt_facts` proves `lhs <= rhs`), e.g. `n: Nat && n != 0 => n > 0`.
fn strengthen_linear_diseq(
    lhs: &Expr,
    rhs: &Expr,
    smt_facts: &SmtFactEnv,
) -> Option<ArithAtom> {
    let l = lower_linear_expr(lhs)?;
    let r = lower_linear_expr(rhs)?;
    if smt_facts.mentions_float(&l) || smt_facts.mentions_float(&r) {
        return None;
    }
    let assumptions = smt_facts.build_assumptions();
    let solver = OxizSolver::new();
    let vc_ge = RefinementVc::new(
        "diseq_ge",
        assumptions.clone(),
        vec![ArithAtom::ge(l.clone(), r.clone())],
    );
    if matches!(solver.solve_vc(&vc_ge), SmtVerdict::Verified(_)) {
        return Some(ArithAtom::gt(l, r));
    }
    let vc_le = RefinementVc::new("diseq_le", assumptions, vec![ArithAtom::le(l.clone(), r.clone())]);
    if matches!(solver.solve_vc(&vc_le), SmtVerdict::Verified(_)) {
        return Some(ArithAtom::lt(l, r));
    }
    None
}

fn extract_linear_conjuncts_with_env(
    expr: &Expr,
    smt_facts: &SmtFactEnv,
    out: &mut Vec<ArithAtom>,
) {
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            extract_linear_conjuncts_with_env(lhs, smt_facts, out);
            extract_linear_conjuncts_with_env(rhs, smt_facts, out);
        }
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
            ..
        } => {
            if let Some(atom) = strengthen_linear_diseq(lhs, rhs, smt_facts) {
                out.push(atom);
            }
        }
        _ => {
            if let Some(atom) = lower_arith_atom(expr) {
                out.push(atom);
            }
        }
    }
}

fn extract_negated_linear_conjuncts(
    expr: &Expr,
    smt_facts: &SmtFactEnv,
    out: &mut Vec<ArithAtom>,
) {
    match expr {
        // De Morgan: `!(A || B)` == `!A && !B`
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            extract_negated_linear_conjuncts(lhs, smt_facts, out);
            extract_negated_linear_conjuncts(rhs, smt_facts, out);
        }
        // Negation of `lhs == rhs` is `lhs != rhs`; strengthen via known `>=`/`<=` facts (e.g. `n: Nat && !(n == 0) => n > 0`).
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
            ..
        } => {
            if let Some(atom) = strengthen_linear_diseq(lhs, rhs, smt_facts) {
                out.push(atom);
            }
        }
        _ => {
            if let Some(neg) = negate_linear_atom(expr) {
                out.push(neg);
            }
        }
    }
}

/// The `then` and `else` blocks of the `if` that ends `block`, if it ends in one.
fn ending_branches(block: &Block) -> Option<(&Block, &Block)> {
    match (&block.tail_expr, block.stmts.last()) {
        (None, Some(Stmt::If { then_block, else_block: Some(else_block), .. })) => {
            Some((then_block, else_block))
        }
        _ => None,
    }
}

/// Whether every path through `block` ends in a value or a `return`.
fn block_yields(block: &Block) -> bool {
    block.tail_expr.is_some()
        || block_always_returns(block)
        || ending_branches(block).is_some_and(|(t, e)| block_yields(t) && block_yields(e))
}

fn collect_result_branches(block: &Block, out: &mut BTreeSet<usize>) {
    if let Some((then_block, else_block)) = ending_branches(block) {
        for branch in [then_block, else_block] {
            out.insert(std::ptr::from_ref(branch).addr());
            collect_result_branches(branch, out);
        }
    }
}

fn block_always_returns(block: &Block) -> bool {
    block.stmts.iter().any(|s| match s {
        Stmt::Return { .. } => true,
        Stmt::If {
            then_block,
            else_block: Some(eb),
            ..
        } => block_always_returns(then_block) && block_always_returns(eb),
        _ => false,
    })
}

/// Detects sound single-statement clamp patterns:
/// - `if rhs < var { var = rhs; }` or `if rhs <= var { var = rhs; }` => `var <= rhs`
/// - `if var > rhs { var = rhs; }` or `if var >= rhs { var = rhs; }` => `var <= rhs`
/// - `if var < rhs { var = rhs; }` or `if var <= rhs { var = rhs; }` => `var >= rhs`
/// - `if rhs > var { var = rhs; }` or `if rhs >= var { var = rhs; }` => `var >= rhs`
fn extract_if_clamp_atom(cond: &Expr, then_block: &Block) -> Option<ArithAtom> {
    if then_block.tail_expr.is_some() || then_block.stmts.len() != 1 {
        return None;
    }
    let Stmt::Assign { name, value, .. } = &then_block.stmts[0] else {
        return None;
    };
    let val_lin = lower_linear_expr(value)?;
    if val_lin.coeffs.contains_key(name) {
        return None;
    }
    let Expr::Binary { op, lhs, rhs, .. } = cond else {
        return None;
    };
    let l_lin = lower_linear_expr(lhs)?;
    let r_lin = lower_linear_expr(rhs)?;
    let var_lin = LinearExpr::var(name);
    match op {
        BinOp::Lt | BinOp::Le if l_lin == val_lin && r_lin == var_lin => {
            Some(ArithAtom::le(var_lin, val_lin))
        }
        BinOp::Gt | BinOp::Ge if l_lin == var_lin && r_lin == val_lin => {
            Some(ArithAtom::le(var_lin, val_lin))
        }
        BinOp::Lt | BinOp::Le if l_lin == var_lin && r_lin == val_lin => {
            Some(ArithAtom::ge(var_lin, val_lin))
        }
        BinOp::Gt | BinOp::Ge if l_lin == val_lin && r_lin == var_lin => {
            Some(ArithAtom::ge(var_lin, val_lin))
        }
        _ => None,
    }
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
        | Expr::Lazy { body: operand, .. }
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
        Expr::StructLit { fields, base, .. } => base
            .as_deref()
            .and_then(contains_string_literal)
            .or_else(|| fields.iter().find_map(|(_, v)| contains_string_literal(v))),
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
        Expr::Region { body, .. } | Expr::Block(body) => contains_string_literal_block(body),
        Expr::Provide { clauses, body, .. } => clauses
            .iter()
            .find_map(|c| contains_string_literal_block(&c.body))
            .or_else(|| contains_string_literal_block(body)),
    }
}

fn contains_string_literal_block(block: &Block) -> Option<Span> {
    for stmt in &block.stmts {
        let hit = match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => contains_string_literal(value),
            Stmt::Break { .. } | Stmt::Continue { .. } => None,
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
    contains_cap: Option<String>,
    tuple_elem_modes: Option<Vec<Mode>>,
    is_secret: bool,
}

impl ExprInfo {
    /// A value is secret if its type says so, and then its type does say so.
    fn with_known_secrecy(mut self) -> Self {
        if let Some(ty) = &mut self.ty {
            self.is_secret |= subtype::hides(ty);
            ty.is_secret = self.is_secret;
        }
        self
    }

    /// The type of this value as a component of another, where its mode is part of the type.
    fn value_type(&self) -> Option<TypeExpr> {
        self.ty.clone().map(|ty| TypeExpr { mode: self.mode, ..ty })
    }

    fn pure_exec() -> Self {
        Self {
            ty: None,
            universe: Universe::Exec,
            mode: Mode::global_shared(),
            cap_effect: None,
            contains_cap: None,
            tuple_elem_modes: None,
            is_secret: false,
        }
    }

    fn pure_exec_ty(ty: TypeExpr) -> Self {
        Self {
            ty: Some(ty),
            universe: Universe::Exec,
            mode: Mode::global_shared(),
            cap_effect: None,
            contains_cap: None,
            tuple_elem_modes: None,
            is_secret: false,
        }
    }
}

/// Classifies an expression appearing in a `Prop_0` position (`T-DependentIndex-Pure` / `T-DefEq-Pure`).
/// Returns `(term_kind, universe, has_effectful_thunk, contains_obs0_subterm)`.
fn classify_for_prop0(
    expr: &Expr,
    env: &BTreeMap<String, Binding>,
    effectful_fns: &BTreeSet<String>,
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
            let (inner_kind, inner_u, inner_te, inner_obs) =
                classify_for_prop0(body, env, effectful_fns);
            let effectful = inner_te || matches!(inner_kind, TermKind::EffectfulComp);
            let obs = inner_obs || matches!(inner_u, Universe::Obs0);
            (TermKind::PureValue, Universe::Exec, effectful, obs)
        }
        Expr::Lazy { body, .. } => {
            let (inner_kind, inner_u, inner_te, inner_obs) =
                classify_for_prop0(body, env, effectful_fns);
            let effectful = inner_te || matches!(inner_kind, TermKind::EffectfulComp);
            let obs = inner_obs || matches!(inner_u, Universe::Obs0);
            let kind = if obs {
                TermKind::ObsView
            } else if effectful {
                TermKind::EffectfulComp
            } else {
                TermKind::PureValue
            };
            (
                kind,
                if obs { Universe::Obs0 } else { Universe::Exec },
                effectful,
                obs,
            )
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => merge_prop0(
            classify_for_prop0(lhs, env, effectful_fns),
            classify_for_prop0(rhs, env, effectful_fns),
        ),
        Expr::Unary { operand, .. } => classify_for_prop0(operand, env, effectful_fns),
        Expr::Call { callee, args, .. } => {
            let base = if matches!(
                callee.as_str(),
                "read_file" | "write_file" | "print_str" | "print_int" | "print_float"
            ) || effectful_fns.contains(callee)
            {
                (TermKind::EffectfulComp, Universe::Exec, true, false)
            } else {
                (TermKind::PureValue, Universe::Exec, false, false)
            };
            args.iter()
                .map(|a| classify_for_prop0(a, env, effectful_fns))
                .fold(base, merge_prop0)
        }
        Expr::Tuple(args, _) | Expr::ArrayLit(args, _) => args
            .iter()
            .map(|a| classify_for_prop0(a, env, effectful_fns))
            .fold(
                (TermKind::PureValue, Universe::Exec, false, false),
                merge_prop0,
            ),
        Expr::StructLit { fields, base, .. } => {
            let init = base
                .as_deref()
                .map(|b| classify_for_prop0(b, env, effectful_fns))
                .unwrap_or((TermKind::PureValue, Universe::Exec, false, false));
            fields
                .iter()
                .map(|(_, v)| classify_for_prop0(v, env, effectful_fns))
                .fold(init, merge_prop0)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let mut acc = classify_for_prop0(scrutinee, env, effectful_fns);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    acc = merge_prop0(acc, classify_for_prop0(g, env, effectful_fns));
                }
                acc = merge_prop0(acc, classify_for_prop0(&arm.body, env, effectful_fns));
            }
            acc
        }
        Expr::MethodCall { receiver, args, .. } => {
            let base = classify_for_prop0(receiver, env, effectful_fns);
            args.iter()
                .map(|a| classify_for_prop0(a, env, effectful_fns))
                .fold(base, merge_prop0)
        }
        Expr::Field { base, .. } => classify_for_prop0(base, env, effectful_fns),
        Expr::Index { base, index, .. } => merge_prop0(
            classify_for_prop0(base, env, effectful_fns),
            classify_for_prop0(index, env, effectful_fns),
        ),
        Expr::Forall { body, .. } | Expr::Exists { body, .. } => {
            classify_for_prop0(body, env, effectful_fns)
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            let mut acc = (TermKind::PureValue, Universe::Exec, false, false);
            for s in &body.stmts {
                let st_res = match s {
                    Stmt::ObsBlock { .. } => (TermKind::ObsView, Universe::Obs0, false, true),
                    Stmt::ProofBlock { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {
                        (TermKind::PureValue, Universe::Exec, false, false)
                    }
                    Stmt::Let { value, .. }
                    | Stmt::LetTuple { value, .. }
                    | Stmt::Assign { value, .. }
                    | Stmt::FieldAssign { value, .. }
                    | Stmt::Return { value, .. } => classify_for_prop0(value, env, effectful_fns),
                    Stmt::IndexAssign { index, value, .. } => merge_prop0(
                        classify_for_prop0(index, env, effectful_fns),
                        classify_for_prop0(value, env, effectful_fns),
                    ),
                    Stmt::Expr { expr, .. } => classify_for_prop0(expr, env, effectful_fns),
                    Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. } => {
                        (TermKind::EffectfulComp, Universe::Exec, false, false)
                    }
                    Stmt::If {
                        cond,
                        then_block,
                        else_block,
                        ..
                    } => {
                        let c = classify_for_prop0(cond, env, effectful_fns);
                        let t =
                            classify_for_prop0(&Expr::Block(then_block.clone()), env, effectful_fns);
                        let m = merge_prop0(c, t);
                        if let Some(eb) = else_block {
                            merge_prop0(
                                m,
                                classify_for_prop0(&Expr::Block(eb.clone()), env, effectful_fns),
                            )
                        } else {
                            m
                        }
                    }
                    Stmt::Defer { cleanup, body, .. } => merge_prop0(
                        classify_for_prop0(cleanup, env, effectful_fns),
                        classify_for_prop0(&Expr::Block(body.clone()), env, effectful_fns),
                    ),
                };
                acc = merge_prop0(acc, st_res);
            }
            if let Some(tail) = &body.tail_expr {
                acc = merge_prop0(acc, classify_for_prop0(tail, env, effectful_fns));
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

fn block_calls_impure_io(block: &Block, impure_fns: &BTreeSet<String>) -> bool {
    for stmt in &block.stmts {
        let hit = match stmt {
            Stmt::ObsBlock { .. }
            | Stmt::ProofBlock { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => false,
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => expr_calls_impure_io(value, impure_fns),
            Stmt::IndexAssign { index, value, .. } => {
                expr_calls_impure_io(index, impure_fns) || expr_calls_impure_io(value, impure_fns)
            }
            Stmt::Defer { cleanup, body, .. } => {
                expr_calls_impure_io(cleanup, impure_fns)
                    || block_calls_impure_io(body, impure_fns)
            }
            Stmt::For {
                start, end, body, ..
            } => {
                expr_calls_impure_io(start, impure_fns)
                    || expr_calls_impure_io(end, impure_fns)
                    || block_calls_impure_io(body, impure_fns)
            }
            Stmt::While { cond, body, .. } => {
                expr_calls_impure_io(cond, impure_fns) || block_calls_impure_io(body, impure_fns)
            }
            Stmt::Loop { body, .. } => block_calls_impure_io(body, impure_fns),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                expr_calls_impure_io(cond, impure_fns)
                    || block_calls_impure_io(then_block, impure_fns)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| block_calls_impure_io(eb, impure_fns))
            }
        };
        if hit {
            return true;
        }
    }
    block
        .tail_expr
        .as_deref()
        .is_some_and(|t| expr_calls_impure_io(t, impure_fns))
}

fn expr_calls_impure_io(expr: &Expr, impure_fns: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(
                callee.as_str(),
                "print_str" | "print_int" | "print_float" | "read_file" | "write_file"
            ) || impure_fns.contains(callee)
                || args.iter().any(|a| expr_calls_impure_io(a, impure_fns))
        }
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            expr_calls_impure_io(lhs, impure_fns) || expr_calls_impure_io(rhs, impure_fns)
        }
        Expr::Unary { operand, .. }
        | Expr::Field { base: operand, .. }
        | Expr::Forall { body: operand, .. }
        | Expr::Exists { body: operand, .. }
        | Expr::Closure { body: operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => expr_calls_impure_io(operand, impure_fns),
        Expr::Index { base, index, .. } => {
            expr_calls_impure_io(base, impure_fns) || expr_calls_impure_io(index, impure_fns)
        }
        Expr::MethodCall { receiver, args, .. } => {
            expr_calls_impure_io(receiver, impure_fns)
                || args.iter().any(|a| expr_calls_impure_io(a, impure_fns))
        }
        Expr::Tuple(args, _) | Expr::ArrayLit(args, _) | Expr::Perform { args, .. } => {
            args.iter().any(|a| expr_calls_impure_io(a, impure_fns))
        }
        Expr::StructLit { fields, base, .. } => {
            base.as_deref()
                .is_some_and(|b| expr_calls_impure_io(b, impure_fns))
                || fields
                    .iter()
                    .any(|(_, v)| expr_calls_impure_io(v, impure_fns))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_calls_impure_io(scrutinee, impure_fns)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_calls_impure_io(g, impure_fns))
                        || expr_calls_impure_io(&a.body, impure_fns)
                })
        }
        Expr::Region { body, .. } | Expr::Block(body) => block_calls_impure_io(body, impure_fns),
        Expr::Provide { clauses, body, .. } => {
            clauses
                .iter()
                .any(|c| block_calls_impure_io(&c.body, impure_fns))
                || block_calls_impure_io(body, impure_fns)
        }
        Expr::Unit(_)
        | Expr::Int(_, _)
        | Expr::Float(_, _)
        | Expr::Bool(_, _)
        | Expr::Str(_, _)
        | Expr::Var(_, _)
        | Expr::ObsProbe { .. }
        | Expr::ObsDiagram { .. } => false,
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

pub(super) fn collect_free_vars(expr: &Expr, bound: &mut BTreeSet<String>, out: &mut BTreeSet<String>) {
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
        Expr::Unary { operand, .. }
        | Expr::Thunk { body: operand, .. }
        | Expr::Lazy { body: operand, .. } => {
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
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_free_vars(b, bound, out);
            }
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
        Expr::Provide {
            cap_name,
            clauses,
            body,
            ..
        } => {
            for c in clauses {
                let mut c_bound = bound.clone();
                for p in &c.params {
                    c_bound.insert(p.name.clone());
                }
                collect_free_vars_block(&c.body, &mut c_bound, out);
            }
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
            Stmt::FieldAssign { target, value, .. } => {
                if !inner_bound.contains(target) {
                    out.insert(target.clone());
                }
                collect_free_vars(value, &mut inner_bound, out);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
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

/// Identity of one arithmetic expression node for [`CheckReport::proven_no_overflow`]: source
/// position plus rendered text. Nested operations that share a start position (`a + b + c`)
/// render differently, and a node rewritten after checking (e.g. comptime folding) no longer
/// matches, which safely falls back to the trapping form.
pub fn no_overflow_key(expr: &Expr) -> String {
    let sp = expr.span();
    format!("{}:{}:{expr}", sp.line, sp.col)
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
