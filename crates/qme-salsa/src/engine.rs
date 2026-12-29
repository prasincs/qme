//! Real `salsa 0.29` Incremental Query Engine for `.qme` Modules.
//!
//! Connects directly to `qme_core::lang::{parse_program, check_program, infer_debug_zoom}`
//! via a two-tier early-cutoff Salsa query graph:
//!
//! 1. [`SourceModule`] (`#[salsa::input]`) -> [`parse_module_index`] (`#[salsa::tracked]`):
//!    Parses a `.qme` file into span-stripped canonical items + SHA-256 [`DefinitionHash`]es
//!    and live source [`Span`] locations.
//! 2. [`DefinitionInput`] (`#[salsa::input]`, keyed by `(ModulePath, DefName)`):
//!    Updated **only** when a definition's canonical SHA-256 content hash or resolved
//!    dependency list actually changes. Comment/whitespace edits and line-number shifts
//!    NEVER mutate unaffected [`DefinitionInput`]s.
//! 3. [`definition_transitive_fingerprint`] (`#[salsa::tracked]` with Salsa fixpoint
//!    `cycle_fn`/`cycle_initial` recovery for recursive & mutually recursive functions)
//!    -> [`check_definition`] -> [`build_definition_info_tree`]:
//!    Recomputes **only** edited definitions and their transitive downstream dependents,
//!    with **0 spurious recomputations** for all unaffected definitions.

use crate::canonical::{
    collect_obs_probes, extract_direct_deps, hash_canonical_item, item_kind, item_name, item_span,
    strip_spans_item,
};
use crate::infotree::{
    BindingModeInfo, DebugZoomProjection, DefCheckSummary, DefInfoTree, DefKey, DefKind,
    ModuleInfoTree,
};
use crate::{DefinitionHash, InfoNode};
use qme_core::lang::ast::{Item, Program, Span};
use qme_core::lang::{CheckReport, Diagnostic, parse_program};
use qme_core::modes::Mode;
use qme_core::qtt::Grade;
use salsa::{EventKind, Setter};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// Explicit execution and Salsa memoization telemetry counters.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct QueryExecutionStats {
    pub parse_module_counts: BTreeMap<String, u64>,
    pub check_def_counts: BTreeMap<DefKey, u64>,
    pub infotree_def_counts: BTreeMap<DefKey, u64>,
    pub salsa_will_execute_events: u64,
    pub salsa_validated_memo_events: u64,
}

impl QueryExecutionStats {
    pub fn parse_count(&self, module_path: &str) -> u64 {
        self.parse_module_counts
            .get(module_path)
            .copied()
            .unwrap_or(0)
    }

    pub fn check_count(&self, module_path: &str, def_name: &str) -> u64 {
        self.check_def_counts
            .get(&DefKey::new(module_path, def_name))
            .copied()
            .unwrap_or(0)
    }

    pub fn infotree_count(&self, module_path: &str, def_name: &str) -> u64 {
        self.infotree_def_counts
            .get(&DefKey::new(module_path, def_name))
            .copied()
            .unwrap_or(0)
    }

    pub fn total_check_count_for_module(&self, module_path: &str) -> u64 {
        self.check_def_counts
            .iter()
            .filter(|(k, _)| k.module_path == module_path)
            .map(|(_, v)| *v)
            .sum()
    }

    pub fn total_infotree_count_for_module(&self, module_path: &str) -> u64 {
        self.infotree_def_counts
            .iter()
            .filter(|(k, _)| k.module_path == module_path)
            .map(|(_, v)| *v)
            .sum()
    }
}

/// Salsa database trait providing Core-QME query execution hooks.
#[salsa::db]
pub trait Db: salsa::Database {
    fn record_parse_exec(&self, module_path: &str);
    fn record_check_exec(&self, module_path: &str, def_name: &str);
    fn record_infotree_exec(&self, module_path: &str, def_name: &str);
}

/// Concrete `salsa 0.29` database implementation with event & per-query telemetry.
#[salsa::db]
#[derive(Clone)]
pub struct SalsaEngineDb {
    storage: salsa::Storage<Self>,
    stats: Arc<Mutex<QueryExecutionStats>>,
}

impl Default for SalsaEngineDb {
    fn default() -> Self {
        Self::new()
    }
}

impl SalsaEngineDb {
    pub fn new() -> Self {
        let stats = Arc::new(Mutex::new(QueryExecutionStats::default()));
        let event_stats = Arc::clone(&stats);
        let storage = salsa::Storage::new(Some(Box::new(move |event| {
            if let Ok(mut guard) = event_stats.lock() {
                match event.kind {
                    EventKind::WillExecute { .. } => {
                        guard.salsa_will_execute_events += 1;
                    }
                    EventKind::DidValidateMemoizedValue { .. } => {
                        guard.salsa_validated_memo_events += 1;
                    }
                    _ => {}
                }
            }
        })));
        Self { storage, stats }
    }

    pub fn stats_snapshot(&self) -> QueryExecutionStats {
        self.stats
            .lock()
            .map(|g| g.clone())
            .unwrap_or_default()
    }
}

#[salsa::db]
impl salsa::Database for SalsaEngineDb {}

#[salsa::db]
impl Db for SalsaEngineDb {
    fn record_parse_exec(&self, module_path: &str) {
        if let Ok(mut guard) = self.stats.lock() {
            *guard
                .parse_module_counts
                .entry(module_path.to_string())
                .or_insert(0) += 1;
        }
    }

    fn record_check_exec(&self, module_path: &str, def_name: &str) {
        if let Ok(mut guard) = self.stats.lock() {
            *guard
                .check_def_counts
                .entry(DefKey::new(module_path, def_name))
                .or_insert(0) += 1;
        }
    }

    fn record_infotree_exec(&self, module_path: &str, def_name: &str) {
        if let Ok(mut guard) = self.stats.lock() {
            *guard
                .infotree_def_counts
                .entry(DefKey::new(module_path, def_name))
                .or_insert(0) += 1;
        }
    }
}

/// Salsa input holding a raw `.qme` module's path and source text.
#[salsa::input]
pub struct SourceModule {
    #[returns(ref)]
    pub path: String,
    #[returns(ref)]
    pub source: String,
}

/// Salsa input holding a single canonical top-level definition keyed by `(ModulePath, DefName)`.
///
/// Deliberately excludes raw source [`Span`] so comment/whitespace edits and line shifts
/// above a definition NEVER mutate this input or invalidate downstream Salsa memos.
#[salsa::input]
pub struct DefinitionInput {
    #[returns(ref)]
    pub module_path: String,
    #[returns(ref)]
    pub def_name: String,
    #[returns(copy)]
    pub def_kind: DefKind,
    #[returns(ref)]
    pub content_hash: DefinitionHash,
    #[returns(ref)]
    pub canonical_item: Item,
    #[returns(ref)]
    pub direct_dep_names: Vec<String>,
    #[returns(ref)]
    pub dep_inputs: Vec<DefinitionInput>,
}

/// Parsed snapshot of one top-level item inside a `.qme` module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedDefEntry {
    pub def_name: String,
    pub def_kind: DefKind,
    pub span: Span,
    pub content_hash: DefinitionHash,
    pub canonical_item: Item,
    pub direct_dep_names: Vec<String>,
}

/// Result of parsing a [`SourceModule`] via `qme_core::lang::parse_program`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedModuleIndex {
    pub parse_error: Option<Diagnostic>,
    pub expected_errors: Vec<String>,
    pub duplicate_diagnostics: Vec<Diagnostic>,
    pub defs: Vec<ParsedDefEntry>,
    pub spans: BTreeMap<String, Span>,
}

/// Tracked Salsa query: parses a `.qme` [`SourceModule`] into canonical, span-stripped
/// per-definition entries and live [`Span`] locations.
#[salsa::tracked(returns(ref))]
pub fn parse_module_index(db: &dyn Db, module: SourceModule) -> ParsedModuleIndex {
    let module_path = module.path(db);
    db.record_parse_exec(module_path);

    match parse_program(module.source(db)) {
        Ok(program) => {
            let mut defs = Vec::with_capacity(program.items.len());
            let mut spans = BTreeMap::new();
            let mut duplicate_diagnostics = Vec::new();
            let mut seen_names = BTreeMap::<String, usize>::new();

            for item in &program.items {
                let raw_name = item_name(item).to_string();
                let kind = item_kind(item);
                let span = item_span(item);

                let count = seen_names.entry(raw_name.clone()).or_insert(0);
                *count += 1;
                let def_name = if *count == 1 {
                    raw_name
                } else {
                    if kind == DefKind::Effect {
                        duplicate_diagnostics.push(Diagnostic {
                            code: "E-Effect-Duplicate".to_string(),
                            message: format!("duplicate effect declaration `{raw_name}`"),
                            span,
                        });
                    }
                    format!("{raw_name}#dup{}", *count)
                };

                let canonical_item = strip_spans_item(item);
                let content_hash =
                    hash_canonical_item(module_path, kind, &def_name, &canonical_item);
                let direct_dep_names = extract_direct_deps(&canonical_item);

                spans.insert(def_name.clone(), span);
                defs.push(ParsedDefEntry {
                    def_name,
                    def_kind: kind,
                    span,
                    content_hash,
                    canonical_item,
                    direct_dep_names,
                });
            }

            ParsedModuleIndex {
                parse_error: None,
                expected_errors: program.expected_errors,
                duplicate_diagnostics,
                defs,
                spans,
            }
        }
        Err(err) => ParsedModuleIndex {
            parse_error: Some(Diagnostic {
                code: "E-Parse".to_string(),
                message: err.message,
                span: err.span,
            }),
            expected_errors: Vec::new(),
            duplicate_diagnostics: Vec::new(),
            defs: Vec::new(),
            spans: BTreeMap::new(),
        },
    }
}

/// Finite-height join-semilattice mapping every reachable dependency name to its SHA-256 hash.
///
/// Used by [`definition_transitive_fingerprint`] so cyclic/mutually recursive call graphs
/// converge deterministically in Salsa fixpoint iteration.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TransitiveFingerprint {
    pub hashes: BTreeMap<String, DefinitionHash>,
}

fn transitive_fp_initial(
    _db: &dyn Db,
    _id: salsa::Id,
    _last: Option<&TransitiveFingerprint>,
    _def: DefinitionInput,
) -> TransitiveFingerprint {
    TransitiveFingerprint::default()
}

fn transitive_fp_recover(
    _db: &dyn Db,
    _cycle: &salsa::Cycle,
    _last: &TransitiveFingerprint,
    value: TransitiveFingerprint,
    _def: DefinitionInput,
) -> TransitiveFingerprint {
    value
}

/// Cycle-safe Salsa tracked query computing the transitive dependency hash closure of `def`.
#[salsa::tracked(
    returns(ref),
    cycle_fn = transitive_fp_recover,
    cycle_initial = transitive_fp_initial
)]
pub fn definition_transitive_fingerprint(
    db: &dyn Db,
    def: DefinitionInput,
) -> TransitiveFingerprint {
    let mut hashes = BTreeMap::new();
    hashes.insert(def.def_name(db).clone(), def.content_hash(db).clone());
    for dep in def.dep_inputs(db) {
        let dep_fp = definition_transitive_fingerprint(db, *dep);
        for (k, v) in &dep_fp.hashes {
            hashes.insert(k.clone(), v.clone());
        }
    }
    TransitiveFingerprint { hashes }
}

/// Tracked Salsa query: statically checks a single `.qme` definition via `qme_core::lang::check_program`,
/// depending strictly on `def` and its resolved intra-module dependencies.
#[salsa::tracked(returns(ref))]
pub fn check_definition(db: &dyn Db, def: DefinitionInput) -> DefCheckSummary {
    let module_path = def.module_path(db).clone();
    let def_name = def.def_name(db).clone();
    let def_kind = def.def_kind(db);
    let content_hash = def.content_hash(db).clone();

    db.record_check_exec(&module_path, &def_name);

    // Register Salsa dependency edges on all transitive downstream dependencies.
    let deps = def.dep_inputs(db);
    for dep in deps {
        let _ = definition_transitive_fingerprint(db, *dep);
    }

    let item = def.canonical_item(db).clone();

    let (report, skip_dep_diags) = match def_kind {
        DefKind::Fn => {
            let mut items = Vec::new();
            for dep in deps {
                match dep.def_kind(db) {
                    DefKind::Effect | DefKind::Struct | DefKind::Enum | DefKind::ExternFn => {
                        items.push(dep.canonical_item(db).clone());
                    }
                    DefKind::Fn => {
                        if let Item::Fn(df) = dep.canonical_item(db) {
                            items.push(Item::ExternFn(qme_core::lang::ast::ExternFnDecl {
                                name: df.name.clone(),
                                params: df.params.clone(),
                                ret_ty: df.ret_ty.clone(),
                                effects: df.effects.clone(),
                                span: df.span,
                            }));
                        }
                    }
                    _ => {}
                }
            }
            items.push(item);
            let prog = Program {
                items,
                expected_errors: Vec::new(),
            };
            (qme_core::lang::check_program(&prog), 0usize)
        }
        DefKind::ExternFn => {
            let mut items = Vec::new();
            for dep in deps {
                if matches!(
                    dep.def_kind(db),
                    DefKind::Effect | DefKind::Struct | DefKind::Enum
                ) {
                    items.push(dep.canonical_item(db).clone());
                }
            }
            items.push(item);
            let prog = Program {
                items,
                expected_errors: Vec::new(),
            };
            (qme_core::lang::check_program(&prog), 0usize)
        }
        DefKind::Zoom => {
            let mut dep_items = Vec::new();
            let mut seen_names = std::collections::BTreeSet::new();
            for dep in deps {
                let dname = dep.def_name(db).clone();
                if matches!(
                    dep.def_kind(db),
                    DefKind::Effect
                        | DefKind::Spec
                        | DefKind::Struct
                        | DefKind::Enum
                        | DefKind::ExternFn
                        | DefKind::Fn
                        | DefKind::Zoom
                ) && seen_names.insert(dname)
                {
                    if dep.def_kind(db) == DefKind::Fn {
                        for sub in dep.dep_inputs(db) {
                            let sname = sub.def_name(db).clone();
                            if seen_names.insert(sname) {
                                match sub.def_kind(db) {
                                    DefKind::Effect
                                    | DefKind::Struct
                                    | DefKind::Enum
                                    | DefKind::ExternFn => {
                                        dep_items.push(sub.canonical_item(db).clone());
                                    }
                                    DefKind::Fn => {
                                        if let Item::Fn(sf) = sub.canonical_item(db) {
                                            dep_items.push(Item::ExternFn(
                                                qme_core::lang::ast::ExternFnDecl {
                                                    name: sf.name.clone(),
                                                    params: sf.params.clone(),
                                                    ret_ty: sf.ret_ty.clone(),
                                                    effects: sf.effects.clone(),
                                                    span: sf.span,
                                                },
                                            ));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    dep_items.push(dep.canonical_item(db).clone());
                }
            }
            let dep_diag_count = if dep_items.is_empty() {
                0
            } else {
                qme_core::lang::check_program(&Program {
                    items: dep_items.clone(),
                    expected_errors: Vec::new(),
                })
                .diagnostics
                .len()
            };
            dep_items.push(item);
            let prog = Program {
                items: dep_items,
                expected_errors: Vec::new(),
            };
            (qme_core::lang::check_program(&prog), dep_diag_count)
        }
        DefKind::ZoomChain => {
            let mut dep_items = Vec::new();
            let mut seen_names = std::collections::BTreeSet::new();
            for dep in deps {
                if dep.def_kind(db) == DefKind::Zoom {
                    for sub in dep.dep_inputs(db) {
                        let sname = sub.def_name(db).clone();
                        if seen_names.insert(sname) {
                            dep_items.push(sub.canonical_item(db).clone());
                        }
                    }
                    let dname = dep.def_name(db).clone();
                    if seen_names.insert(dname) {
                        dep_items.push(dep.canonical_item(db).clone());
                    }
                }
            }
            let dep_diag_count = if dep_items.is_empty() {
                0
            } else {
                qme_core::lang::check_program(&Program {
                    items: dep_items.clone(),
                    expected_errors: Vec::new(),
                })
                .diagnostics
                .len()
            };
            dep_items.push(item);
            let prog = Program {
                items: dep_items,
                expected_errors: Vec::new(),
            };
            (qme_core::lang::check_program(&prog), dep_diag_count)
        }
        DefKind::Effect | DefKind::Spec | DefKind::Struct | DefKind::Enum => {
            let prog = Program {
                items: vec![item],
                expected_errors: Vec::new(),
            };
            (qme_core::lang::check_program(&prog), 0usize)
        }
    };

    let diagnostics = report
        .diagnostics
        .into_iter()
        .skip(skip_dep_diags)
        .collect();
    let effect_label = if def_kind == DefKind::Effect {
        report.effects.into_iter().next()
    } else {
        None
    };
    let checked_fn = if def_kind == DefKind::Fn {
        report.functions.into_iter().next()
    } else {
        None
    };
    let verified_edge = if def_kind == DefKind::Zoom {
        report.verified_edges.into_iter().last()
    } else {
        None
    };
    let verified_chain = if def_kind == DefKind::ZoomChain {
        report.verified_chains.into_iter().next()
    } else {
        None
    };
    let debug_zoom = if def_kind == DefKind::Fn {
        report.debug_zooms.into_iter().next()
    } else {
        None
    };
    let smt_discharged = if def_kind == DefKind::Fn {
        report.smt_discharged
    } else {
        0
    };

    DefCheckSummary {
        module_path,
        def_name,
        def_kind,
        content_hash,
        diagnostics,
        effect_label,
        checked_fn,
        verified_edge,
        verified_chain,
        debug_zoom,
        smt_discharged,
    }
}

/// Tracked Salsa query: builds a rich content-addressed [`DefInfoTree`] for one `.qme`
/// definition containing SHA-256 hash, inferred debug zoom (`L0`/`L1`/`L2` + badge),
/// binding modes (`unique`/`once`/`local`), effect rows, and `Obs_0` probe markers.
#[salsa::tracked(returns(ref))]
pub fn build_definition_info_tree(db: &dyn Db, def: DefinitionInput) -> DefInfoTree {
    let module_path = def.module_path(db).clone();
    let def_name = def.def_name(db).clone();
    let def_kind = def.def_kind(db);
    let content_hash = def.content_hash(db).clone();

    db.record_infotree_exec(&module_path, &def_name);

    let summary = check_definition(db, def);
    let canonical_item = def.canonical_item(db);
    let obs_probes = collect_obs_probes(canonical_item);

    let mut is_comptime = false;
    let mut binding_modes = Vec::new();
    let mut effect_row = Vec::new();
    let mut nodes = Vec::new();

    let status_str = if summary.is_ok() {
        "Checked(OK)".to_string()
    } else {
        format!("Diagnostics({})", summary.diagnostics.len())
    };

    match canonical_item {
        Item::ExternFn(ef) => {
            effect_row = ef.effects.clone();
            for p in &ef.params {
                binding_modes.push(BindingModeInfo::new(
                    p.name.clone(),
                    true,
                    p.grade,
                    p.mode,
                ));
            }
            nodes.push(InfoNode {
                symbol: ef.name.clone(),
                type_summary: "extern fn".to_string(),
                grade: Grade::Omega,
                mode: ef.ret_ty.mode,
                effect_row: effect_row.clone(),
                smt_status: status_str,
            });
        }
        Item::Fn(func) => {
            is_comptime = func.is_comptime;
            effect_row = func.effects.clone();
            if let Some(checked) = &summary.checked_fn {
                let param_count = checked.params.len();
                for (idx, (bname, grade, mode)) in checked.bindings.iter().enumerate() {
                    let is_param = idx < param_count;
                    binding_modes.push(BindingModeInfo::new(
                        bname.clone(),
                        is_param,
                        *grade,
                        *mode,
                    ));
                    nodes.push(InfoNode {
                        symbol: bname.clone(),
                        type_summary: if is_param {
                            "param".to_string()
                        } else {
                            "local".to_string()
                        },
                        grade: *grade,
                        mode: *mode,
                        effect_row: effect_row.clone(),
                        smt_status: status_str.clone(),
                    });
                }
            }
            if nodes.is_empty() {
                nodes.push(InfoNode {
                    symbol: func.name.clone(),
                    type_summary: if func.is_comptime {
                        "comptime fn".to_string()
                    } else {
                        "fn".to_string()
                    },
                    grade: Grade::Omega,
                    mode: func.ret_ty.mode,
                    effect_row: effect_row.clone(),
                    smt_status: status_str.clone(),
                });
            }
        }
        Item::Effect(eff) => {
            effect_row.push(format!("{}:{}", eff.name, eff.cfl));
            nodes.push(InfoNode {
                symbol: eff.name.clone(),
                type_summary: format!("effect({})", eff.cfl),
                grade: Grade::Omega,
                mode: Mode::global_shared(),
                effect_row: effect_row.clone(),
                smt_status: status_str.clone(),
            });
        }
        Item::Spec(spec) => {
            nodes.push(InfoNode {
                symbol: spec.name.clone(),
                type_summary: format!(
                    "spec(preds={}, invs={}, ops={})",
                    spec.predicates.len(),
                    spec.invariants.len(),
                    spec.ops.len()
                ),
                grade: Grade::Zero,
                mode: Mode::global_shared(),
                effect_row: Vec::new(),
                smt_status: status_str.clone(),
            });
        }
        Item::Struct(st) => {
            for field in &st.fields {
                binding_modes.push(BindingModeInfo::new(
                    field.name.clone(),
                    false,
                    field.ty.grade,
                    field.ty.mode,
                ));
            }
            nodes.push(InfoNode {
                symbol: st.name.clone(),
                type_summary: format!("struct(fields={})", st.fields.len()),
                grade: Grade::Omega,
                mode: Mode::global_shared(),
                effect_row: Vec::new(),
                smt_status: status_str.clone(),
            });
        }
        Item::Enum(en) => {
            nodes.push(InfoNode {
                symbol: en.name.clone(),
                type_summary: format!("enum(variants={})", en.variants.len()),
                grade: Grade::Omega,
                mode: Mode::global_shared(),
                effect_row: Vec::new(),
                smt_status: status_str.clone(),
            });
        }
        Item::Zoom(zoom) => {
            for er in &zoom.effect_rules {
                effect_row.push(er.effect.clone());
            }
            for mr in &zoom.mode_rules {
                binding_modes.push(BindingModeInfo::new(
                    mr.binding.clone(),
                    false,
                    Grade::One,
                    mr.low_mode,
                ));
            }
            nodes.push(InfoNode {
                symbol: zoom.name.clone(),
                type_summary: format!(
                    "zoom({} <=[{}] {})",
                    zoom.source_layer, zoom.claimed_badge, zoom.target_layer
                ),
                grade: Grade::Zero,
                mode: Mode::global_shared(),
                effect_row: effect_row.clone(),
                smt_status: status_str.clone(),
            });
        }
        Item::ZoomChain(chain) => {
            nodes.push(InfoNode {
                symbol: chain.name.clone(),
                type_summary: format!(
                    "zoom_chain(<=[{}], edges={})",
                    chain.claimed_badge,
                    chain.edges.len()
                ),
                grade: Grade::Zero,
                mode: Mode::global_shared(),
                effect_row: Vec::new(),
                smt_status: status_str.clone(),
            });
        }
    }

    let debug_zoom = summary
        .debug_zoom
        .as_ref()
        .map(DebugZoomProjection::from_inferred);

    let verified_zoom_badge = summary
        .verified_edge
        .as_ref()
        .map(|e| e.badge())
        .or_else(|| summary.verified_chain.as_ref().map(|c| c.composite_badge()));

    DefInfoTree {
        module_path,
        def_name,
        def_kind,
        span: Span::default(),
        content_hash,
        direct_deps: def.direct_dep_names(db).clone(),
        is_comptime,
        binding_modes,
        effect_row,
        debug_zoom,
        verified_zoom_badge,
        obs_probes,
        diagnostics: summary.diagnostics.clone(),
        nodes,
    }
}

/// High-level incremental Core-QME workspace database backed by `salsa 0.29`.
///
/// Manages `.qme` modules, per-definition `(ModulePath, DefName)` Salsa inputs with
/// early-cutoff content hashing, incremental `CheckReport` assembly, and rich
/// content-addressed `ModuleInfoTree` / `DefInfoTree` queries.
pub struct QmeSalsaDb {
    salsa_db: SalsaEngineDb,
    modules: BTreeMap<String, SourceModule>,
    def_inputs: BTreeMap<DefKey, DefinitionInput>,
    module_def_orders: BTreeMap<String, Vec<String>>,
    cached_check_reports: Mutex<BTreeMap<String, Arc<CheckReport>>>,
    cached_info_trees: Mutex<BTreeMap<String, Arc<ModuleInfoTree>>>,
}

impl Default for QmeSalsaDb {
    fn default() -> Self {
        Self::new()
    }
}

impl QmeSalsaDb {
    pub fn new() -> Self {
        Self {
            salsa_db: SalsaEngineDb::new(),
            modules: BTreeMap::new(),
            def_inputs: BTreeMap::new(),
            module_def_orders: BTreeMap::new(),
            cached_check_reports: Mutex::new(BTreeMap::new()),
            cached_info_trees: Mutex::new(BTreeMap::new()),
        }
    }

    /// Inserts or updates a `.qme` module's source text and reconciles per-definition
    /// Salsa inputs using span-independent SHA-256 early cutoff.
    pub fn set_module_source(&mut self, module_path: impl Into<String>, source: impl Into<String>) {
        let module_path = module_path.into();
        let source = source.into();

        let source_module = if let Some(&existing) = self.modules.get(&module_path) {
            if existing.source(&self.salsa_db) == &source {
                return;
            }
            existing.set_source(&mut self.salsa_db).to(source);
            existing
        } else {
            let input = SourceModule::new(&self.salsa_db, module_path.clone(), source);
            self.modules.insert(module_path.clone(), input);
            input
        };

        self.sync_module_definitions(&module_path, source_module);
    }

    fn sync_module_definitions(&mut self, module_path: &str, source_module: SourceModule) {
        let parsed = parse_module_index(&self.salsa_db, source_module).clone();

        let mut order = Vec::with_capacity(parsed.defs.len());
        let mut present_names = BTreeMap::<String, DefinitionInput>::new();
        let mut any_semantic_change = parsed.parse_error.is_some()
            || !parsed.duplicate_diagnostics.is_empty();

        // Pass 1: ensure every parsed definition has a Salsa `DefinitionInput` handle,
        // mutating its canonical item & hash ONLY when its SHA-256 content hash changed.
        for entry in &parsed.defs {
            let key = DefKey::new(module_path, &entry.def_name);
            order.push(entry.def_name.clone());

            let def_input = if let Some(&existing) = self.def_inputs.get(&key) {
                let hash_changed = existing.content_hash(&self.salsa_db) != &entry.content_hash;
                if hash_changed {
                    any_semantic_change = true;
                    existing
                        .set_def_kind(&mut self.salsa_db)
                        .to(entry.def_kind);
                    existing
                        .set_content_hash(&mut self.salsa_db)
                        .to(entry.content_hash.clone());
                    existing
                        .set_canonical_item(&mut self.salsa_db)
                        .to(entry.canonical_item.clone());
                }
                existing
            } else {
                any_semantic_change = true;
                let created = DefinitionInput::new(
                    &self.salsa_db,
                    module_path.to_string(),
                    entry.def_name.clone(),
                    entry.def_kind,
                    entry.content_hash.clone(),
                    entry.canonical_item.clone(),
                    Vec::new(),
                    Vec::new(),
                );
                self.def_inputs.insert(key, created);
                created
            };

            present_names.insert(entry.def_name.clone(), def_input);
        }

        // Pass 2: resolve intra-module dependency handles and mutate ONLY if deps changed.
        for entry in &parsed.defs {
            let Some(&def_input) = present_names.get(&entry.def_name) else {
                continue;
            };
            let mut resolved_names = Vec::new();
            let mut resolved_inputs = Vec::new();
            for dep_name in &entry.direct_dep_names {
                if let Some(&dep_input) = present_names.get(dep_name) {
                    resolved_names.push(dep_name.clone());
                    resolved_inputs.push(dep_input);
                }
            }

            if def_input.direct_dep_names(&self.salsa_db) != &resolved_names {
                any_semantic_change = true;
                def_input
                    .set_direct_dep_names(&mut self.salsa_db)
                    .to(resolved_names);
            }
            if def_input.dep_inputs(&self.salsa_db) != &resolved_inputs {
                any_semantic_change = true;
                def_input
                    .set_dep_inputs(&mut self.salsa_db)
                    .to(resolved_inputs);
            }
        }

        let order_changed = self.module_def_orders.get(module_path) != Some(&order);
        if order_changed {
            any_semantic_change = true;
            self.module_def_orders
                .insert(module_path.to_string(), order);
        }

        // Always invalidate cached ModuleInfoTree for the edited module (live spans may shift).
        if let Ok(mut it_cache) = self.cached_info_trees.lock() {
            it_cache.remove(module_path);
        }
        // Invalidate cached CheckReport ONLY when semantic content/order/parse status changed.
        if any_semantic_change
            && let Ok(mut chk_cache) = self.cached_check_reports.lock()
        {
            chk_cache.remove(module_path);
        }
    }

    /// Returns the ordered list of definition names currently parsed in `module_path`.
    pub fn definition_names(&self, module_path: &str) -> Vec<String> {
        self.module_def_orders
            .get(module_path)
            .cloned()
            .unwrap_or_default()
    }

    /// Returns the current SHA-256 [`DefinitionHash`] for `(module_path, def_name)`.
    pub fn definition_hash(&self, module_path: &str, def_name: &str) -> Option<DefinitionHash> {
        let input = self.def_inputs.get(&DefKey::new(module_path, def_name))?;
        Some(input.content_hash(&self.salsa_db).clone())
    }

    /// Queries the incremental [`DefCheckSummary`] for one definition.
    pub fn check_definition(&self, module_path: &str, def_name: &str) -> Option<DefCheckSummary> {
        let &input = self.def_inputs.get(&DefKey::new(module_path, def_name))?;
        Some(check_definition(&self.salsa_db, input).clone())
    }

    /// Queries the rich content-addressed [`DefInfoTree`] for one definition, attaching
    /// its current 1-indexed file [`Span`] without invalidating Salsa's memoized tree.
    pub fn definition_info_tree(&self, module_path: &str, def_name: &str) -> Option<DefInfoTree> {
        let &source_module = self.modules.get(module_path)?;
        let &input = self.def_inputs.get(&DefKey::new(module_path, def_name))?;
        let parsed = parse_module_index(&self.salsa_db, source_module);
        let span = parsed.spans.get(def_name).copied().unwrap_or_default();
        let tree = build_definition_info_tree(&self.salsa_db, input);
        Some(tree.with_span(span))
    }

    /// Incrementally checks an entire `.qme` module and returns a memoized `Arc<CheckReport>`.
    ///
    /// Untouched modules return in O(1) without cloning or iterating unaffected definitions.
    pub fn check_module_arc(&self, module_path: &str) -> Option<Arc<CheckReport>> {
        if let Ok(cache) = self.cached_check_reports.lock()
            && let Some(hit) = cache.get(module_path)
        {
            return Some(Arc::clone(hit));
        }

        let &source_module = self.modules.get(module_path)?;
        let parsed = parse_module_index(&self.salsa_db, source_module);

        let report = if let Some(parse_err) = &parsed.parse_error {
            CheckReport {
                diagnostics: vec![parse_err.clone()],
                expected_errors: Vec::new(),
                effects: Vec::new(),
                functions: Vec::new(),
                verified_edges: Vec::new(),
                verified_chains: Vec::new(),
                debug_zooms: Vec::new(),
                smt_discharged: 0,
            }
        } else {
            let mut diagnostics = parsed.duplicate_diagnostics.clone();
            let mut effects = Vec::new();
            let mut functions = Vec::new();
            let mut verified_edges = Vec::new();
            let mut verified_chains = Vec::new();
            let mut debug_zooms = Vec::new();
            let mut smt_discharged = 0usize;

            for entry in &parsed.defs {
                let key = DefKey::new(module_path, &entry.def_name);
                let Some(&def_input) = self.def_inputs.get(&key) else {
                    continue;
                };
                let summary = check_definition(&self.salsa_db, def_input);
                diagnostics.extend(summary.diagnostics.iter().cloned());
                smt_discharged += summary.smt_discharged;
                if let Some(eff) = &summary.effect_label {
                    effects.push(eff.clone());
                }
                if let Some(f) = &summary.checked_fn {
                    functions.push(f.clone());
                }
                if let Some(edge) = &summary.verified_edge {
                    verified_edges.push(edge.clone());
                }
                if let Some(chain) = &summary.verified_chain {
                    verified_chains.push(chain.clone());
                }
                if let Some(dz) = &summary.debug_zoom {
                    debug_zooms.push(dz.clone());
                }
            }

            // Preserve BTreeMap effect ordering to match `qme_core::lang::check_program`.
            effects.sort_by(|a, b| a.name.cmp(&b.name));

            CheckReport {
                diagnostics,
                expected_errors: parsed.expected_errors.clone(),
                effects,
                functions,
                verified_edges,
                verified_chains,
                debug_zooms,
                smt_discharged,
            }
        };

        let arc = Arc::new(report);
        if let Ok(mut cache) = self.cached_check_reports.lock() {
            cache.insert(module_path.to_string(), Arc::clone(&arc));
        }
        Some(arc)
    }

    /// Incrementally checks an entire `.qme` module and assembles a `qme_core::lang::CheckReport`.
    ///
    /// Unaffected definitions hit Salsa's memoized [`check_definition`] results with 0 recomputation.
    pub fn check_module(&self, module_path: &str) -> Option<CheckReport> {
        self.check_module_arc(module_path).map(|arc| (*arc).clone())
    }

    /// Incrementally computes the complete content-addressed [`ModuleInfoTree`] as a memoized `Arc`.
    ///
    /// Untouched modules return in O(1) without cloning or iterating unaffected definitions.
    pub fn module_info_tree_arc(&self, module_path: &str) -> Option<Arc<ModuleInfoTree>> {
        if let Ok(cache) = self.cached_info_trees.lock()
            && let Some(hit) = cache.get(module_path)
        {
            return Some(Arc::clone(hit));
        }

        let &source_module = self.modules.get(module_path)?;
        let parsed = parse_module_index(&self.salsa_db, source_module);

        let mut definitions = BTreeMap::new();
        let mut definition_order = Vec::with_capacity(parsed.defs.len());

        for entry in &parsed.defs {
            definition_order.push(entry.def_name.clone());
            let key = DefKey::new(module_path, &entry.def_name);
            if let Some(&def_input) = self.def_inputs.get(&key) {
                let tree = build_definition_info_tree(&self.salsa_db, def_input);
                definitions.insert(entry.def_name.clone(), tree.with_span(entry.span));
            }
        }

        let arc = Arc::new(ModuleInfoTree {
            module_path: module_path.to_string(),
            parse_error: parsed.parse_error.clone(),
            definition_order,
            definitions,
        });
        if let Ok(mut cache) = self.cached_info_trees.lock() {
            cache.insert(module_path.to_string(), Arc::clone(&arc));
        }
        Some(arc)
    }

    /// Incrementally computes the complete content-addressed [`ModuleInfoTree`] for `module_path`.
    pub fn module_info_tree(&self, module_path: &str) -> Option<ModuleInfoTree> {
        self.module_info_tree_arc(module_path)
            .map(|arc| (*arc).clone())
    }

    /// Returns a snapshot of all explicit execution counters and Salsa memoization events.
    pub fn stats(&self) -> QueryExecutionStats {
        self.salsa_db.stats_snapshot()
    }

    pub fn parse_recompute_count(&self, module_path: &str) -> u64 {
        self.stats().parse_count(module_path)
    }

    pub fn check_recompute_count(&self, module_path: &str, def_name: &str) -> u64 {
        self.stats().check_count(module_path, def_name)
    }

    pub fn infotree_recompute_count(&self, module_path: &str, def_name: &str) -> u64 {
        self.stats().infotree_count(module_path, def_name)
    }

    /// Exposes the underlying [`SalsaEngineDb`] for direct Salsa query inspection.
    pub fn raw_salsa_db(&self) -> &SalsaEngineDb {
        &self.salsa_db
    }
}
