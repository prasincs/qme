//! Real `salsa 0.29` Incremental Query Engine for `.qme` Modules.
//!
//! Connects directly to `qme_core::lang::{parse_program, check_program, infer_debug_zoom}`
//! via a two-tier early-cutoff Salsa query graph (intra-module + cross-module):
//!
//! 1. [`SourceModule`] (`#[salsa::input]`) -> [`parse_module_index`] (`#[salsa::tracked]`):
//!    Parses a `.qme` file into span-stripped canonical items, SHA-256 [`DefinitionHash`]es,
//!    live source [`Span`] locations, and cross-module `// use` / `// import` directives.
//! 2. [`DefinitionInput`] (`#[salsa::input]`, keyed by `(ModulePath, DefName)`):
//!    Updated **only** when a definition's canonical SHA-256 content hash or resolved
//!    dependency list actually changes. Comment/whitespace edits and line-number shifts
//!    NEVER mutate unaffected [`DefinitionInput`]s.
//! 3. [`SignatureInput`] (`#[salsa::input]`, keyed by `(ModulePath, DefName)`):
//!    Stores **only** the public signature (name, param count/types/modes, return type,
//!    effect row — strictly excluding function bodies) of exported items for 2-tier
//!    cross-module early cutoff. Editing a function body leaves its [`SignatureInput`]
//!    and [`ModuleInterface`] unchanged, causing **0 downstream module invalidations**.
//! 4. [`definition_transitive_fingerprint`] (`#[salsa::tracked]` with Salsa fixpoint
//!    `cycle_fn`/`cycle_initial` recovery for recursive & mutually recursive functions)
//!    -> [`check_definition`] -> [`build_definition_info_tree`]:
//!    Recomputes **only** edited definitions and their affected dependents,
//!    with **0 spurious recomputations** for all unaffected definitions.

use crate::canonical::{
    collect_obs_probes, extract_direct_deps, hash_canonical_item, item_kind, item_name, item_span,
    strip_spans_item,
};
use crate::infotree::{
    BindingModeInfo, DebugZoomProjection, DefCheckSummary, DefInfoTree, DefKey, DefKind,
    ExportedSignature, ModuleInfoTree, ModuleInterface, WorkspaceCheckSummary,
};
use crate::{DefinitionHash, InfoNode};
use qme_core::lang::ast::{
    Block, Expr, ExternFnDecl, FnDecl, Item, Program, Span, Stmt, TypeExpr, TypeKind,
};
use qme_core::lang::{CheckReport, Diagnostic, parse_program};
use qme_core::modes::Mode;
use qme_core::qtt::Grade;
use salsa::{EventKind, Setter};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

/// Deterministically parses cross-module import directives from `.qme` source headers.
///
/// Supported directives (100% backward-compatible comment headers):
/// - `// use <module_path>`
/// - `// import <module_path>`
///
/// Trailing `;` and trailing inline `// ...` comments are stripped. Multi-word prose
/// comments (such as `// use this carefully`) are ignored. Preserves declaration order
/// and deduplicates repeated entries.
pub fn parse_module_imports(source: &str) -> Vec<String> {
    let mut imports = Vec::new();
    let mut seen = BTreeSet::new();

    for line in source.lines() {
        let trimmed = line.trim();
        let Some(comment_body) = trimmed.strip_prefix("//") else {
            continue;
        };
        let body = comment_body.trim();
        let Some(after_kw) = body
            .strip_prefix("use ")
            .or_else(|| body.strip_prefix("import "))
        else {
            continue;
        };
        let after_kw = after_kw.trim();
        if after_kw.is_empty() {
            continue;
        }
        let without_trailing_comment = match after_kw.find("//") {
            Some(idx) => after_kw[..idx].trim(),
            None => after_kw,
        };
        let mut tokens = without_trailing_comment.split_whitespace();
        let Some(first) = tokens.next() else {
            continue;
        };
        // Ignore ordinary prose comments that have additional words after the first token.
        if tokens.next().is_some() {
            continue;
        }
        let module_path = first.trim_end_matches(';').trim();
        if module_path.is_empty() {
            continue;
        }
        if !module_path
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | '/' | ':'))
        {
            continue;
        }
        if seen.insert(module_path.to_string()) {
            imports.push(module_path.to_string());
        }
    }

    imports
}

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
    total_check_execs: Arc<AtomicU64>,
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
        Self {
            storage,
            stats,
            total_check_execs: Arc::new(AtomicU64::new(0)),
        }
    }

    pub fn stats_snapshot(&self) -> QueryExecutionStats {
        self.stats
            .lock()
            .map(|g| g.clone())
            .unwrap_or_default()
    }

    /// O(1) lock-free counter of total `check_definition` executions across all modules.
    pub fn total_check_execs(&self) -> u64 {
        self.total_check_execs.load(Ordering::Relaxed)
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
        self.total_check_execs.fetch_add(1, Ordering::Relaxed);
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

/// Salsa input holding ONLY the public signature of an exported declaration
/// (`fn`, `extern fn`, `struct`, `enum`, `spec`, `effect`), strictly excluding
/// function bodies and source spans.
///
/// Keyed by `(ModulePath, DefName)`. Body-only edits NEVER mutate this input,
/// enforcing 2-tier cross-module early cutoff in Salsa.
#[salsa::input]
pub struct SignatureInput {
    #[returns(ref)]
    pub module_path: String,
    #[returns(ref)]
    pub def_name: String,
    #[returns(copy)]
    pub def_kind: DefKind,
    #[returns(ref)]
    pub signature_hash: DefinitionHash,
    #[returns(ref)]
    pub interface_item: Item,
    #[returns(ref)]
    pub aux_items: Vec<Item>,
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
    #[returns(ref)]
    pub imported_sig_inputs: Vec<SignatureInput>,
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
    pub imports: Vec<String>,
    pub parse_error: Option<Diagnostic>,
    pub expected_errors: Vec<String>,
    pub duplicate_diagnostics: Vec<Diagnostic>,
    pub defs: Vec<ParsedDefEntry>,
    pub spans: BTreeMap<String, Span>,
}

/// Tracked Salsa query: parses a `.qme` [`SourceModule`] into canonical, span-stripped
/// per-definition entries, live [`Span`] locations, and cross-module import directives.
#[salsa::tracked(returns(ref))]
pub fn parse_module_index(db: &dyn Db, module: SourceModule) -> ParsedModuleIndex {
    let module_path = module.path(db);
    let source = module.source(db);
    db.record_parse_exec(module_path);

    let imports = parse_module_imports(source);

    match parse_program(source) {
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
                imports,
                parse_error: None,
                expected_errors: program.expected_errors,
                duplicate_diagnostics,
                defs,
                spans,
            }
        }
        Err(err) => ParsedModuleIndex {
            imports,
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

fn push_unique_item(items: &mut Vec<Item>, seen: &mut BTreeSet<(DefKind, String)>, candidate: Item) {
    let key = (item_kind(&candidate), item_name(&candidate).to_string());
    if seen.insert(key) {
        items.push(candidate);
    }
}

fn collect_calls_and_provides_block(
    block: &Block,
    calls: &mut BTreeSet<String>,
    provides: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::LetTuple { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::FieldAssign { value, .. }
            | Stmt::Return { value, .. }
            | Stmt::Expr { expr: value, .. } => {
                collect_calls_and_provides_expr(value, calls, provides);
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
            Stmt::IndexAssign { index, value, .. } => {
                collect_calls_and_provides_expr(index, calls, provides);
                collect_calls_and_provides_expr(value, calls, provides);
            }
            Stmt::Defer { cleanup, body, .. } => {
                collect_calls_and_provides_expr(cleanup, calls, provides);
                collect_calls_and_provides_block(body, calls, provides);
            }
            Stmt::For {
                start, end, body, ..
            } => {
                collect_calls_and_provides_expr(start, calls, provides);
                collect_calls_and_provides_expr(end, calls, provides);
                collect_calls_and_provides_block(body, calls, provides);
            }
            Stmt::While { cond, body, .. } => {
                collect_calls_and_provides_expr(cond, calls, provides);
                collect_calls_and_provides_block(body, calls, provides);
            }
            Stmt::Loop { body, .. } => collect_calls_and_provides_block(body, calls, provides),
            Stmt::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                collect_calls_and_provides_expr(cond, calls, provides);
                collect_calls_and_provides_block(then_block, calls, provides);
                if let Some(eb) = else_block {
                    collect_calls_and_provides_block(eb, calls, provides);
                }
            }
            Stmt::ProofBlock { .. } | Stmt::ObsBlock { .. } => {}
        }
    }
    if let Some(tail) = &block.tail_expr {
        collect_calls_and_provides_expr(tail, calls, provides);
    }
}

fn collect_calls_and_provides_expr(
    expr: &Expr,
    calls: &mut BTreeSet<String>,
    provides: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Binary { lhs, rhs, .. } | Expr::DefEq { lhs, rhs, .. } => {
            collect_calls_and_provides_expr(lhs, calls, provides);
            collect_calls_and_provides_expr(rhs, calls, provides);
        }
        Expr::Unary { operand, .. } => collect_calls_and_provides_expr(operand, calls, provides),
        Expr::Call { callee, args, .. } => {
            calls.insert(callee.clone());
            for a in args {
                collect_calls_and_provides_expr(a, calls, provides);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_calls_and_provides_expr(receiver, calls, provides);
            for a in args {
                collect_calls_and_provides_expr(a, calls, provides);
            }
        }
        Expr::Field { base, .. } => collect_calls_and_provides_expr(base, calls, provides),
        Expr::Index { base, index, .. } => {
            collect_calls_and_provides_expr(base, calls, provides);
            collect_calls_and_provides_expr(index, calls, provides);
        }
        Expr::Tuple(args, _) | Expr::ArrayLit(args, _) | Expr::Perform { args, .. } => {
            for a in args {
                collect_calls_and_provides_expr(a, calls, provides);
            }
        }
        Expr::StructLit { fields, base, .. } => {
            if let Some(b) = base {
                collect_calls_and_provides_expr(b, calls, provides);
            }
            for (_, v) in fields {
                collect_calls_and_provides_expr(v, calls, provides);
            }
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            collect_calls_and_provides_expr(scrutinee, calls, provides);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_calls_and_provides_expr(g, calls, provides);
                }
                collect_calls_and_provides_expr(&arm.body, calls, provides);
            }
        }
        Expr::Region { body, .. } | Expr::Block(body) => {
            collect_calls_and_provides_block(body, calls, provides);
        }
        Expr::Provide {
            effect_name,
            clauses,
            body,
            ..
        } => {
            provides.insert(effect_name.clone());
            for clause in clauses {
                collect_calls_and_provides_block(&clause.body, calls, provides);
            }
            collect_calls_and_provides_block(body, calls, provides);
        }
        Expr::Closure { body, .. }
        | Expr::Thunk { body, .. }
        | Expr::Lazy { body, .. }
        | Expr::Forall { body, .. }
        | Expr::Exists { body, .. } => {
            collect_calls_and_provides_expr(body, calls, provides);
        }
        _ => {}
    }
}

/// Checks cross-module effect-row contracts when a function calls imported `fn`/`extern fn`
/// declarations whose public signatures require effects not declared or `provide`d by the caller.
fn check_cross_module_effect_contracts(
    db: &dyn Db,
    func: &FnDecl,
    imported_sigs: &[SignatureInput],
    diagnostics: &mut Vec<Diagnostic>,
) {
    let has_effectful_import = imported_sigs.iter().any(|sig| {
        matches!(
            sig.interface_item(db),
            Item::ExternFn(ef) if !ef.effects.is_empty()
        )
    });
    if !has_effectful_import {
        return;
    }

    let mut calls = BTreeSet::new();
    let mut provides = BTreeSet::new();
    collect_calls_and_provides_block(&func.body, &mut calls, &mut provides);

    for sig in imported_sigs {
        if let Item::ExternFn(ef) = sig.interface_item(db)
            && !ef.effects.is_empty()
            && calls.contains(&ef.name)
        {
            for eff in &ef.effects {
                if !func.effects.contains(eff) && !provides.contains(eff) {
                    diagnostics.push(Diagnostic {
                        code: "E-CrossMod-SignatureMismatch".to_string(),
                        message: format!(
                            "cross-module call to `{}` (from `{}`) requires effect `{}` not declared or provided by `{}`",
                            ef.name,
                            sig.module_path(db),
                            eff,
                            func.name,
                        ),
                        span: func.span,
                    });
                }
            }
        }
    }
}

/// Tracked Salsa query: statically checks a single `.qme` definition via `qme_core::lang::check_program`,
/// depending strictly on `def`, its resolved intra-module dependencies, and its cross-module
/// imported [`SignatureInput`]s (strictly body-free for 2-tier cross-module early cutoff).
#[salsa::tracked(returns(ref))]
pub fn check_definition(db: &dyn Db, def: DefinitionInput) -> DefCheckSummary {
    let module_path = def.module_path(db).clone();
    let def_name = def.def_name(db).clone();
    let def_kind = def.def_kind(db);
    let content_hash = def.content_hash(db).clone();

    db.record_check_exec(&module_path, &def_name);

    // Register Salsa dependency edges on all transitive intra-module dependencies.
    let deps = def.dep_inputs(db);
    for dep in deps {
        let _ = definition_transitive_fingerprint(db, *dep);
    }

    // Register Salsa dependency edges on cross-module public signatures ONLY (never bodies).
    let imported_sigs = def.imported_sig_inputs(db);
    for sig in imported_sigs {
        let _ = sig.signature_hash(db);
    }

    let item = def.canonical_item(db).clone();
    let mut extra_cross_mod_diags = Vec::new();

    let (report, skip_dep_diags) = match def_kind {
        DefKind::Fn => {
            let mut items = Vec::new();
            let mut seen = BTreeSet::new();
            for dep in deps {
                match dep.def_kind(db) {
                    DefKind::Effect | DefKind::Struct | DefKind::Enum | DefKind::ExternFn => {
                        push_unique_item(&mut items, &mut seen, dep.canonical_item(db).clone());
                    }
                    DefKind::Fn => {
                        if let Item::Fn(df) = dep.canonical_item(db) {
                            push_unique_item(
                                &mut items,
                                &mut seen,
                                Item::ExternFn(ExternFnDecl {
                                    name: df.name.clone(),
                                    params: df.params.clone(),
                                    ret_ty: df.ret_ty.clone(),
                                    effects: df.effects.clone(),
                                    span: df.span,
                                }),
                            );
                        }
                    }
                    _ => {}
                }
            }
            for sig in imported_sigs {
                for aux in sig.aux_items(db) {
                    push_unique_item(&mut items, &mut seen, aux.clone());
                }
                match sig.def_kind(db) {
                    DefKind::Effect
                    | DefKind::Struct
                    | DefKind::Enum
                    | DefKind::ExternFn
                    | DefKind::Fn
                    | DefKind::Spec => {
                        push_unique_item(&mut items, &mut seen, sig.interface_item(db).clone());
                    }
                    _ => {}
                }
            }
            if !imported_sigs.is_empty()
                && let Item::Fn(ref func) = item
            {
                check_cross_module_effect_contracts(
                    db,
                    func,
                    imported_sigs,
                    &mut extra_cross_mod_diags,
                );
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
            let mut seen = BTreeSet::new();
            for dep in deps {
                if matches!(
                    dep.def_kind(db),
                    DefKind::Effect | DefKind::Struct | DefKind::Enum
                ) {
                    push_unique_item(&mut items, &mut seen, dep.canonical_item(db).clone());
                }
            }
            for sig in imported_sigs {
                for aux in sig.aux_items(db) {
                    push_unique_item(&mut items, &mut seen, aux.clone());
                }
                if matches!(
                    sig.def_kind(db),
                    DefKind::Effect | DefKind::Struct | DefKind::Enum
                ) {
                    push_unique_item(&mut items, &mut seen, sig.interface_item(db).clone());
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
            let mut seen_names = BTreeSet::new();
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
                                            dep_items.push(Item::ExternFn(ExternFnDecl {
                                                name: sf.name.clone(),
                                                params: sf.params.clone(),
                                                ret_ty: sf.ret_ty.clone(),
                                                effects: sf.effects.clone(),
                                                span: sf.span,
                                            }));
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
            for sig in imported_sigs {
                for aux in sig.aux_items(db) {
                    let aname = item_name(aux).to_string();
                    if seen_names.insert(aname) {
                        dep_items.push(aux.clone());
                    }
                }
                let sname = sig.def_name(db).clone();
                if seen_names.insert(sname) {
                    dep_items.push(sig.interface_item(db).clone());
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
            let mut seen_names = BTreeSet::new();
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
            if imported_sigs.is_empty() {
                let prog = Program {
                    items: vec![item],
                    expected_errors: Vec::new(),
                };
                (qme_core::lang::check_program(&prog), 0usize)
            } else {
                let mut dep_items = Vec::new();
                let mut seen = BTreeSet::new();
                for sig in imported_sigs {
                    if matches!(
                        sig.def_kind(db),
                        DefKind::Struct | DefKind::Enum | DefKind::Spec | DefKind::Effect
                    ) && (def_kind != DefKind::Effect || sig.def_kind(db) != DefKind::Effect)
                    {
                        push_unique_item(
                            &mut dep_items,
                            &mut seen,
                            sig.interface_item(db).clone(),
                        );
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
        }
    };

    let mut diagnostics: Vec<Diagnostic> = report
        .diagnostics
        .into_iter()
        .skip(skip_dep_diags)
        .collect();
    diagnostics.extend(extra_cross_mod_diags);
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

fn is_exported_def(def_kind: DefKind, def_name: &str) -> bool {
    !def_name.contains("#dup")
        && matches!(
            def_kind,
            DefKind::Fn
                | DefKind::ExternFn
                | DefKind::Struct
                | DefKind::Enum
                | DefKind::Spec
                | DefKind::Effect
        )
}

fn build_interface_item(canonical_item: &Item) -> Option<Item> {
    match canonical_item {
        Item::Fn(df) => Some(Item::ExternFn(ExternFnDecl {
            name: df.name.clone(),
            params: df.params.clone(),
            ret_ty: df.ret_ty.clone(),
            effects: df.effects.clone(),
            span: Span::default(),
        })),
        Item::ExternFn(_)
        | Item::Struct(_)
        | Item::Enum(_)
        | Item::Spec(_)
        | Item::Effect(_) => Some(canonical_item.clone()),
        Item::Zoom(_) | Item::ZoomChain(_) => None,
    }
}

fn hash_length_prefixed(hasher: &mut Sha256, bytes: &[u8]) {
    hasher.update((bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
    hasher.update(b"\0");
}

fn finalize_sha256_hex(hasher: Sha256) -> DefinitionHash {
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{byte:02x}");
    }
    DefinitionHash::from_raw_hex(hex)
}

/// Computes the canonical public signature hash for an exported declaration.
///
/// Covers ONLY name, declaration kind, parameter count/names/grades/modes/secretness/types,
/// return type/mode, and effect row — **strictly excluding function bodies and source spans**.
fn compute_signature_hash(
    module_path: &str,
    def_kind: DefKind,
    def_name: &str,
    canonical_item: &Item,
) -> Option<DefinitionHash> {
    if !is_exported_def(def_kind, def_name) {
        return None;
    }

    let mut hasher = Sha256::new();
    hasher.update(b"core-qme:sig-hash:v1\0");
    hash_length_prefixed(&mut hasher, module_path.as_bytes());
    hash_length_prefixed(&mut hasher, def_kind.as_str().as_bytes());
    hash_length_prefixed(&mut hasher, def_name.as_bytes());

    match canonical_item {
        Item::Fn(df) => {
            hasher.update([u8::from(df.is_comptime)]);
            hash_length_prefixed(&mut hasher, df.name.as_bytes());
            hasher.update((df.type_params.len() as u64).to_le_bytes());
            for tp in &df.type_params {
                hash_length_prefixed(&mut hasher, tp.as_bytes());
            }
            hasher.update((df.params.len() as u64).to_le_bytes());
            for p in &df.params {
                hash_length_prefixed(&mut hasher, p.name.as_bytes());
                let g = serde_json::to_string(&p.grade).unwrap_or_default();
                let m = serde_json::to_string(&p.mode).unwrap_or_default();
                let t = serde_json::to_string(&p.ty).unwrap_or_default();
                hash_length_prefixed(&mut hasher, g.as_bytes());
                hash_length_prefixed(&mut hasher, m.as_bytes());
                hasher.update([u8::from(p.is_secret)]);
                hash_length_prefixed(&mut hasher, t.as_bytes());
            }
            let ret = serde_json::to_string(&df.ret_ty).unwrap_or_default();
            hash_length_prefixed(&mut hasher, ret.as_bytes());
            hasher.update((df.effects.len() as u64).to_le_bytes());
            for eff in &df.effects {
                hash_length_prefixed(&mut hasher, eff.as_bytes());
            }
        }
        Item::ExternFn(ef) => {
            hasher.update([0u8]);
            hash_length_prefixed(&mut hasher, ef.name.as_bytes());
            hasher.update((ef.params.len() as u64).to_le_bytes());
            for p in &ef.params {
                hash_length_prefixed(&mut hasher, p.name.as_bytes());
                let g = serde_json::to_string(&p.grade).unwrap_or_default();
                let m = serde_json::to_string(&p.mode).unwrap_or_default();
                let t = serde_json::to_string(&p.ty).unwrap_or_default();
                hash_length_prefixed(&mut hasher, g.as_bytes());
                hash_length_prefixed(&mut hasher, m.as_bytes());
                hasher.update([u8::from(p.is_secret)]);
                hash_length_prefixed(&mut hasher, t.as_bytes());
            }
            let ret = serde_json::to_string(&ef.ret_ty).unwrap_or_default();
            hash_length_prefixed(&mut hasher, ret.as_bytes());
            hasher.update((ef.effects.len() as u64).to_le_bytes());
            for eff in &ef.effects {
                hash_length_prefixed(&mut hasher, eff.as_bytes());
            }
        }
        Item::Struct(_) | Item::Enum(_) | Item::Spec(_) | Item::Effect(_) => {
            let json = serde_json::to_string(canonical_item)
                .unwrap_or_else(|_| format!("{canonical_item:?}"));
            hash_length_prefixed(&mut hasher, json.as_bytes());
        }
        Item::Zoom(_) | Item::ZoomChain(_) => return None,
    }

    Some(finalize_sha256_hex(hasher))
}

fn compute_module_interface_hash(
    module_path: &str,
    signatures: &BTreeMap<String, DefinitionHash>,
) -> DefinitionHash {
    let mut hasher = Sha256::new();
    hasher.update(b"core-qme:module-interface:v1\0");
    hash_length_prefixed(&mut hasher, module_path.as_bytes());
    hasher.update((signatures.len() as u64).to_le_bytes());
    for (name, sig_hash) in signatures {
        hash_length_prefixed(&mut hasher, name.as_bytes());
        hash_length_prefixed(&mut hasher, sig_hash.as_hex().as_bytes());
    }
    finalize_sha256_hex(hasher)
}

fn collect_type_expr_refs(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match &ty.kind {
        TypeKind::Cap(eff) => {
            out.insert(eff.clone());
        }
        TypeKind::Named {
            name, type_args, ..
        } => {
            out.insert(name.clone());
            for ta in type_args {
                collect_type_expr_refs(ta, out);
            }
        }
        TypeKind::Refined { base, .. } => {
            collect_type_expr_refs(base, out);
        }
        TypeKind::Tuple(elems) => {
            for e in elems {
                collect_type_expr_refs(e, out);
            }
        }
        TypeKind::Fn {
            params,
            ret,
            effects,
            ..
        } => {
            for p in params {
                collect_type_expr_refs(p, out);
            }
            collect_type_expr_refs(ret, out);
            for eff in effects {
                out.insert(eff.clone());
            }
        }
        TypeKind::Lazy(inner) => collect_type_expr_refs(inner, out),
        _ => {}
    }
}

/// Collects same-module auxiliary `Effect`/`Struct`/`Enum`/`Spec` items referenced
/// strictly by an exported function's public signature (NEVER its body).
fn collect_signature_aux_items(
    canonical_item: &Item,
    parsed_by_name: &BTreeMap<&str, &ParsedDefEntry>,
) -> Vec<Item> {
    let mut refs = BTreeSet::new();
    match canonical_item {
        Item::Fn(df) => {
            for eff in &df.effects {
                refs.insert(eff.clone());
            }
            for p in &df.params {
                collect_type_expr_refs(&p.ty, &mut refs);
            }
            collect_type_expr_refs(&df.ret_ty, &mut refs);
        }
        Item::ExternFn(ef) => {
            for eff in &ef.effects {
                refs.insert(eff.clone());
            }
            for p in &ef.params {
                collect_type_expr_refs(&p.ty, &mut refs);
            }
            collect_type_expr_refs(&ef.ret_ty, &mut refs);
        }
        _ => return Vec::new(),
    }

    if refs.is_empty() {
        return Vec::new();
    }

    let mut aux = Vec::new();
    for r in refs {
        if let Some(dep_entry) = parsed_by_name.get(r.as_str())
            && matches!(
                dep_entry.def_kind,
                DefKind::Effect | DefKind::Struct | DefKind::Enum | DefKind::Spec
            )
        {
            aux.push(dep_entry.canonical_item.clone());
        }
    }
    aux
}

fn import_lookup_keys(raw: &str) -> Vec<String> {
    let mut keys = vec![raw.to_string()];
    if let Some(stripped) = raw.strip_suffix(".qme") {
        if !stripped.is_empty() {
            keys.push(stripped.to_string());
        }
    } else {
        keys.push(format!("{raw}.qme"));
    }
    keys
}

/// High-level incremental Core-QME workspace database backed by `salsa 0.29`.
///
/// Manages `.qme` modules, cross-module `// use` / `// import` dependency graphs,
/// per-definition `(ModulePath, DefName)` Salsa inputs with 2-tier signature/body
/// early cutoff, incremental `CheckReport` assembly, and rich content-addressed
/// `ModuleInfoTree` / `DefInfoTree` queries.
pub struct QmeSalsaDb {
    salsa_db: SalsaEngineDb,
    modules: BTreeMap<String, SourceModule>,
    def_inputs: BTreeMap<DefKey, DefinitionInput>,
    sig_inputs: BTreeMap<DefKey, SignatureInput>,
    module_def_orders: BTreeMap<String, Vec<String>>,
    module_imports: BTreeMap<String, Vec<String>>,
    reverse_imports: BTreeMap<String, BTreeSet<String>>,
    module_interfaces: BTreeMap<String, ModuleInterface>,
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
            sig_inputs: BTreeMap::new(),
            module_def_orders: BTreeMap::new(),
            module_imports: BTreeMap::new(),
            reverse_imports: BTreeMap::new(),
            module_interfaces: BTreeMap::new(),
            cached_check_reports: Mutex::new(BTreeMap::new()),
            cached_info_trees: Mutex::new(BTreeMap::new()),
        }
    }

    fn resolve_import_module_path(&self, raw_import: &str) -> Option<String> {
        if self.modules.contains_key(raw_import) {
            return Some(raw_import.to_string());
        }
        if let Some(stripped) = raw_import.strip_suffix(".qme")
            && self.modules.contains_key(stripped)
        {
            return Some(stripped.to_string());
        }
        let with_ext = format!("{raw_import}.qme");
        if self.modules.contains_key(&with_ext) {
            return Some(with_ext);
        }
        None
    }

    fn direct_importers_of(&self, module_path: &str) -> BTreeSet<String> {
        let mut importers = BTreeSet::new();
        for key in import_lookup_keys(module_path) {
            if let Some(set) = self.reverse_imports.get(&key) {
                for imp in set {
                    if imp != module_path {
                        importers.insert(imp.clone());
                    }
                }
            }
        }
        importers
    }

    fn resolve_imported_sigs_for_def(
        &self,
        direct_dep_names: &[String],
        local_names: &BTreeSet<&str>,
        imported_targets: &[String],
    ) -> Vec<SignatureInput> {
        if imported_targets.is_empty() || direct_dep_names.is_empty() {
            return Vec::new();
        }
        let mut resolved = Vec::new();
        for dep_name in direct_dep_names {
            if local_names.contains(dep_name.as_str()) {
                continue;
            }
            for target in imported_targets {
                let sig_key = DefKey::new(target, dep_name);
                if let Some(&sig_input) = self.sig_inputs.get(&sig_key) {
                    resolved.push(sig_input);
                    break;
                }
            }
        }
        resolved
    }

    fn rebind_importer_module(
        &mut self,
        importer_path: &str,
        symbol_set_delta: &BTreeSet<String>,
    ) {
        let Some(&imp_source) = self.modules.get(importer_path) else {
            return;
        };
        let imp_parsed = parse_module_index(&self.salsa_db, imp_source).clone();
        let imp_imports = self
            .module_imports
            .get(importer_path)
            .cloned()
            .unwrap_or_default();
        let imported_targets: Vec<String> = imp_imports
            .iter()
            .filter_map(|imp| self.resolve_import_module_path(imp))
            .collect();
        let local_names: BTreeSet<&str> = imp_parsed
            .defs
            .iter()
            .map(|d| d.def_name.as_str())
            .collect();

        for entry in &imp_parsed.defs {
            if !entry
                .direct_dep_names
                .iter()
                .any(|d| symbol_set_delta.contains(d))
            {
                continue;
            }
            let key = DefKey::new(importer_path, &entry.def_name);
            let Some(&def_input) = self.def_inputs.get(&key) else {
                continue;
            };
            let new_imported = self.resolve_imported_sigs_for_def(
                &entry.direct_dep_names,
                &local_names,
                &imported_targets,
            );
            if def_input.imported_sig_inputs(&self.salsa_db) != &new_imported {
                def_input
                    .set_imported_sig_inputs(&mut self.salsa_db)
                    .to(new_imported);
            }
        }
    }

    /// Inserts or updates a `.qme` module's source text and reconciles per-definition
    /// and per-signature Salsa inputs using 2-tier SHA-256 early cutoff.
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

        let mut any_semantic_change =
            parsed.parse_error.is_some() || !parsed.duplicate_diagnostics.is_empty();

        // Update cross-module import graph edges.
        let new_imports = parsed.imports.clone();
        let old_imports = self
            .module_imports
            .get(module_path)
            .cloned()
            .unwrap_or_default();
        let imports_changed = old_imports != new_imports;
        if imports_changed {
            any_semantic_change = true;
            for old_imp in &old_imports {
                for key in import_lookup_keys(old_imp) {
                    if let Some(set) = self.reverse_imports.get_mut(&key) {
                        set.remove(module_path);
                    }
                }
            }
            for new_imp in &new_imports {
                for key in import_lookup_keys(new_imp) {
                    self.reverse_imports
                        .entry(key)
                        .or_default()
                        .insert(module_path.to_string());
                }
            }
            self.module_imports
                .insert(module_path.to_string(), new_imports.clone());
        }

        let old_order = self
            .module_def_orders
            .get(module_path)
            .cloned()
            .unwrap_or_default();
        let mut order = Vec::with_capacity(parsed.defs.len());
        let mut present_names = BTreeMap::<String, DefinitionInput>::new();
        let mut changed_defs = BTreeSet::<String>::new();
        let mut type_or_effect_changed = false;

        // Pass 1: ensure every parsed definition has a Salsa `DefinitionInput` handle,
        // mutating its canonical item & hash ONLY when its SHA-256 content hash changed.
        for entry in &parsed.defs {
            let key = DefKey::new(module_path, &entry.def_name);
            order.push(entry.def_name.clone());

            let def_input = if let Some(&existing) = self.def_inputs.get(&key) {
                let hash_changed = existing.content_hash(&self.salsa_db) != &entry.content_hash;
                if hash_changed {
                    any_semantic_change = true;
                    changed_defs.insert(entry.def_name.clone());
                    if matches!(
                        entry.def_kind,
                        DefKind::Effect | DefKind::Struct | DefKind::Enum | DefKind::Spec
                    ) {
                        type_or_effect_changed = true;
                    }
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
                changed_defs.insert(entry.def_name.clone());
                if matches!(
                    entry.def_kind,
                    DefKind::Effect | DefKind::Struct | DefKind::Enum | DefKind::Spec
                ) {
                    type_or_effect_changed = true;
                }
                let created = DefinitionInput::new(
                    &self.salsa_db,
                    module_path.to_string(),
                    entry.def_name.clone(),
                    entry.def_kind,
                    entry.content_hash.clone(),
                    entry.canonical_item.clone(),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                );
                self.def_inputs.insert(key, created);
                created
            };

            present_names.insert(entry.def_name.clone(), def_input);
        }

        // Clean up deleted definitions from `def_inputs`.
        let mut def_set_changed = false;
        for old_name in &old_order {
            if !present_names.contains_key(old_name) {
                def_set_changed = true;
                any_semantic_change = true;
                let key = DefKey::new(module_path, old_name);
                if let Some(removed_def) = self.def_inputs.remove(&key)
                    && matches!(
                        removed_def.def_kind(&self.salsa_db),
                        DefKind::Effect | DefKind::Struct | DefKind::Enum | DefKind::Spec
                    )
                {
                    type_or_effect_changed = true;
                }
            }
        }
        if order.len() != old_order.len() || changed_defs.len() > old_order.len() {
            def_set_changed = true;
        }
        let order_changed = old_order != order;
        if order_changed {
            any_semantic_change = true;
            if old_order.len() != order.len() {
                def_set_changed = true;
            }
            self.module_def_orders
                .insert(module_path.to_string(), order);
        }

        // Pass 2: 2-tier public `ModuleInterface` & `SignatureInput` reconciliation.
        // Strictly excludes function bodies so body-only edits NEVER mutate `SignatureInput`
        // or invalidate downstream modules!
        let parsed_by_name: BTreeMap<&str, &ParsedDefEntry> = parsed
            .defs
            .iter()
            .map(|e| (e.def_name.as_str(), e))
            .collect();
        let old_interface_sigs = self
            .module_interfaces
            .get(module_path)
            .map(|i| i.signatures.clone())
            .unwrap_or_default();
        let old_interface_hash = self
            .module_interfaces
            .get(module_path)
            .map(|i| i.interface_hash.clone());

        let mut new_signatures = BTreeMap::<String, DefinitionHash>::new();
        let mut added_symbols = BTreeSet::<String>::new();
        let mut modified_symbols = BTreeSet::<String>::new();
        let mut removed_symbols = BTreeSet::<String>::new();

        for entry in &parsed.defs {
            if !is_exported_def(entry.def_kind, &entry.def_name) {
                continue;
            }
            let sig_key = DefKey::new(module_path, &entry.def_name);

            // Fast path: if this definition's content hash and all module types/effects are
            // unchanged and its `SignatureInput` already exists, its public signature is
            // mathematically guaranteed to be unchanged — O(1) reuse without re-hashing!
            if !changed_defs.contains(&entry.def_name)
                && !type_or_effect_changed
                && let Some(&existing_sig) = self.sig_inputs.get(&sig_key)
            {
                new_signatures.insert(
                    entry.def_name.clone(),
                    existing_sig.signature_hash(&self.salsa_db).clone(),
                );
                continue;
            }

            let Some(sig_hash) = compute_signature_hash(
                module_path,
                entry.def_kind,
                &entry.def_name,
                &entry.canonical_item,
            ) else {
                continue;
            };
            let aux_items = collect_signature_aux_items(&entry.canonical_item, &parsed_by_name);

            new_signatures.insert(entry.def_name.clone(), sig_hash.clone());

            if let Some(&existing_sig) = self.sig_inputs.get(&sig_key) {
                let sig_changed = existing_sig.signature_hash(&self.salsa_db) != &sig_hash
                    || existing_sig.def_kind(&self.salsa_db) != entry.def_kind
                    || existing_sig.aux_items(&self.salsa_db) != &aux_items;
                if sig_changed {
                    if let Some(interface_item) = build_interface_item(&entry.canonical_item) {
                        existing_sig
                            .set_def_kind(&mut self.salsa_db)
                            .to(entry.def_kind);
                        existing_sig
                            .set_signature_hash(&mut self.salsa_db)
                            .to(sig_hash);
                        existing_sig
                            .set_interface_item(&mut self.salsa_db)
                            .to(interface_item);
                        existing_sig.set_aux_items(&mut self.salsa_db).to(aux_items);
                    }
                    modified_symbols.insert(entry.def_name.clone());
                }
            } else if let Some(interface_item) = build_interface_item(&entry.canonical_item) {
                let created_sig = SignatureInput::new(
                    &self.salsa_db,
                    module_path.to_string(),
                    entry.def_name.clone(),
                    entry.def_kind,
                    sig_hash,
                    interface_item,
                    aux_items,
                );
                self.sig_inputs.insert(sig_key, created_sig);
                added_symbols.insert(entry.def_name.clone());
            }
        }

        for old_sym in old_interface_sigs.keys() {
            if !new_signatures.contains_key(old_sym) {
                self.sig_inputs.remove(&DefKey::new(module_path, old_sym));
                removed_symbols.insert(old_sym.clone());
            }
        }

        let new_interface_hash = compute_module_interface_hash(module_path, &new_signatures);
        let interface_changed = old_interface_hash.as_ref() != Some(&new_interface_hash)
            || !added_symbols.is_empty()
            || !modified_symbols.is_empty()
            || !removed_symbols.is_empty();

        if interface_changed || !self.module_interfaces.contains_key(module_path) {
            let mut items = BTreeMap::new();
            for (sym_name, sig_hash) in &new_signatures {
                if let Some(&sig_input) = self.sig_inputs.get(&DefKey::new(module_path, sym_name)) {
                    items.insert(
                        sym_name.clone(),
                        ExportedSignature {
                            def_name: sym_name.clone(),
                            def_kind: sig_input.def_kind(&self.salsa_db),
                            signature_hash: sig_hash.clone(),
                            interface_item: sig_input.interface_item(&self.salsa_db).clone(),
                        },
                    );
                }
            }
            self.module_interfaces.insert(
                module_path.to_string(),
                ModuleInterface {
                    module_path: module_path.to_string(),
                    signatures: new_signatures,
                    items,
                    interface_hash: new_interface_hash,
                },
            );
        }

        // Pass 3: resolve intra-module `dep_inputs` and cross-module `imported_sig_inputs`.
        let imported_targets: Vec<String> = new_imports
            .iter()
            .filter_map(|imp| self.resolve_import_module_path(imp))
            .collect();
        let local_names: BTreeSet<&str> = parsed.defs.iter().map(|d| d.def_name.as_str()).collect();
        let resolve_all_defs = imports_changed || def_set_changed || order_changed;

        for entry in &parsed.defs {
            if !resolve_all_defs && !changed_defs.contains(&entry.def_name) {
                continue;
            }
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
            let resolved_imported = self.resolve_imported_sigs_for_def(
                &entry.direct_dep_names,
                &local_names,
                &imported_targets,
            );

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
            if def_input.imported_sig_inputs(&self.salsa_db) != &resolved_imported {
                any_semantic_change = true;
                def_input
                    .set_imported_sig_inputs(&mut self.salsa_db)
                    .to(resolved_imported);
            }
        }

        // Pass 4: invalidate caches for `module_path`.
        // Always invalidate cached ModuleInfoTree for the edited module (live spans may shift).
        if let Ok(mut it_cache) = self.cached_info_trees.lock() {
            it_cache.remove(module_path);
        }
        // Invalidate cached CheckReport ONLY when semantic content/order/imports/parse status changed.
        if any_semantic_change
            && let Ok(mut chk_cache) = self.cached_check_reports.lock()
        {
            chk_cache.remove(module_path);
        }

        // Pass 5: 2-tier cross-module early cutoff!
        // If `module_path`'s public `ModuleInterface` is UNCHANGED (e.g., body-only edit),
        // STOP HERE — zero downstream modules are touched or invalidated!
        if !interface_changed {
            return;
        }

        let direct_importers = self.direct_importers_of(module_path);
        if direct_importers.is_empty() {
            return;
        }

        let mut symbol_set_delta = BTreeSet::new();
        symbol_set_delta.extend(added_symbols);
        symbol_set_delta.extend(removed_symbols);

        for imp_mod in &direct_importers {
            if !symbol_set_delta.is_empty() {
                self.rebind_importer_module(imp_mod, &symbol_set_delta);
            }
            if let Ok(mut chk_cache) = self.cached_check_reports.lock() {
                chk_cache.remove(imp_mod);
            }
            if let Ok(mut it_cache) = self.cached_info_trees.lock() {
                it_cache.remove(imp_mod);
            }
        }
    }

    /// Returns the number of `.qme` modules registered in this workspace.
    pub fn module_count(&self) -> usize {
        self.modules.len()
    }

    /// Returns the ordered, deduplicated list of cross-module imports parsed from
    /// `// use <module_path>` / `// import <module_path>` directives in `module_path`.
    pub fn module_imports(&self, module_path: &str) -> Vec<String> {
        self.module_imports
            .get(module_path)
            .cloned()
            .unwrap_or_default()
    }

    /// Returns the sorted list of direct downstream modules that import `module_path`.
    pub fn module_importers(&self, module_path: &str) -> Vec<String> {
        self.direct_importers_of(module_path).into_iter().collect()
    }

    /// Returns the canonical public signature table ([`ModuleInterface`]) for `module_path`.
    pub fn module_interface(&self, module_path: &str) -> Option<ModuleInterface> {
        self.module_interfaces.get(module_path).cloned()
    }

    /// Returns the aggregate SHA-256 hash of `module_path`'s public signature table
    /// (invariant under function-body edits, comments, and line shifts).
    pub fn module_interface_hash(&self, module_path: &str) -> Option<DefinitionHash> {
        self.module_interfaces
            .get(module_path)
            .map(|iface| iface.interface_hash.clone())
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

    /// Incrementally checks all registered `.qme` modules in the workspace, returning
    /// exact recomputation telemetry (`defs_recomputed`, `modules_rechecked`, diagnostics).
    ///
    /// Untouched modules hit their memoized `Arc<CheckReport>` in O(1) with 0 recomputation.
    pub fn check_workspace_incremental(&self) -> WorkspaceCheckSummary {
        let total_modules = self.modules.len();
        let mut total_definitions = 0usize;
        let mut modules_ok = 0usize;
        let mut modules_with_errors = 0usize;
        let mut total_diagnostics = 0usize;
        let mut diagnostics_by_module = BTreeMap::new();
        let mut defs_recomputed = 0u64;
        let mut rechecked_modules = Vec::new();
        let mut smt_discharged = 0usize;

        for module_path in self.modules.keys() {
            total_definitions += self
                .module_def_orders
                .get(module_path)
                .map_or(0, Vec::len);

            let before = self.salsa_db.total_check_execs();
            let Some(report) = self.check_module_arc(module_path) else {
                continue;
            };
            let after = self.salsa_db.total_check_execs();
            let delta = after.saturating_sub(before);
            if delta > 0 {
                defs_recomputed += delta;
                rechecked_modules.push(module_path.clone());
            }

            smt_discharged += report.smt_discharged;
            if report.diagnostics.is_empty() {
                modules_ok += 1;
            } else {
                modules_with_errors += 1;
                total_diagnostics += report.diagnostics.len();
                diagnostics_by_module.insert(module_path.clone(), report.diagnostics.clone());
            }
        }

        let modules_rechecked = rechecked_modules.len();
        WorkspaceCheckSummary {
            total_modules,
            total_definitions,
            modules_ok,
            modules_with_errors,
            total_diagnostics,
            diagnostics_by_module,
            defs_recomputed,
            modules_rechecked,
            rechecked_modules,
            smt_discharged,
        }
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
                proven_no_overflow: Default::default(),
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

            qme_core::lang::debug_zoom::downgrade_recursive_cycles(&mut debug_zooms);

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
                // Range proofs are not memoized per definition; consumers that elide traps
                // re-run `check_program`, so an empty set here is the safe default.
                proven_no_overflow: Default::default(),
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
            imports: parsed.imports.clone(),
            interface_hash: self.module_interface_hash(module_path),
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
