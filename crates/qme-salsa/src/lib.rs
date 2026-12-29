//! Content-Addressed Incremental Query & `InfoTree` Foundation (`crates/qme-salsa`).
//!
//! Keys every derived `InfoTree` by the SHA-256 content hash of its normalized enclosing
//! definition (`DefinitionHash`), eliminating spurious widget invalidation when unrelated
//! definitions in the same file are edited (`specs/core_qme_calculus.md` §6.2).

#![forbid(unsafe_code)]

pub mod canonical;
pub mod engine;
pub mod infotree;

pub use engine::{
    Db, DefinitionInput, ParsedDefEntry, ParsedModuleIndex, QmeSalsaDb, QueryExecutionStats,
    SalsaEngineDb, SignatureInput, SourceModule, TransitiveFingerprint, build_definition_info_tree,
    check_definition, definition_transitive_fingerprint, parse_module_imports, parse_module_index,
};
pub use infotree::{
    BindingModeInfo, DebugZoomL0, DebugZoomL1, DebugZoomL2, DebugZoomProjection, DefCheckSummary,
    DefInfoTree, DefKey, DefKind, ExportedSignature, ModuleInfoTree, ModuleInterface, ObsProbeKind,
    ObsProbeMarker, WorkspaceCheckSummary,
};

use qme_core::modes::Mode;
use qme_core::qtt::Grade;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fmt;

/// SHA-256 hex digest of a normalized Core-QME definition body.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefinitionHash(String);

impl DefinitionHash {
    pub(crate) fn from_raw_hex(hex: String) -> Self {
        Self(hex)
    }

    /// Computes the canonical content hash over a normalized definition source string.
    ///
    /// Normalizes CRLF to LF and trims outer whitespace so unrelated surrounding edits
    /// or trailing line-ending differences do not invalidate derived `InfoTree` entries.
    pub fn from_source(source: &str) -> Self {
        let normalized = normalize_definition_source(source);
        let mut hasher = Sha256::new();
        hasher.update(normalized.as_bytes());
        let digest = hasher.finalize();
        let mut hex = String::with_capacity(64);
        for byte in digest {
            use std::fmt::Write as _;
            let _ = write!(&mut hex, "{byte:02x}");
        }
        Self(hex)
    }

    pub fn as_hex(&self) -> &str {
        &self.0
    }

    pub fn short_hex(&self) -> &str {
        &self.0[..12.min(self.0.len())]
    }
}

impl fmt::Display for DefinitionHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

fn normalize_definition_source(source: &str) -> String {
    source
        .replace("\r\n", "\n")
        .lines()
        .map(str::trim_end)
        .collect::<Vec<_>>()
        .join("\n")
        .trim()
        .to_string()
}

/// Single elaborator metadata node inside an `InfoTree`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoNode {
    pub symbol: String,
    pub type_summary: String,
    pub grade: Grade,
    pub mode: Mode,
    pub effect_row: Vec<String>,
    pub smt_status: String,
}

/// Ergonomic alias for [`InfoNode`].
pub type InfoTreeNode = InfoNode;

/// Derived `InfoTree` snapshot for one Core-QME definition, keyed by [`DefinitionHash`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoTree {
    pub def_name: String,
    pub def_hash: DefinitionHash,
    pub nodes: Vec<InfoNode>,
}

/// Content-addressed incremental query database (M0 foundation for M2 `salsa` integration).
#[derive(Debug, Default)]
pub struct ContentAddressedDb {
    sources: BTreeMap<String, String>,
    def_hashes: BTreeMap<String, DefinitionHash>,
    info_cache: BTreeMap<(String, DefinitionHash), InfoTree>,
    recompute_counts: BTreeMap<String, u64>,
    cache_hits: u64,
    cache_misses: u64,
}

/// Alias matching `PROJECT.md` Interface Contract #3.
pub type IncrementalDb = ContentAddressedDb;

impl ContentAddressedDb {
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts or updates a definition's source text and updates its content hash.
    pub fn set_definition(&mut self, name: impl Into<String>, source: impl Into<String>) -> DefinitionHash {
        let name = name.into();
        let source = source.into();
        let hash = DefinitionHash::from_source(&source);
        self.sources.insert(name.clone(), source);
        self.def_hashes.insert(name, hash.clone());
        hash
    }

    /// Returns the current [`DefinitionHash`] for `name`, if registered.
    pub fn definition_hash(&self, name: &str) -> Option<&DefinitionHash> {
        self.def_hashes.get(name)
    }

    /// Queries the derived [`InfoTree`] for `name`.
    ///
    /// If an `InfoTree` for `(name, current_hash)` is already cached,
    /// returns it immediately with **0 recomputation** (`compute` is never invoked).
    pub fn query_info_tree<F>(&mut self, name: &str, compute: F) -> Option<InfoTree>
    where
        F: FnOnce(&str) -> Vec<InfoNode>,
    {
        let hash = self.def_hashes.get(name)?.clone();
        let cache_key = (name.to_string(), hash.clone());
        if let Some(cached) = self.info_cache.get(&cache_key) {
            self.cache_hits += 1;
            return Some(cached.clone());
        }

        let source = self.sources.get(name)?;
        let nodes = compute(source);
        self.cache_misses += 1;
        *self.recompute_counts.entry(name.to_string()).or_insert(0) += 1;

        let tree = InfoTree {
            def_name: name.to_string(),
            def_hash: hash,
            nodes,
        };
        self.info_cache.insert(cache_key, tree.clone());
        Some(tree)
    }

    /// Returns how many times `name` has had its `InfoTree` freshly computed.
    pub fn recompute_count(&self, name: &str) -> u64 {
        self.recompute_counts.get(name).copied().unwrap_or(0)
    }

    pub fn cache_hits(&self) -> u64 {
        self.cache_hits
    }

    pub fn cache_misses(&self) -> u64 {
        self.cache_misses
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_node(sym: &str) -> Vec<InfoNode> {
        vec![InfoNode {
            symbol: sym.to_string(),
            type_summary: "Sender<Nat>".to_string(),
            grade: Grade::One,
            mode: Mode::linear_handle(),
            effect_row: vec!["Yield".to_string()],
            smt_status: "Verified(ProofCert)".to_string(),
        }]
    }

    #[test]
    fn editing_unrelated_definition_causes_zero_spurious_invalidations() {
        let mut db = ContentAddressedDb::new();
        let hash_send_v1 = db.set_definition("send", "fn send(tx: once Sender<T>, v: T) -> () { ... }");
        let hash_recv_v1 = db.set_definition("recv", "fn recv(rx: once Receiver<T>) -> Option<T> { ... }");

        let t_send_1 = db.query_info_tree("send", |_| sample_node("send")).unwrap();
        let t_recv_1 = db.query_info_tree("recv", |_| sample_node("recv")).unwrap();
        assert_eq!(t_send_1.def_hash, hash_send_v1);
        assert_eq!(t_recv_1.def_hash, hash_recv_v1);
        assert_eq!(db.recompute_count("send"), 1);
        assert_eq!(db.recompute_count("recv"), 1);

        // Edit `recv` ONLY — `send` MUST incur 0 recomputations!
        let hash_recv_v2 = db.set_definition("recv", "fn recv(rx: once Receiver<T>) -> Option<T> { /* edited */ }");
        assert_ne!(hash_recv_v1, hash_recv_v2);

        let t_send_2 = db
            .query_info_tree("send", |_| panic!("send must not be recomputed!"))
            .unwrap();
        let t_recv_2 = db.query_info_tree("recv", |_| sample_node("recv")).unwrap();

        assert_eq!(t_send_2.def_hash, hash_send_v1);
        assert_eq!(t_recv_2.def_hash, hash_recv_v2);
        assert_eq!(db.recompute_count("send"), 1);
        assert_eq!(db.recompute_count("recv"), 2);
        assert_eq!(db.cache_hits(), 1);

        // Reverting `recv` back to v1 hits the content-addressed cache!
        db.set_definition("recv", "fn recv(rx: once Receiver<T>) -> Option<T> { ... }\r\n");
        let _t_recv_reverted = db
            .query_info_tree("recv", |_| panic!("reverted recv should hit cache!"))
            .unwrap();
        assert_eq!(db.recompute_count("recv"), 2);
        assert_eq!(db.cache_hits(), 2);
    }

    #[test]
    fn definition_hash_is_real_64_hex_sha256() {
        let h = DefinitionHash::from_source("fn f() -> () {}");
        assert_eq!(h.as_hex().len(), 64);
        assert!(h.as_hex().chars().all(|c| c.is_ascii_hexdigit()));
    }

    #[test]
    fn distinct_definitions_with_identical_source_do_not_alias_cache() {
        let mut db = ContentAddressedDb::new();
        let h_alpha = db.set_definition("alpha", "{ 0 }");
        let h_beta = db.set_definition("beta", "{ 0 }");
        assert_eq!(h_alpha, h_beta);

        let t_alpha = db
            .query_info_tree("alpha", |_| sample_node("alpha_sym"))
            .unwrap();
        let t_beta = db
            .query_info_tree("beta", |_| sample_node("beta_sym"))
            .unwrap();

        assert_eq!(t_alpha.def_name, "alpha");
        assert_eq!(t_alpha.nodes[0].symbol, "alpha_sym");
        assert_eq!(t_beta.def_name, "beta");
        assert_eq!(t_beta.nodes[0].symbol, "beta_sym");
        assert_eq!(db.recompute_count("alpha"), 1);
        assert_eq!(db.recompute_count("beta"), 1);

        // Subsequent queries still hit each definition's own cache entry
        let t_beta_cached = db
            .query_info_tree("beta", |_| panic!("beta should hit its own cache"))
            .unwrap();
        assert_eq!(t_beta_cached.def_name, "beta");
        assert_eq!(t_beta_cached.nodes[0].symbol, "beta_sym");
    }
}
