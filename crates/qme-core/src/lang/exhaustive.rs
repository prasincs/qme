//! Exhaustiveness of `match` arms (Maranget's usefulness algorithm over a pattern matrix).
//!
//! Patterns nest (tuples of enums, enums with payload patterns), so checking only the outermost
//! constructor accepts matches that can fall through at run time.

use super::ast::{EnumDecl, Pattern, StructDecl};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Ctor {
    Unit,
    Bool(bool),
    Int(i128),
    Tuple(usize),
    Struct(String),
    /// `(enum, variant)`; the enum is empty when no declaration has this variant.
    Variant(String, String),
}

#[derive(Debug, Clone)]
enum Pat {
    Wild,
    Ctor(Ctor, Vec<Pat>),
}

pub(super) struct Decls<'a> {
    pub enums: &'a BTreeMap<String, EnumDecl>,
    pub structs: &'a BTreeMap<String, StructDecl>,
}

impl Decls<'_> {
    fn lower(&self, pat: &Pattern) -> Pat {
        match pat {
            Pattern::Wildcard(_) | Pattern::Var(..) => Pat::Wild,
            Pattern::Unit(_) => Pat::Ctor(Ctor::Unit, Vec::new()),
            Pattern::Bool(b, _) => Pat::Ctor(Ctor::Bool(*b), Vec::new()),
            Pattern::Int(n, _) => Pat::Ctor(Ctor::Int(*n), Vec::new()),
            Pattern::Tuple(pats, _) => Pat::Ctor(
                Ctor::Tuple(pats.len()),
                pats.iter().map(|p| self.lower(p)).collect(),
            ),
            Pattern::Struct { name, fields, .. } => match self.structs.get(name) {
                // Field patterns in declaration order; an omitted field matches anything.
                Some(decl) => Pat::Ctor(
                    Ctor::Struct(name.clone()),
                    decl.fields
                        .iter()
                        .map(|f| {
                            fields
                                .iter()
                                .find(|(n, _)| *n == f.name)
                                .map_or(Pat::Wild, |(_, p)| self.lower(p))
                        })
                        .collect(),
                ),
                None => Pat::Wild,
            },
            Pattern::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let owner = enum_name
                    .clone()
                    .filter(|e| self.enums.contains_key(e))
                    .or_else(|| {
                        self.enums
                            .iter()
                            .find(|(_, d)| d.variants.iter().any(|v| v.name == *variant))
                            .map(|(name, _)| name.clone())
                    })
                    .unwrap_or_default();
                Pat::Ctor(
                    Ctor::Variant(owner, variant.clone()),
                    fields.iter().map(|p| self.lower(p)).collect(),
                )
            }
        }
    }

    /// Every constructor of the type `seen` belongs to, with arities, or `None` when the type has
    /// unboundedly many (integers) or its declaration is unknown.
    fn signature(&self, seen: &Ctor, arity: usize) -> Option<Vec<(Ctor, usize)>> {
        match seen {
            Ctor::Unit | Ctor::Tuple(_) | Ctor::Struct(_) => Some(vec![(seen.clone(), arity)]),
            Ctor::Bool(_) => Some(vec![(Ctor::Bool(true), 0), (Ctor::Bool(false), 0)]),
            Ctor::Int(_) => None,
            Ctor::Variant(owner, _) => self.enums.get(owner).map(|decl| {
                decl.variants
                    .iter()
                    .map(|v| (Ctor::Variant(owner.clone(), v.name.clone()), v.fields.len()))
                    .collect()
            }),
        }
    }

    /// A value vector of width `width` that no row matches, rendered, or `None` if every value
    /// is matched.
    fn uncovered(&self, rows: &[Vec<Pat>], width: usize) -> Option<Vec<String>> {
        if width == 0 {
            return rows.is_empty().then(Vec::new);
        }
        let heads: BTreeMap<&Ctor, usize> = rows
            .iter()
            .filter_map(|row| match &row[0] {
                Pat::Ctor(c, sub) => Some((c, sub.len())),
                Pat::Wild => None,
            })
            .collect();
        let signature = heads
            .iter()
            .next()
            .and_then(|(c, arity)| self.signature(c, *arity));
        let complete = signature
            .as_ref()
            .is_some_and(|sig| sig.iter().all(|(c, _)| heads.contains_key(c)));

        if let (true, Some(sig)) = (complete, &signature) {
            for (ctor, arity) in sig {
                let specialised: Vec<Vec<Pat>> = rows
                    .iter()
                    .filter_map(|row| {
                        let mut out = match &row[0] {
                            Pat::Wild => vec![Pat::Wild; *arity],
                            Pat::Ctor(c, sub) if c == ctor && sub.len() == *arity => sub.clone(),
                            Pat::Ctor(..) => return None,
                        };
                        out.extend_from_slice(&row[1..]);
                        Some(out)
                    })
                    .collect();
                if let Some(mut witness) = self.uncovered(&specialised, arity + width - 1) {
                    let rest = witness.split_off(*arity);
                    let mut out = vec![render(ctor, &witness)];
                    out.extend(rest);
                    return Some(out);
                }
            }
            return None;
        }

        let default: Vec<Vec<Pat>> = rows
            .iter()
            .filter(|row| matches!(row[0], Pat::Wild))
            .map(|row| row[1..].to_vec())
            .collect();
        let rest = self.uncovered(&default, width - 1)?;
        let head = signature
            .and_then(|sig| sig.into_iter().find(|(c, _)| !heads.contains_key(c)))
            .map_or_else(
                || "_".to_string(),
                |(c, arity)| render(&c, &vec!["_".to_string(); arity]),
            );
        let mut out = vec![head];
        out.extend(rest);
        Some(out)
    }

    /// An example value the unguarded `patterns` do not match, or `None` if they are exhaustive.
    pub(super) fn missing_case(&self, patterns: &[&Pattern]) -> Option<String> {
        let rows: Vec<Vec<Pat>> = patterns.iter().map(|p| vec![self.lower(p)]).collect();
        self.uncovered(&rows, 1).map(|mut w| w.remove(0))
    }
}

fn render(ctor: &Ctor, args: &[String]) -> String {
    let list = args.join(", ");
    match ctor {
        Ctor::Unit => "()".to_string(),
        Ctor::Bool(b) => b.to_string(),
        Ctor::Int(n) => n.to_string(),
        Ctor::Tuple(_) => format!("({list})"),
        Ctor::Struct(name) => format!("{name} {{ .. }}"),
        Ctor::Variant(owner, variant) => {
            let path = if owner.is_empty() {
                variant.clone()
            } else {
                format!("{owner}::{variant}")
            };
            if args.is_empty() { path } else { format!("{path}({list})") }
        }
    }
}
