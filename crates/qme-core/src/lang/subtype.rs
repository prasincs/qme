//! Dependent subtyping `Γ; Φ ⊢ A <: B` (spec §5.4, ADR-042).
//!
//! [`subtype`] is the syntax-directed part of the judgment. It walks two types and either finds a
//! structural mismatch or returns what the solver still has to prove under `Φ`. It never calls the
//! solver, so it cannot mistake "unknown" for "yes".

use crate::lang::ast::{EnumDecl, Expr, StructDecl, TypeExpr, TypeKind};
use crate::lang::checker::{expr_free_var_names, subst_expr_var};
use crate::modes::{Locality, Mode, Uniqueness};
use crate::qtt::Grade;
use std::collections::BTreeMap;

/// A fact that must follow from `Φ` for the judgment to hold.
#[derive(Debug, Clone)]
pub(crate) enum Goal {
    /// Every value of the integer type `sub` is a value of `sup`.
    Contains { sub: TypeExpr, sup: TypeExpr },
    /// An array whose length is `sub` (`None` if unknown) has length `sup`.
    Length { sub: Option<Expr>, sup: Expr },
}

#[derive(Debug, Clone)]
pub(crate) struct Obligation {
    /// Where in the type the goal arose, e.g. `tuple field 0`. Empty at the top.
    pub path: String,
    pub goal: Goal,
}

/// A difference no fact can excuse.
#[derive(Debug, Clone)]
pub(crate) struct Mismatch {
    pub path: String,
    pub reason: String,
}

/// How a type parameter is used by a declaration's fields.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct Variance {
    covariant: bool,
    contravariant: bool,
}

pub(crate) struct Decls<'a> {
    pub variances: &'a Variances,
    /// Whether values of a type are copied, so that uniqueness and locality do not restrict them.
    pub crosses: &'a dyn Fn(&TypeExpr) -> bool,
}

/// `[lo, hi)` for an integer type, with `None` for an open end.
pub(crate) fn int_range(ty: &TypeExpr) -> Option<(Option<i128>, Option<i128>)> {
    Some(match unwrap(ty).kind {
        // `I64` is the default representation of `Int`, so the two are interchangeable.
        TypeKind::Int | TypeKind::I64 => (None, None),
        TypeKind::Nat => (Some(0), None),
        TypeKind::U8 => (Some(0), Some(1 << 8)),
        TypeKind::U32 => (Some(0), Some(1 << 32)),
        TypeKind::U64 | TypeKind::Usize => (Some(0), Some(1 << 64)),
        _ => return None,
    })
}

fn unwrap(ty: &TypeExpr) -> &TypeExpr {
    match &ty.kind {
        TypeKind::Refined { base, .. } => unwrap(base),
        _ => ty,
    }
}

/// The mode of a function value: `once fn(A) -> B` and `fn[once](A) -> B` restrict the same calls.
fn closure_mode(ty: &TypeExpr, declared: Mode) -> Mode {
    declared.join(ty.mode)
}

/// Equality up to source positions and refinement binder names. The mode and secrecy of `a` and
/// `b` themselves belong to the value that has the type, and are not compared.
pub(crate) fn same_type(a: &TypeExpr, b: &TypeExpr) -> bool {
    let same_part = |x: &TypeExpr, y: &TypeExpr| {
        x.is_secret == y.is_secret && x.mode == y.mode && same_type(x, y)
    };
    let all = |x: &[TypeExpr], y: &[TypeExpr]| {
        x.len() == y.len() && x.iter().zip(y).all(|(x, y)| same_part(x, y))
    };
    match (&a.kind, &b.kind) {
        (
            TypeKind::Refined { var: v1, base: b1, pred: p1 },
            TypeKind::Refined { var: v2, base: b2, pred: p2 },
        ) => {
            // A free `v1` in `p2` would be captured, so then only identical binders will do.
            let captured = v1 != v2 && expr_free_var_names(p2).contains(v1);
            !captured
                && p1.to_string() == subst_expr_var(p2, v2, v1).to_string()
                && same_type(b1, b2)
        }
        (TypeKind::Tuple(x), TypeKind::Tuple(y)) => all(x, y),
        (TypeKind::Lazy(x), TypeKind::Lazy(y)) => same_part(x, y),
        (
            TypeKind::Named { name: n1, type_args: a1, value_indices: v1 },
            TypeKind::Named { name: n2, type_args: a2, value_indices: v2 },
        ) => {
            n1 == n2
                && all(a1, a2)
                && v1.len() == v2.len()
                && v1.iter().zip(v2).all(|(x, y)| x.to_string() == y.to_string())
        }
        (
            TypeKind::Fn { closure_mode: m1, params: p1, ret: r1, effects: e1 },
            TypeKind::Fn { closure_mode: m2, params: p2, ret: r2, effects: e2 },
        ) => {
            closure_mode(a, *m1) == closure_mode(b, *m2)
                && e1 == e2
                && all(p1, p2)
                && same_part(r1, r2)
                && p1.iter().map(|p| p.grade).eq(p2.iter().map(|p| p.grade))
        }
        (TypeKind::Refined { .. }, _) | (_, TypeKind::Refined { .. }) => false,
        (x, y) => x == y,
    }
}

/// Whether everything a value of type `ty` holds is secret. An array's length is always public, so
/// `secret Array<A>` and `Array<secret A>` are the same type.
pub(crate) fn hides(ty: &TypeExpr) -> bool {
    ty.is_secret
        || match &ty.kind {
            TypeKind::Refined { base, .. } => hides(base),
            TypeKind::Named { name, type_args, .. } if is_array(name) => {
                type_args.first().is_some_and(hides)
            }
            _ => false,
        }
}

/// `secret ty` if `secret`, else `ty`.
pub(crate) fn with_secrecy(ty: &TypeExpr, secret: bool) -> TypeExpr {
    TypeExpr { is_secret: ty.is_secret || secret, ..ty.clone() }
}

pub(crate) fn is_array(name: &str) -> bool {
    matches!(name, "Array" | "Vec" | "Seq")
}

/// Decides `sub <: sup` up to the returned obligations.
pub(crate) fn subtype(
    sub: &TypeExpr,
    sup: &TypeExpr,
    decls: &Decls<'_>,
) -> Result<Vec<Obligation>, Mismatch> {
    let mut walk = Walk { decls, out: Vec::new() };
    walk.subtype(sub, sup, "")?;
    Ok(walk.out)
}

/// Whether a component of type `sub` may stand where one of type `sup` is expected, by mode alone.
pub(crate) fn check_mode(sub: &TypeExpr, sup: &TypeExpr, decls: &Decls<'_>) -> Result<(), String> {
    let mut given = sub.mode;
    if (decls.crosses)(sup) {
        (given.uniqueness, given.locality) = (Uniqueness::Unique, Locality::Global);
    }
    weakens(given, sup.mode)
}

fn weakens(from: Mode, to: Mode) -> Result<(), String> {
    if from.can_weaken(to) { Ok(()) } else { Err(format!("mode `{from}` does not weaken to `{to}`")) }
}

struct Walk<'a, 'd> {
    decls: &'a Decls<'d>,
    out: Vec<Obligation>,
}

impl Walk<'_, '_> {
    fn push(&mut self, path: &str, goal: Goal) {
        self.out.push(Obligation { path: path.to_string(), goal });
    }

    fn subtype(&mut self, sub: &TypeExpr, sup: &TypeExpr, path: &str) -> Result<(), Mismatch> {
        let fail = |reason: String| Err(Mismatch { path: path.to_string(), reason });
        let at = |part: String| {
            if path.is_empty() { part } else { format!("{path}, {part}") }
        };
        if same_type(sub, sup) {
            return Ok(());
        }
        let (a, b) = (unwrap(sub), unwrap(sup));

        // S-Refine and S-Num: one containment goal covers the base range and every predicate.
        if let (Some(_), Some(_)) = (int_range(a), int_range(b)) {
            self.push(path, Goal::Contains { sub: sub.clone(), sup: sup.clone() });
            return Ok(());
        }

        match (&a.kind, &b.kind) {
            (TypeKind::Infer, _) | (_, TypeKind::Infer) => {}
            (TypeKind::Tuple(xs), TypeKind::Tuple(ys)) if xs.len() == ys.len() => {
                for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                    self.part(x, y, &at(format!("tuple field {i}")))?;
                }
            }
            (TypeKind::Lazy(x), TypeKind::Lazy(y)) => {
                self.part(x, y, &at("`Lazy` value".into()))?;
            }
            (
                TypeKind::Fn { closure_mode: m1, params: p1, ret: r1, effects: e1 },
                TypeKind::Fn { closure_mode: m2, params: p2, ret: r2, effects: e2 },
            ) => {
                if p1.len() != p2.len() {
                    return fail(format!("takes {} parameter(s), not {}", p1.len(), p2.len()));
                }
                if let Some(extra) = e1.iter().find(|e| !e2.contains(e)) {
                    return fail(format!("performs undeclared effect `{extra}`"));
                }
                let (m1, m2) = (closure_mode(a, *m1), closure_mode(b, *m2));
                weakens(m1, m2).or_else(fail)?;
                for (i, (x, y)) in p1.iter().zip(p2).enumerate() {
                    let path = at(format!("parameter {}", i + 1));
                    // A caller supplies what `sup` promises and the function demands what it
                    // declares, so every part of a parameter is compared the other way round.
                    self.part(y, x, &path)?;
                    if !Grade::sub_usage_allows(y.grade, x.grade) {
                        return Err(Mismatch {
                            path,
                            reason: format!("needs grade {}, given {}", x.grade, y.grade),
                        });
                    }
                }
                self.part(r1, r2, &at("result".into()))?;
            }
            (
                TypeKind::Named { name: n1, type_args: a1, value_indices: v1 },
                TypeKind::Named { name: n2, type_args: a2, value_indices: v2 },
            ) if n1 == n2 || (is_array(n1) && is_array(n2)) => {
                for (i, len) in v2.iter().enumerate() {
                    let sub = v1.get(i).cloned();
                    if sub.as_ref().is_none_or(|l| l.to_string() != len.to_string()) {
                        self.push(path, Goal::Length { sub, sup: len.clone() });
                    }
                }
                // An omitted argument list (`None` for `Maybe::None`) fixes nothing.
                for (i, (x, y)) in a1.iter().zip(a2).enumerate() {
                    let path = at(if is_array(n1) {
                        "array element".into()
                    } else {
                        format!("`{n1}` argument {}", i + 1)
                    });
                    let variance = self.variance(n1, i);
                    if variance.covariant {
                        let y = &with_secrecy(y, is_array(n1) && hides(sup));
                        self.part(x, y, &path)?;
                    }
                    if variance.contravariant {
                        self.part(y, x, &path)?;
                    }
                }
            }
            // Both are non-integers here, so a refinement on `sup` has nothing to follow from.
            (x, y) if x == y => {}
            _ => return fail(String::new()),
        }
        if let TypeKind::Refined { pred, .. } = &sup.kind
            && !path.is_empty()
        {
            return fail(format!("`{pred}` cannot be proved for a non-integer component"));
        }
        Ok(())
    }

    /// Subtyping of a component, whose mode and secrecy are part of the enclosing type.
    fn part(&mut self, sub: &TypeExpr, sup: &TypeExpr, path: &str) -> Result<(), Mismatch> {
        if hides(sub) && !hides(sup) {
            return Err(Mismatch {
                path: path.to_string(),
                reason: "`secret` value used as public".into(),
            });
        }
        check_mode(sub, sup, self.decls)
            .map_err(|reason| Mismatch { path: path.to_string(), reason })?;
        self.subtype(sub, sup, path)
    }

    /// S-Data: how `name` uses its argument `index`.
    fn variance(&self, name: &str, index: usize) -> Variance {
        self.decls.variances.lookup(name, index)
    }
}

/// The variance of every declared type's parameters: the least fixed point of "a field uses it
/// so", which is exact for recursive types.
#[derive(Debug, Default)]
pub(crate) struct Variances(BTreeMap<String, Vec<Variance>>);

impl Variances {
    pub fn new(
        structs: &BTreeMap<String, StructDecl>,
        enums: &BTreeMap<String, EnumDecl>,
    ) -> Self {
        let decls: Vec<(&String, &Vec<String>, Vec<&TypeExpr>)> = structs
            .iter()
            .map(|(n, s)| (n, &s.type_params, s.fields.iter().map(|f| &f.ty).collect()))
            .chain(enums.iter().map(|(n, e)| {
                (n, &e.type_params, e.variants.iter().flat_map(|v| &v.fields).collect())
            }))
            .collect();
        let empty = decls.iter().map(|(n, ps, _)| ((*n).clone(), vec![Variance::default(); ps.len()]));
        let mut table = Self(empty.collect());
        loop {
            let mut next = table.0.clone();
            for (name, params, fields) in &decls {
                for (param, slot) in params.iter().zip(next.get_mut(*name).into_iter().flatten()) {
                    for field in fields {
                        table.occurrences(field, param, true, slot);
                    }
                }
            }
            if next == table.0 {
                return table;
            }
            table.0 = next;
        }
    }

    /// Before the fixed point is reached an unused parameter has neither variance. Afterwards it
    /// still has to be a type, so [`lookup`](Self::lookup) treats it as covariant.
    fn raw(&self, name: &str, index: usize) -> Variance {
        if is_array(name) || name == "Stream" {
            return Variance { covariant: true, contravariant: false };
        }
        // Nothing is known about how an undeclared type uses its argument.
        let unknown = Variance { covariant: true, contravariant: true };
        self.0.get(name).map_or(unknown, |v| v.get(index).copied().unwrap_or(unknown))
    }

    fn lookup(&self, name: &str, index: usize) -> Variance {
        let mut variance = self.raw(name, index);
        variance.covariant |= !variance.contravariant;
        variance
    }

    fn occurrences(&self, ty: &TypeExpr, param: &str, positive: bool, found: &mut Variance) {
        match &ty.kind {
            TypeKind::Named { name, type_args, .. } => {
                if name == param && type_args.is_empty() {
                    found.covariant |= positive;
                    found.contravariant |= !positive;
                }
                for (i, arg) in type_args.iter().enumerate() {
                    let used = self.raw(name, i);
                    if used.covariant {
                        self.occurrences(arg, param, positive, found);
                    }
                    if used.contravariant {
                        self.occurrences(arg, param, !positive, found);
                    }
                }
            }
            TypeKind::Refined { base, .. } => self.occurrences(base, param, positive, found),
            TypeKind::Lazy(inner) => self.occurrences(inner, param, positive, found),
            TypeKind::Tuple(elems) => {
                for e in elems {
                    self.occurrences(e, param, positive, found);
                }
            }
            TypeKind::Fn { params, ret, .. } => {
                for p in params {
                    self.occurrences(p, param, !positive, found);
                }
                self.occurrences(ret, param, positive, found);
            }
            _ => {}
        }
    }
}

/// T-Join with no expected type: the smallest type this module can state that both are subtypes
/// of, or `None`. Refinements and lengths that differ are dropped.
pub(crate) fn join(a: &TypeExpr, b: &TypeExpr, variances: &Variances) -> Option<TypeExpr> {
    let join = |a: &TypeExpr, b: &TypeExpr| join(a, b, variances);
    if same_type(a, b) {
        return Some(a.clone());
    }
    let (x, y) = (unwrap(a), unwrap(b));
    if let (Some((lo1, hi1)), Some((lo2, hi2))) = (int_range(x), int_range(y)) {
        let within = |lo: Option<i128>, hi: Option<i128>, lo2: Option<i128>, hi2: Option<i128>| {
            lo2.is_none_or(|l2| lo.is_some_and(|l| l >= l2))
                && hi2.is_none_or(|h2| hi.is_some_and(|h| h <= h2))
        };
        return Some(if within(lo1, hi1, lo2, hi2) {
            y.clone()
        } else if within(lo2, hi2, lo1, hi1) {
            x.clone()
        } else {
            TypeExpr::int()
        });
    }
    let kind = match (&x.kind, &y.kind) {
        (TypeKind::Infer, _) => return Some(y.clone()),
        (_, TypeKind::Infer) => return Some(x.clone()),
        (TypeKind::Tuple(xs), TypeKind::Tuple(ys)) if xs.len() == ys.len() => TypeKind::Tuple(
            xs.iter().zip(ys).map(|(x, y)| join(x, y)).collect::<Option<_>>()?,
        ),
        (TypeKind::Lazy(x), TypeKind::Lazy(y)) => TypeKind::Lazy(Box::new(join(x, y)?)),
        (
            TypeKind::Named { name: n1, type_args: a1, value_indices: v1 },
            TypeKind::Named { name: n2, type_args: a2, value_indices: v2 },
        ) if is_array(n1) && is_array(n2) => TypeKind::Named {
            name: n1.clone(),
            type_args: match (a1.first(), a2.first()) {
                (Some(x), Some(y)) => vec![join(x, y)?],
                (x, y) => x.or(y).cloned().into_iter().collect(),
            },
            value_indices: match (v1.first(), v2.first()) {
                (Some(l1), Some(l2)) if l1.to_string() == l2.to_string() => vec![l1.clone()],
                _ => Vec::new(),
            },
        },
        // `Maybe::None` leaves its argument open.
        (TypeKind::Named { name: n1, type_args: a1, .. }, TypeKind::Named { name: n2, .. })
            if n1 == n2 && a1.is_empty() =>
        {
            y.kind.clone()
        }
        (
            TypeKind::Named { name: n1, type_args: a1, value_indices },
            TypeKind::Named { name: n2, type_args: a2, .. },
        ) if n1 == n2 => {
            let arg = |(i, x): (usize, &TypeExpr)| match a2.get(i) {
                Some(y) if variances.lookup(n1, i).contravariant => {
                    same_type(x, y).then(|| x.clone())
                }
                Some(y) => join(x, y),
                None => Some(x.clone()),
            };
            TypeKind::Named {
                name: n1.clone(),
                type_args: a1.iter().enumerate().map(arg).collect::<Option<_>>()?,
                value_indices: value_indices.clone(),
            }
        }
        (x, y) if x == y => x.clone(),
        _ => return None,
    };
    Some(TypeExpr { kind, mode: x.mode.join(y.mode), is_secret: x.is_secret || y.is_secret, ..x.clone() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::ast::{BinOp, Item, Program};
    use crate::lang::parser::parse_program;

    /// Every integer there is, in these tests.
    const INTS: [i128; 3] = [-1, 0, 1];

    const DECLS: &str = "
        enum Box<T> { Of(T) }
        enum Sink<T> { Of(fn(T) -> Int) }
        enum Cell<T> { Of(T, fn(T) -> Int) }
        enum List<T> { Nil, Cons(T, List<T>) }
        enum SinkList<T> { Nil, Cons(fn(T) -> Int, SinkList<T>) }
    ";

    #[derive(Debug, Clone)]
    enum Value {
        Int(i128),
        /// Components under a type's name.
        Data(&'static str, Vec<Value>),
        /// What it returns for each of `INTS` (`None`: it gets stuck), and whether it performs `IO`.
        Fn([Option<i128>; 3], bool),
    }

    fn program(types: &[&str]) -> Program {
        let fns: String =
            types.iter().map(|t| format!("fn f(x: {t}) -> Int {{ return 0; }}\n")).collect();
        parse_program(&format!("{DECLS}{fns}")).expect("types parse")
    }

    fn types(source: &[&str]) -> Vec<TypeExpr> {
        let params = program(source).items.into_iter().filter_map(|item| match item {
            Item::Fn(f) => Some(f.params[0].ty.clone()),
            _ => None,
        });
        params.collect()
    }

    fn variances() -> Variances {
        let (mut structs, mut enums) = (BTreeMap::new(), BTreeMap::new());
        for item in program(&[]).items {
            match item {
                Item::Enum(e) => drop(enums.insert(e.name.clone(), e)),
                Item::Struct(s) => drop(structs.insert(s.name.clone(), s)),
                _ => {}
            }
        }
        Variances::new(&structs, &enums)
    }

    fn eval(e: &Expr, v: i128) -> i128 {
        match e {
            Expr::Int(n, _) => *n,
            Expr::Var(..) => v,
            Expr::Binary { op, lhs, rhs, .. } => {
                let (l, r) = (eval(lhs, v), eval(rhs, v));
                i128::from(match op {
                    BinOp::Ge => l >= r,
                    BinOp::Le => l <= r,
                    BinOp::Eq => l == r,
                    _ => unreachable!("{op:?}"),
                })
            }
            _ => unreachable!("{e}"),
        }
    }

    fn has(ty: &TypeExpr, value: &Value) -> bool {
        match (&ty.kind, value) {
            (TypeKind::Refined { base, pred, .. }, Value::Int(n)) => {
                has(base, value) && eval(pred, *n) == 1
            }
            (TypeKind::Int, Value::Int(_)) => true,
            (TypeKind::Nat, Value::Int(n)) => *n >= 0,
            (TypeKind::Lazy(t), Value::Data("Lazy", vs)) => matches!(&vs[..], [v] if has(t, v)),
            (TypeKind::Tuple(ts), Value::Data("Tuple", vs)) => {
                ts.len() == vs.len() && ts.iter().zip(vs).all(|(t, v)| has(t, v))
            }
            (TypeKind::Named { name, type_args, value_indices }, Value::Data(tag, vs)) if name == tag => {
                let t = &type_args[0];
                let sink = |v: &Value| {
                    matches!(v, Value::Fn(f, false)
                        if INTS.iter().zip(f).all(|(a, r)| !has(t, &Value::Int(*a)) || r.is_some()))
                };
                match *tag {
                    "Array" => {
                        value_indices.first().is_none_or(|n| eval(n, 0) == vs.len() as i128)
                            && vs.iter().all(|v| has(t, v))
                    }
                    "Box" => matches!(&vs[..], [v] if has(t, v)),
                    "List" => vs.iter().all(|v| has(t, v)),
                    "Sink" => matches!(&vs[..], [f] if sink(f)),
                    "SinkList" => vs.iter().all(sink),
                    "Cell" => matches!(&vs[..], [v, f] if has(t, v) && sink(f)),
                    _ => unreachable!("{tag}"),
                }
            }
            (TypeKind::Fn { params, ret, effects, .. }, Value::Fn(f, io)) => {
                (!io || !effects.is_empty())
                    && INTS.iter().zip(f).all(|(a, r)| {
                        !has(&params[0], &Value::Int(*a))
                            || r.is_some_and(|r| has(ret, &Value::Int(r)))
                    })
            }
            _ => false,
        }
    }

    fn all_values() -> Vec<Value> {
        let ints: Vec<Value> = INTS.map(Value::Int).to_vec();
        let results = [None, Some(-1), Some(0), Some(1)];
        let mut fns = Vec::new();
        for a in results {
            for b in results {
                for c in results {
                    fns.extend([false, true].map(|io| Value::Fn([a, b, c], io)));
                }
            }
        }
        let scalars: Vec<Value> = ints.iter().chain(&fns).cloned().collect();
        let mut components = vec![Vec::new()];
        components.extend(scalars.iter().map(|v| vec![v.clone()]));
        for a in &ints {
            components.extend(scalars.iter().map(|b| vec![a.clone(), b.clone()]));
        }
        let mut all = scalars;
        for tag in ["Lazy", "Tuple", "Array", "Box", "List", "Sink", "SinkList", "Cell"] {
            all.extend(components.iter().map(|vs| Value::Data(tag, vs.clone())));
        }
        all
    }

    /// Settles by enumeration what the checker asks the solver.
    fn holds(goal: &Goal) -> bool {
        match goal {
            Goal::Contains { sub, sup } => {
                INTS.map(Value::Int).iter().all(|v| !has(sub, v) || has(sup, v))
            }
            Goal::Length { sub, sup } => sub.as_ref().is_some_and(|n| eval(n, 0) == eval(sup, 0)),
        }
    }

    fn accepts(a: &TypeExpr, b: &TypeExpr, variances: &Variances) -> bool {
        let decls = Decls { variances, crosses: &|t| int_range(t).is_some() };
        subtype(a, b, &decls).is_ok_and(|goals| goals.iter().all(|o| holds(&o.goal)))
    }

    /// The types to compare: integers, and every former applied to them.
    fn universe() -> Vec<TypeExpr> {
        let ints = ["Int", "Nat", "{ v: Int | v >= 1 }", "{ w: Int | w <= 0 }", "{ v: Nat | v == 0 }"];
        let mut sources: Vec<String> = ints.map(String::from).to_vec();
        for t in ints {
            for former in [
                "Lazy<T>", "Box<T>", "Sink<T>", "List<T>", "SinkList<T>", "Cell<T>", "Array<T>",
                "Array<T, 1>", "Array<T, 2>", "(T, Int)", "(Nat, T)", "(Int, fn(T) -> Int)",
            ] {
                sources.push(former.replace('T', t));
            }
            for u in ints {
                sources.extend(["", " ! IO"].map(|e| format!("fn({t}) -> {u}{e}")));
            }
        }
        types(&sources.iter().map(String::as_str).collect::<Vec<_>>())
    }

    /// Sound and complete for these types: `A <: B` exactly when every value of `A` is one of `B`.
    #[test]
    fn subtyping_is_inclusion_of_values() {
        let (universe, values, variances) = (universe(), all_values(), variances());
        let extents: Vec<Vec<bool>> =
            universe.iter().map(|t| values.iter().map(|v| has(t, v)).collect()).collect();
        let (mut yes, mut no) = (0, 0);
        for (a, in_a) in universe.iter().zip(&extents) {
            assert!(in_a.contains(&true), "`{a:?}` has no values, so it tests nothing");
            for (b, in_b) in universe.iter().zip(&extents) {
                let included = in_a.iter().zip(in_b).all(|(a, b)| !a || *b);
                assert_eq!(accepts(a, b, &variances), included, "{a:#?}\n<:\n{b:#?}");
                if included { yes += 1 } else { no += 1 }
            }
        }
        assert!(yes > 500 && no > 5000, "{yes} accepted, {no} rejected");
    }

    #[test]
    fn a_join_contains_both_sides() {
        let (universe, variances) = (universe(), variances());
        let mut joined = 0;
        for a in &universe {
            for b in &universe {
                if let Some(c) = join(a, b, &variances) {
                    joined += 1;
                    assert!(accepts(a, &c, &variances), "{a:#?}\nis not below\n{c:#?}");
                    assert!(accepts(b, &c, &variances), "{b:#?}\nis not below\n{c:#?}");
                }
            }
        }
        assert!(joined > 300, "{joined}");
    }

    /// Modes, grades and secrecy do not change a type's values, so they are checked one by one.
    #[test]
    fn annotations_follow_their_position() {
        let variances = variances();
        let check = |a: &str, b: &str, expected: (bool, bool)| {
            let sources = [a, b].map(|s| s.replace("AR", "Array<Int> "));
            let [a, b] = &types(&[&sources[0], &sources[1]])[..] else { unreachable!() };
            let got = (accepts(a, b, &variances), accepts(b, a, &variances));
            assert_eq!(got, expected, "{a:?}\n{b:?}");
        };
        let one_way = (true, false);
        check("(Int, Int)", "(secret Int, Int)", one_way);
        check("Array<Int>", "Array<secret Int>", one_way);
        check("(Array<secret Int>, Int)", "(secret Array<Int>, Int)", (true, true));
        check("Lazy<Int>", "Lazy<secret Int>", one_way);
        check("Box<Int>", "Box<secret Int>", one_way);
        check("Sink<secret Int>", "Sink<Int>", one_way);
        check("Cell<Int>", "Cell<secret Int>", (false, false));
        check("fn(Int) -> Int", "fn(Int) -> secret Int", one_way);
        check("fn(secret Int) -> Int", "fn(Int) -> Int", one_way);

        // `AR` stands for `Array<Int>`.
        check("fn(AR) -> Int", "fn(unique AR) -> Int", one_way);
        check("fn(local AR) -> Int", "fn(AR) -> Int", one_way);
        check("fn(once AR) -> Int", "fn(AR) -> Int", one_way);
        check("fn(Int) -> unique AR", "fn(Int) -> AR", one_way);
        check("fn(Int) -> AR", "fn(Int) -> local AR", one_way);
        check("fn(Int) -> AR", "fn(Int) -> once AR", one_way);
        check("fn(Int) -> Int", "fn[once](Int) -> Int", one_way);
        check("fn(Int) -> Int", "local fn(Int) -> Int", one_way);
        check("fn[once](Int) -> Int", "once fn(Int) -> Int", (true, true));
        check("(AR, Int)", "(unique AR, Int)", (false, true));
        check("Box<AR>", "Box<unique AR>", (false, true));
        check("Array<AR>", "Array<unique AR>", (false, true));
        check("Box<Int>", "Box<once Int>", one_way);
        check("Box<fn(Int) -> Int>", "Box<once fn(Int) -> Int>", one_way);
        check("fn(once Int) -> Int", "fn(Int) -> Int", one_way);
        // Integers are copied, so neither uniqueness nor locality restricts them.
        check("fn(unique Int) -> Int", "fn(Int) -> Int", (true, true));
        // Using an argument exactly once is also using it at most once.
        check("fn(1 AR) -> Int", "fn(Aff AR) -> Int", one_way);
    }

    /// `a` in the first predicate is free and in the second is bound.
    #[test]
    fn a_free_name_is_not_a_binder() {
        let ts = types(&["{ v: Int | v >= a }", "{ a: Int | a >= a }", "{ w: Int | w >= a }"]);
        assert!(!same_type(&ts[0], &ts[1]));
        assert!(!same_type(&ts[1], &ts[0]));
        assert!(same_type(&ts[0], &ts[2]));
    }
}
