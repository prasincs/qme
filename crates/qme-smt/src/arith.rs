//! Linear Integer Arithmetic (LIA) expressions, Core-QME Tier-1 Refinement VCs,
//! untrusted Farkas/Chvátal-Gomory candidate proofs, and counterexample models.
//!
//! All types in this module are **untrusted** inputs or outputs around the small
//! trusted kernel in [`crate::kernel`]. In particular, constructing a [`FarkasProof`]
//! carries ZERO proof authority until verified by [`crate::kernel::verify_farkas_certificate`]
//! or [`crate::kernel::verify_farkas_cert`].

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Affine linear expression over integer variables: `constant + sum_v(coeff[v] * v)`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct LinearExpr {
    /// Non-zero variable coefficients in canonical sorted variable order.
    pub coeffs: BTreeMap<String, i128>,
    /// Constant integer offset.
    pub constant: i128,
}

impl LinearExpr {
    /// Zero expression `0`.
    pub fn zero() -> Self {
        Self::default()
    }

    /// Constant integer expression `c`.
    pub fn constant(c: i128) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: c,
        }
    }

    /// Single variable `1 * name`.
    pub fn var(name: impl Into<String>) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name.into(), 1);
        Self {
            coeffs,
            constant: 0,
        }
    }

    /// Single scaled variable `coeff * name`.
    pub fn term(coeff: i128, name: impl Into<String>) -> Self {
        let mut coeffs = BTreeMap::new();
        if coeff != 0 {
            coeffs.insert(name.into(), coeff);
        }
        Self {
            coeffs,
            constant: 0,
        }
    }

    /// Remove any zero-valued entries to keep canonical representation.
    pub fn canonicalize(&mut self) {
        self.coeffs.retain(|_, c| *c != 0);
    }

    /// Checked addition `self + rhs`.
    pub fn checked_add(&self, rhs: &Self) -> Result<Self, String> {
        let constant = self
            .constant
            .checked_add(rhs.constant)
            .ok_or_else(|| "i128 overflow in LinearExpr::checked_add constant".to_string())?;
        let mut coeffs = self.coeffs.clone();
        for (var, &c) in &rhs.coeffs {
            let entry = coeffs.entry(var.clone()).or_insert(0);
            *entry = entry
                .checked_add(c)
                .ok_or_else(|| format!("i128 overflow adding coefficient for `{var}`"))?;
        }
        coeffs.retain(|_, c| *c != 0);
        Ok(Self { coeffs, constant })
    }

    /// Checked negation `-self`.
    pub fn checked_neg(&self) -> Result<Self, String> {
        let constant = self
            .constant
            .checked_neg()
            .ok_or_else(|| "i128 overflow in LinearExpr::checked_neg constant".to_string())?;
        let mut coeffs = BTreeMap::new();
        for (var, &c) in &self.coeffs {
            if c != 0 {
                let neg = c
                    .checked_neg()
                    .ok_or_else(|| format!("i128 overflow negating coefficient for `{var}`"))?;
                coeffs.insert(var.clone(), neg);
            }
        }
        Ok(Self { coeffs, constant })
    }

    /// Checked subtraction `self - rhs`.
    pub fn checked_sub(&self, rhs: &Self) -> Result<Self, String> {
        let neg_rhs = rhs.checked_neg()?;
        self.checked_add(&neg_rhs)
    }

    /// Checked scalar multiplication `k * self`.
    pub fn checked_scale(&self, k: i128) -> Result<Self, String> {
        if k == 0 {
            return Ok(Self::zero());
        }
        let constant = self
            .constant
            .checked_mul(k)
            .ok_or_else(|| "i128 overflow scaling LinearExpr constant".to_string())?;
        let mut coeffs = BTreeMap::new();
        for (var, &c) in &self.coeffs {
            if c != 0 {
                let prod = c
                    .checked_mul(k)
                    .ok_or_else(|| format!("i128 overflow scaling `{var}`"))?;
                if prod != 0 {
                    coeffs.insert(var.clone(), prod);
                }
            }
        }
        Ok(Self { coeffs, constant })
    }

    /// Infallible convenience addition for constructing expressions in tests/VCs (panics on i128 overflow).
    pub fn add(&self, rhs: &Self) -> Self {
        self.checked_add(rhs)
            .expect("LinearExpr::add overflowed i128")
    }

    /// Infallible convenience subtraction for constructing expressions in tests/VCs.
    pub fn sub(&self, rhs: &Self) -> Self {
        self.checked_sub(rhs)
            .expect("LinearExpr::sub overflowed i128")
    }

    /// Infallible convenience scaling for constructing expressions in tests/VCs.
    pub fn scale(&self, k: i128) -> Self {
        self.checked_scale(k)
            .expect("LinearExpr::scale overflowed i128")
    }

    /// Evaluate the expression under an integer assignment (missing variables default to `0`).
    pub fn eval(&self, assignment: &BTreeMap<String, i128>) -> Option<i128> {
        let mut total = self.constant;
        for (var, &coeff) in &self.coeffs {
            if coeff == 0 {
                continue;
            }
            let val = assignment.get(var).copied().unwrap_or(0);
            let term = coeff.checked_mul(val)?;
            total = total.checked_add(term)?;
        }
        Some(total)
    }

    /// Collect all variable names occurring with non-zero coefficient.
    pub fn collect_vars(&self, out: &mut BTreeSet<String>) {
        for (var, &coeff) in &self.coeffs {
            if coeff != 0 {
                out.insert(var.clone());
            }
        }
    }
}

impl fmt::Display for LinearExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for (var, &coeff) in &self.coeffs {
            if coeff == 0 {
                continue;
            }
            if first {
                match coeff {
                    1 => write!(f, "{var}")?,
                    -1 => write!(f, "-{var}")?,
                    c => write!(f, "{c}*{var}")?,
                }
                first = false;
            } else if coeff > 0 {
                if coeff == 1 {
                    write!(f, " + {var}")?;
                } else {
                    write!(f, " + {coeff}*{var}")?;
                }
            } else if coeff == -1 {
                write!(f, " - {var}")?;
            } else {
                write!(f, " - {}*{var}", coeff.unsigned_abs())?;
            }
        }
        if first {
            write!(f, "{}", self.constant)
        } else if self.constant > 0 {
            write!(f, " + {}", self.constant)
        } else if self.constant < 0 {
            write!(f, " - {}", self.constant.unsigned_abs())
        } else {
            Ok(())
        }
    }
}

/// Canonical linear integer inequality in normal form: `sum_v(coeffs[v] * v) <= rhs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinearConstraint {
    coeffs: BTreeMap<String, i128>,
    rhs: i128,
}

impl LinearConstraint {
    /// Construct a canonical linear inequality `sum(coeffs[v] * v) <= rhs`.
    pub fn from_parts(mut coeffs: BTreeMap<String, i128>, rhs: i128) -> Self {
        coeffs.retain(|_, c| *c != 0);
        Self { coeffs, rhs }
    }

    /// Construct canonical form of `lhs <= rhs`.
    pub fn from_le(lhs: &LinearExpr, rhs: &LinearExpr) -> Result<Self, String> {
        // lhs - rhs <= 0  ==>  (lhs.coeffs - rhs.coeffs) * x <= rhs.constant - lhs.constant
        let diff = lhs.checked_sub(rhs)?;
        let bound = diff
            .constant
            .checked_neg()
            .ok_or_else(|| "i128 overflow computing LinearConstraint RHS".to_string())?;
        Ok(Self::from_parts(diff.coeffs, bound))
    }

    /// Construct canonical form of `lhs < rhs` over integers (`lhs - rhs <= -1`).
    pub fn from_lt(lhs: &LinearExpr, rhs: &LinearExpr) -> Result<Self, String> {
        let le = Self::from_le(lhs, rhs)?;
        let strict_rhs = le
            .rhs
            .checked_sub(1)
            .ok_or_else(|| "i128 overflow computing strict integer inequality RHS".to_string())?;
        Ok(Self::from_parts(le.coeffs, strict_rhs))
    }

    /// Variable coefficients on the left-hand side.
    pub fn coeffs(&self) -> &BTreeMap<String, i128> {
        &self.coeffs
    }

    /// Upper bound constant on the right-hand side.
    pub fn rhs(&self) -> i128 {
        self.rhs
    }

    /// Exact integer negation: `!(a*x <= b) <==> -a*x <= -b - 1`.
    pub fn negate_int(&self) -> Result<Self, String> {
        let mut neg_coeffs = BTreeMap::new();
        for (var, &c) in &self.coeffs {
            if c != 0 {
                let nc = c
                    .checked_neg()
                    .ok_or_else(|| format!("i128 overflow negating `{var}` coefficient"))?;
                neg_coeffs.insert(var.clone(), nc);
            }
        }
        let neg_rhs = self
            .rhs
            .checked_neg()
            .and_then(|v| v.checked_sub(1))
            .ok_or_else(|| "i128 overflow negating LinearConstraint RHS".to_string())?;
        Ok(Self::from_parts(neg_coeffs, neg_rhs))
    }

    /// Independently check whether an integer assignment satisfies `sum(a_v * x_v) <= rhs`.
    pub fn is_satisfied(&self, assignment: &BTreeMap<String, i128>) -> Option<bool> {
        let mut lhs_val: i128 = 0;
        for (var, &coeff) in &self.coeffs {
            let v = assignment.get(var).copied().unwrap_or(0);
            let term = coeff.checked_mul(v)?;
            lhs_val = lhs_val.checked_add(term)?;
        }
        Some(lhs_val <= self.rhs)
    }
}

impl fmt::Display for LinearConstraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let lhs = LinearExpr {
            coeffs: self.coeffs.clone(),
            constant: 0,
        };
        write!(f, "{lhs} <= {}", self.rhs)
    }
}

/// Linear integer comparison operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ArithOp {
    Le,
    Lt,
    Ge,
    Gt,
    Eq,
}

impl ArithOp {
    pub const fn discriminant(self) -> u8 {
        match self {
            Self::Le => 0,
            Self::Lt => 1,
            Self::Ge => 2,
            Self::Gt => 3,
            Self::Eq => 4,
        }
    }
}

impl fmt::Display for ArithOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Le => write!(f, "<="),
            Self::Lt => write!(f, "<"),
            Self::Ge => write!(f, ">="),
            Self::Gt => write!(f, ">"),
            Self::Eq => write!(f, "=="),
        }
    }
}

/// Atomic linear integer comparison `lhs <op> rhs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArithAtom {
    pub lhs: LinearExpr,
    pub op: ArithOp,
    pub rhs: LinearExpr,
}

impl ArithAtom {
    pub fn le(lhs: LinearExpr, rhs: LinearExpr) -> Self {
        Self {
            lhs,
            op: ArithOp::Le,
            rhs,
        }
    }

    pub fn lt(lhs: LinearExpr, rhs: LinearExpr) -> Self {
        Self {
            lhs,
            op: ArithOp::Lt,
            rhs,
        }
    }

    pub fn ge(lhs: LinearExpr, rhs: LinearExpr) -> Self {
        Self {
            lhs,
            op: ArithOp::Ge,
            rhs,
        }
    }

    pub fn gt(lhs: LinearExpr, rhs: LinearExpr) -> Self {
        Self {
            lhs,
            op: ArithOp::Gt,
            rhs,
        }
    }

    pub fn eq(lhs: LinearExpr, rhs: LinearExpr) -> Self {
        Self {
            lhs,
            op: ArithOp::Eq,
            rhs,
        }
    }

    /// Convert an assumption atom into equivalent canonical `<=` constraints.
    pub fn to_constraints(&self) -> Result<Vec<LinearConstraint>, String> {
        match self.op {
            ArithOp::Le => Ok(vec![LinearConstraint::from_le(&self.lhs, &self.rhs)?]),
            ArithOp::Lt => Ok(vec![LinearConstraint::from_lt(&self.lhs, &self.rhs)?]),
            ArithOp::Ge => Ok(vec![LinearConstraint::from_le(&self.rhs, &self.lhs)?]),
            ArithOp::Gt => Ok(vec![LinearConstraint::from_lt(&self.rhs, &self.lhs)?]),
            ArithOp::Eq => Ok(vec![
                LinearConstraint::from_le(&self.lhs, &self.rhs)?,
                LinearConstraint::from_le(&self.rhs, &self.lhs)?,
            ]),
        }
    }

    /// Convert the negation `!atom` into disjunctive branches (1 branch for inequalities,
    /// 2 branches `lhs > rhs` / `rhs > lhs` for `Eq`).
    pub fn negated_branches(&self) -> Result<Vec<LinearConstraint>, String> {
        match self.op {
            ArithOp::Le => Ok(vec![LinearConstraint::from_lt(&self.rhs, &self.lhs)?]),
            ArithOp::Lt => Ok(vec![LinearConstraint::from_le(&self.rhs, &self.lhs)?]),
            ArithOp::Ge => Ok(vec![LinearConstraint::from_lt(&self.lhs, &self.rhs)?]),
            ArithOp::Gt => Ok(vec![LinearConstraint::from_le(&self.lhs, &self.rhs)?]),
            ArithOp::Eq => Ok(vec![
                LinearConstraint::from_lt(&self.rhs, &self.lhs)?,
                LinearConstraint::from_lt(&self.lhs, &self.rhs)?,
            ]),
        }
    }

    /// Independently evaluate this atomic comparison under an integer assignment.
    pub fn eval(&self, assignment: &BTreeMap<String, i128>) -> Option<bool> {
        let l = self.lhs.eval(assignment)?;
        let r = self.rhs.eval(assignment)?;
        Some(match self.op {
            ArithOp::Le => l <= r,
            ArithOp::Lt => l < r,
            ArithOp::Ge => l >= r,
            ArithOp::Gt => l > r,
            ArithOp::Eq => l == r,
        })
    }

    pub fn collect_vars(&self, out: &mut BTreeSet<String>) {
        self.lhs.collect_vars(out);
        self.rhs.collect_vars(out);
    }
}

impl fmt::Display for ArithAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {} {}", self.lhs, self.op, self.rhs)
    }
}

/// Core-QME Tier-1 Linear Integer Arithmetic Refinement Verification Condition:
/// `assumptions[0] && ... && assumptions[p-1] ==> goals[0] && ... && goals[q-1]`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementVc {
    pub name: String,
    pub assumptions: Vec<ArithAtom>,
    pub goals: Vec<ArithAtom>,
}

impl RefinementVc {
    pub fn new(
        name: impl Into<String>,
        assumptions: Vec<ArithAtom>,
        goals: Vec<ArithAtom>,
    ) -> Self {
        Self {
            name: name.into(),
            assumptions,
            goals,
        }
    }

    /// All integer variable names occurring in assumptions or goals.
    pub fn variables(&self) -> BTreeSet<String> {
        let mut vars = BTreeSet::new();
        for a in &self.assumptions {
            a.collect_vars(&mut vars);
        }
        for g in &self.goals {
            g.collect_vars(&mut vars);
        }
        vars
    }

    /// Deterministically expand `assumptions ==> /\ goals` into conjunctive refutation
    /// obligations `assumptions /\ !goal_branch`.
    ///
    /// The VC is valid iff EVERY returned linear inequality system is unsatisfiable.
    pub fn obligations(&self) -> Result<Vec<Vec<LinearConstraint>>, String> {
        let mut base = Vec::new();
        for assumption in &self.assumptions {
            base.extend(assumption.to_constraints()?);
        }

        let mut systems = Vec::new();
        for goal in &self.goals {
            for neg_goal in goal.negated_branches()? {
                let mut sys = base.clone();
                sys.push(neg_goal);
                systems.push(sys);
            }
        }
        Ok(systems)
    }

    /// Independently verify that `assignment` is a genuine counterexample to this VC:
    /// every assumption evaluates to `true` AND at least one goal evaluates to `false`.
    pub fn is_counterexample(&self, assignment: &BTreeMap<String, i128>) -> bool {
        for assumption in &self.assumptions {
            if assumption.eval(assignment) != Some(true) {
                return false;
            }
        }
        self.goals
            .iter()
            .any(|goal| goal.eval(assignment) == Some(false))
    }

    /// Helper: Core-QME `Array<T, n>` bounds VC.
    ///
    /// Given `0 <= i`, `i < n`, and `n <= cap`, prove `0 <= i && i < cap`.
    pub fn array_bounds_vc() -> Self {
        let i = LinearExpr::var("i");
        let n = LinearExpr::var("n");
        let cap = LinearExpr::var("cap");
        let zero = LinearExpr::constant(0);
        Self::new(
            "array_bounds",
            vec![
                ArithAtom::ge(i.clone(), zero.clone()),
                ArithAtom::lt(i.clone(), n.clone()),
                ArithAtom::le(n, cap.clone()),
            ],
            vec![ArithAtom::ge(i.clone(), zero), ArithAtom::lt(i, cap)],
        )
    }

    /// Helper: Core-QME `carry_split(x, width)` width-bound VC (`ADR-017`).
    ///
    /// Given `width` in `1..=62`, `x == lo + carry * 2^width`, `0 <= lo < 2^width`,
    /// `0 <= carry <= max_carry`, prove `0 <= lo`, `lo < 2^width`, and
    /// `x < (max_carry + 1) * 2^width`.
    pub fn carry_split_bounds_vc(width: u32, max_carry: i128) -> Self {
        let radix: i128 = 1_i128 << width;
        let x = LinearExpr::var("x");
        let lo = LinearExpr::var("lo");
        let carry = LinearExpr::var("carry");
        let zero = LinearExpr::constant(0);
        let radix_expr = LinearExpr::constant(radix);
        let rhs_split = lo.add(&carry.scale(radix));
        let x_upper = LinearExpr::constant((max_carry + 1) * radix);
        Self::new(
            format!("carry_split_w{width}"),
            vec![
                ArithAtom::eq(x.clone(), rhs_split),
                ArithAtom::ge(lo.clone(), zero.clone()),
                ArithAtom::lt(lo.clone(), radix_expr.clone()),
                ArithAtom::ge(carry.clone(), zero.clone()),
                ArithAtom::le(carry, LinearExpr::constant(max_carry)),
            ],
            vec![
                ArithAtom::ge(lo.clone(), zero),
                ArithAtom::lt(lo, radix_expr),
                ArithAtom::lt(x, x_upper),
            ],
        )
    }

    /// Helper: Core-QME monotone loop `decreases` termination measure VC (`n - i`).
    ///
    /// Given `0 <= i`, `i < n`, `next_i == i + 1`, prove `n - next_i >= 0` and
    /// `n - next_i < n - i`.
    pub fn decreases_measure_vc() -> Self {
        let i = LinearExpr::var("i");
        let next_i = LinearExpr::var("next_i");
        let n = LinearExpr::var("n");
        let zero = LinearExpr::constant(0);
        let one = LinearExpr::constant(1);
        let measure_now = n.sub(&i);
        let measure_next = n.sub(&next_i);
        Self::new(
            "loop_decreases_measure",
            vec![
                ArithAtom::ge(i.clone(), zero.clone()),
                ArithAtom::lt(i.clone(), n),
                ArithAtom::eq(next_i, i.add(&one)),
            ],
            vec![
                ArithAtom::ge(measure_next.clone(), zero),
                ArithAtom::lt(measure_next, measure_now),
            ],
        )
    }

    /// Helper: Core-QME `valid_radix` positivity & minimum-limb coverage VC (`ADR-017`).
    ///
    /// Given `radix >= 1`, `limbs >= 1`, and `radix * limbs >= field_bits` instantiated
    /// at a compile-time radix `comptime_radix`, prove `limbs >= ceil(field_bits / comptime_radix)`
    /// and `limbs >= 1`.
    pub fn valid_radix_vc(comptime_radix: i128, field_bits: i128) -> Self {
        let limbs = LinearExpr::var("limbs");
        let min_limbs = (field_bits + comptime_radix - 1) / comptime_radix;
        Self::new(
            format!("valid_radix_r{comptime_radix}_b{field_bits}"),
            vec![
                ArithAtom::ge(limbs.scale(comptime_radix), LinearExpr::constant(field_bits)),
                ArithAtom::ge(limbs.clone(), LinearExpr::constant(1)),
            ],
            vec![
                ArithAtom::ge(limbs.clone(), LinearExpr::constant(1)),
                ArithAtom::ge(limbs, LinearExpr::constant(min_limbs)),
            ],
        )
    }
}

/// Optional Chvátal-Gomory integer rounding cut derived from existing constraints:
/// combine existing constraints with non-negative `multipliers`, check every variable
/// coefficient is divisible by `divisor > 0`, and floor-divide the RHS.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChvatalCut {
    pub multipliers: Vec<i128>,
    pub divisor: i128,
}

/// Untrusted Farkas refutation proof for a single conjunctive linear inequality system.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FarkasObligationProof {
    /// Optional integer rounding cuts appended to the constraint system before the
    /// final Farkas combination.
    #[serde(default)]
    pub cuts: Vec<ChvatalCut>,
    /// Non-negative multipliers `c_k >= 0` combining all constraints (including cuts)
    /// into `0 <= rhs` with `rhs <= -1`.
    pub multipliers: Vec<i128>,
}

/// Untrusted candidate Farkas proof covering every refutation obligation of a [`RefinementVc`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FarkasProof {
    /// Optional SHA-256 commitment to the [`RefinementVc`] being proved.
    /// If present and mismatched, the kernel MUST reject fail-closed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_vc_sha256: Option<String>,
    /// One [`FarkasObligationProof`] per obligation returned by [`RefinementVc::obligations`].
    pub obligations: Vec<FarkasObligationProof>,
}

/// Concrete satisfying assignment / counterexample model independently verified
/// against the formula or refinement VC.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CounterexampleModel {
    /// Satisfying Boolean assignment mapping 1-indexed CNF variable IDs to truth values.
    Boolean(BTreeMap<u32, bool>),
    /// Satisfying integer assignment falsifying a [`RefinementVc`].
    Integer(BTreeMap<String, i128>),
}

impl CounterexampleModel {
    pub fn as_bool_map(&self) -> Option<&BTreeMap<u32, bool>> {
        match self {
            Self::Boolean(m) => Some(m),
            Self::Integer(_) => None,
        }
    }

    pub fn as_int_map(&self) -> Option<&BTreeMap<String, i128>> {
        match self {
            Self::Integer(m) => Some(m),
            Self::Boolean(_) => None,
        }
    }

    pub fn get_bool(&self, var: u32) -> Option<bool> {
        self.as_bool_map().and_then(|m| m.get(&var).copied())
    }

    pub fn get_int(&self, var: &str) -> Option<i128> {
        self.as_int_map().and_then(|m| m.get(var).copied())
    }

    pub fn to_summary(&self) -> String {
        match self {
            Self::Boolean(m) => m
                .iter()
                .map(|(k, v)| format!("x{k}={v}"))
                .collect::<Vec<_>>()
                .join(", "),
            Self::Integer(m) => m
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", "),
        }
    }
}

impl fmt::Display for CounterexampleModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_summary())
    }
}
