//! AST definitions for the standalone `.qme` Rust+Sub-DSL language (`ADR-011`).

use crate::effects::ControlFlowLinearity;
use crate::modes::{Linearity, Locality, Mode, Uniqueness};
use crate::qtt::Grade;
use crate::zoom::LivenessBadge;
use serde::{Deserialize, Serialize};
use std::fmt;

/// Source location span (1-indexed line & column).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// A parsed `.qme` module plus any `// expect-error:` or `; expect-error:` test directives.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program {
    pub items: Vec<Item>,
    pub expected_errors: Vec<String>,
}

/// Top-level declaration in a `.qme` file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Item {
    Effect(EffectDecl),
    Spec(SpecDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    ExternFn(ExternFnDecl),
    Fn(FnDecl),
    Zoom(ZoomDecl),
    ZoomChain(ZoomChainDecl),
}

/// `struct Point { x: Int, y: Int }` or `struct Pair<A, B> { first: A, second: B }`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructDecl {
    pub name: String,
    #[serde(default)]
    pub type_params: Vec<String>,
    pub fields: Vec<StructField>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructField {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

/// `enum RBTree { Leaf, Node(Int, RBTree, Int, RBTree) }` or `enum Maybe<T> { Nothing, Just(T) }`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumDecl {
    pub name: String,
    #[serde(default)]
    pub type_params: Vec<String>,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumVariant {
    pub name: String,
    pub fields: Vec<TypeExpr>,
    /// Optional per-variant `Prop_0` refinement invariant (`where pred`) per `ADR-018`.
    #[serde(default)]
    pub refinement: Option<Expr>,
    pub span: Span,
}

/// `effect Yield : LinearOneShot { op yield() -> () }`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectDecl {
    pub name: String,
    pub cfl: ControlFlowLinearity,
    pub ops: Vec<EffectOp>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectOp {
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub span: Span,
}

/// `spec SieveSpec { predicate ...; invariant ...; op ...; }`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecDecl {
    pub name: String,
    pub predicates: Vec<SpecPredicate>,
    pub invariants: Vec<Expr>,
    pub ops: Vec<SpecOp>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecPredicate {
    pub name: String,
    pub params: Vec<Param>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecOp {
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub ensures: Option<Expr>,
    pub span: Span,
}

/// `extern fn name(params) -> RetTy ! (Eff1 + Eff2);`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternFnDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub effects: Vec<String>,
    pub span: Span,
}

/// `[comptime] fn name<T>(params) -> RetTy ! (Eff1 + Eff2) { body }`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FnDecl {
    pub is_comptime: bool,
    pub name: String,
    #[serde(default)]
    pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret_ty: TypeExpr,
    pub effects: Vec<String>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    pub grade: Grade,
    pub mode: Mode,
    #[serde(default)]
    pub is_secret: bool,
    pub ty: TypeExpr,
    pub span: Span,
}

/// Qualified type expression with optional QTT grade, 3-axis mode, `secret` qualifier, dependent indices, or refinement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeExpr {
    pub grade: Grade,
    pub mode: Mode,
    #[serde(default)]
    pub is_secret: bool,
    pub kind: TypeKind,
}

impl TypeExpr {
    pub fn unit() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Unit,
        }
    }

    pub fn int() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Int,
        }
    }

    pub fn nat() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Nat,
        }
    }

    pub fn float() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Float,
        }
    }

    pub fn u8_ty() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::U8,
        }
    }

    pub fn u32_ty() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::U32,
        }
    }

    pub fn u64_ty() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::U64,
        }
    }

    pub fn i64_ty() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::I64,
        }
    }

    pub fn usize_ty() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Usize,
        }
    }

    pub fn bool_ty() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Bool,
        }
    }

    pub fn string() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::String,
        }
    }

    pub fn view() -> Self {
        Self {
            grade: Grade::Zero,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::View,
        }
    }

    pub fn tuple(elems: Vec<TypeExpr>) -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Tuple(elems),
        }
    }

    pub fn array(elem: Option<TypeExpr>) -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Named {
                name: "Array".to_string(),
                type_args: elem.into_iter().collect(),
                value_indices: Vec::new(),
            },
        }
    }

    pub fn named(name: impl Into<String>) -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Named {
                name: name.into(),
                type_args: Vec::new(),
                value_indices: Vec::new(),
            },
        }
    }

    pub fn named_with_args(name: impl Into<String>, type_args: Vec<TypeExpr>) -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Named {
                name: name.into(),
                type_args,
                value_indices: Vec::new(),
            },
        }
    }

    pub fn lazy(inner: TypeExpr) -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Lazy(Box::new(inner)),
        }
    }

    pub fn infer() -> Self {
        Self {
            grade: Grade::Omega,
            mode: Mode::global_shared(),
            is_secret: false,
            kind: TypeKind::Infer,
        }
    }

    pub fn is_view(&self) -> bool {
        matches!(self.kind, TypeKind::View)
    }

    pub fn cap_effect_name(&self) -> Option<&str> {
        match &self.kind {
            TypeKind::Cap(eff) => Some(eff.as_str()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeKind {
    Unit,
    Bool,
    Nat,
    Int,
    Float,
    U8,
    U32,
    U64,
    I64,
    Usize,
    String,
    View,
    Cap(String),
    Named {
        name: String,
        type_args: Vec<TypeExpr>,
        /// First-class CBPV value expressions indexing a dependent type (e.g. `Vec<Int, n>`).
        value_indices: Vec<Expr>,
    },
    /// Refinement type `{ var : Base | pred }` where `pred` is a first-class `Prop_0` AST.
    Refined {
        var: String,
        base: Box<TypeExpr>,
        pred: Box<Expr>,
    },
    Tuple(Vec<TypeExpr>),
    Fn {
        closure_mode: Mode,
        params: Vec<TypeExpr>,
        ret: Box<TypeExpr>,
        effects: Vec<String>,
    },
    /// Explicit CBPV suspended thunk type `Lazy<T>` (`once Lazy<T>` single-force or `many Lazy<T>` memoized).
    Lazy(Box<TypeExpr>),
    /// Inferred parameter type (e.g. untyped Rust-syntax closure parameter `|x| x * x`).
    Infer,
}

/// Explicit Event-B witness declaration `witness name := expr;` (first-class pure `Prop_0` expr).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessDecl {
    pub name: String,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZoomModeRule {
    pub binding: String,
    pub low_mode: Mode,
    pub high_mode: Option<Mode>,
    pub lexical_discharge_proved: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZoomEffectRule {
    pub effect: String,
    pub is_private_provide: bool,
    pub outer_context_cannot_intercept: bool,
    pub retained_in_high: bool,
    pub span: Span,
}

/// Opt-in explicit Verified Semantic Zoom block (`zoom [name:] L1 <=[LIVE] L2 { ... }`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZoomDecl {
    pub name: String,
    pub source_layer: String,
    pub target_layer: String,
    pub proven_badge: LivenessBadge,
    pub claimed_badge: LivenessBadge,
    pub sequential_bounded: bool,
    pub invariants: Vec<Expr>,
    pub witnesses: Vec<WitnessDecl>,
    pub mode_rules: Vec<ZoomModeRule>,
    pub effect_rules: Vec<ZoomEffectRule>,
    pub span: Span,
}

/// Vertical chain composition block (`zoom_chain Channel <=[LIVE] { edges: [E01, E12, E23]; allow_ts_lift: true; }`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZoomChainDecl {
    pub name: String,
    pub edges: Vec<String>,
    pub claimed_badge: LivenessBadge,
    pub allow_ts_lift: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail_expr: Option<Box<Expr>>,
    pub span: Span,
}

/// Statement inside a Grade-0 `proof { ... }` sub-DSL block (`Prop_0`, erased before MIR).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProofStmt {
    Decreases(Expr, Span),
    Assert(Expr, Span),
    DefEq { lhs: Expr, rhs: Expr, span: Span },
}

/// Single binding inside a tuple destructuring `let (a, mut b) = expr;`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TupleBinding {
    pub name: String,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stmt {
    Let {
        name: String,
        mutable: bool,
        grade: Grade,
        mode: Mode,
        #[serde(default)]
        is_secret: bool,
        #[serde(default)]
        is_comptime: bool,
        ty: Option<TypeExpr>,
        value: Expr,
        span: Span,
    },
    /// Tuple destructuring binding: `let (a, b) = expr;`
    LetTuple {
        bindings: Vec<TupleBinding>,
        grade: Grade,
        mode: Mode,
        #[serde(default)]
        is_secret: bool,
        #[serde(default)]
        is_comptime: bool,
        ty: Option<TypeExpr>,
        value: Expr,
        span: Span,
    },
    Assign {
        name: String,
        value: Expr,
        span: Span,
    },
    /// In-place array index assignment sugar: `arr[i] = val;` (requires `unique` mode).
    IndexAssign {
        target: String,
        index: Expr,
        value: Expr,
        span: Span,
    },
    /// Mutable struct field assignment: `s.field = val;` (requires `mut` or `unique` binding).
    FieldAssign {
        target: String,
        field: String,
        value: Expr,
        span: Span,
    },
    /// Exit innermost enclosing `for`/`while`/`loop`.
    Break {
        span: Span,
    },
    /// Skip to next iteration of innermost enclosing `for`/`while`/`loop`.
    Continue {
        span: Span,
    },
    Return {
        value: Expr,
        span: Span,
    },
    /// Per-binding lexical abortive discharge: `defer guard => release(guard) { body }`
    Defer {
        binding: String,
        cleanup: Expr,
        body: Block,
        span: Span,
    },
    /// Bounded range loop (`for n in 2..=20 { ... }` or `for i in 0..n { ... }`), `TS` by construction.
    For {
        var: String,
        start: Expr,
        end: Expr,
        inclusive: bool,
        body: Block,
        span: Span,
    },
    While {
        cond: Expr,
        body: Block,
        span: Span,
    },
    Loop {
        body: Block,
        span: Span,
    },
    If {
        cond: Expr,
        then_block: Block,
        else_block: Option<Block>,
        span: Span,
    },
    /// Grade-0 `Prop_0` proof-hint block: `proof { decreases worklist.len(); assert ...; }` (erases to `()`).
    ProofBlock {
        stmts: Vec<ProofStmt>,
        span: Span,
    },
    /// Grade-0 observational block: `obs { #probe(p, flags); }` (erases to `()` before MIR).
    ObsBlock {
        exprs: Vec<Expr>,
        span: Span,
    },
    Expr {
        expr: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::BitAnd => "&",
            Self::BitOr => "|",
            Self::BitXor => "^",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::And => "&&",
            Self::Or => "||",
            Self::Implies => "=>",
        };
        write!(f, "{s}")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnOp {
    Not,
    Neg,
}

impl fmt::Display for UnOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Not => write!(f, "!"),
            Self::Neg => write!(f, "-"),
        }
    }
}

/// Pattern inside a `match` arm supporting nested ADTs, tuples, structs, literals, and wildcards.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Pattern {
    Wildcard(Span),
    Unit(Span),
    Int(i128, Span),
    Bool(bool, Span),
    Var(String, Span),
    Tuple(Vec<Pattern>, Span),
    Struct {
        name: String,
        fields: Vec<(String, Pattern)>,
        rest: bool,
        span: Span,
    },
    Enum {
        enum_name: Option<String>,
        variant: String,
        fields: Vec<Pattern>,
        span: Span,
    },
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Self::Wildcard(s)
            | Self::Unit(s)
            | Self::Int(_, s)
            | Self::Bool(_, s)
            | Self::Var(_, s)
            | Self::Tuple(_, s)
            | Self::Struct { span: s, .. }
            | Self::Enum { span: s, .. } => *s,
        }
    }
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Wildcard(_) => write!(f, "_"),
            Self::Unit(_) => write!(f, "()"),
            Self::Int(n, _) => write!(f, "{n}"),
            Self::Bool(b, _) => write!(f, "{b}"),
            Self::Var(v, _) => write!(f, "{v}"),
            Self::Tuple(pats, _) => {
                write!(f, "(")?;
                for (i, p) in pats.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{p}")?;
                }
                write!(f, ")")
            }
            Self::Struct {
                name, fields, rest, ..
            } => {
                write!(f, "{name} {{ ")?;
                for (i, (k, p)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k}: {p}")?;
                }
                if *rest {
                    if !fields.is_empty() {
                        write!(f, ", ")?;
                    }
                    write!(f, "..")?;
                }
                write!(f, " }}")
            }
            Self::Enum {
                enum_name,
                variant,
                fields,
                ..
            } => {
                if let Some(en) = enum_name {
                    write!(f, "{en}::{variant}")?;
                } else {
                    write!(f, "{variant}")?;
                }
                if !fields.is_empty() {
                    write!(f, "(")?;
                    for (i, p) in fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{p}")?;
                    }
                    write!(f, ")")?;
                }
                Ok(())
            }
        }
    }
}

/// Single arm inside a `match` expression.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

/// User-defined handler clause inside `provide cap : Cap<Eff> with { op name(params) [-> RetTy] { body } } in { ... }`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HandlerOpClause {
    pub name: String,
    pub params: Vec<Param>,
    #[serde(default)]
    pub ret_ty: Option<TypeExpr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Expr {
    Unit(Span),
    Int(i128, Span),
    Float(String, Span),
    Bool(bool, Span),
    Str(String, Span),
    Var(String, Span),
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    Unary {
        op: UnOp,
        operand: Box<Expr>,
        span: Span,
    },
    Call {
        callee: String,
        args: Vec<Expr>,
        span: Span,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<Expr>,
        span: Span,
    },
    Field {
        base: Box<Expr>,
        field: String,
        span: Span,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
        span: Span,
    },
    Tuple(Vec<Expr>, Span),
    /// Array literal `[e1, e2, e3]`
    ArrayLit(Vec<Expr>, Span),
    /// Struct literal `Point { x: 1, y: 2 }` or functional FBIP struct update `Point { ..p, x: 1 }`
    StructLit {
        name: String,
        fields: Vec<(String, Expr)>,
        #[serde(default)]
        base: Option<Box<Expr>>,
        span: Span,
    },
    /// Exhaustive/wildcard pattern matching expression `match scrutinee { pat => body, ... }`
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
        span: Span,
    },
    /// Lexical local region: `region r { ... }` (prevents `local` values escaping without `'a`).
    Region {
        name: String,
        body: Block,
        span: Span,
    },
    /// Lexical capability handler: `provide y : Cap<Yield> { ... }` or
    /// `provide y : Cap<Yield> with { op step(acc: Int) -> Int { ... } } in { ... }`.
    Provide {
        cap_name: String,
        effect_name: String,
        #[serde(default)]
        clauses: Vec<HandlerOpClause>,
        body: Block,
        span: Span,
    },
    /// Capability-directed effect operation: `perform cap.op(args...)`
    Perform {
        cap: String,
        op: String,
        args: Vec<Expr>,
        span: Span,
    },
    /// Mode-annotated closure: `fn[many](x: Int) => expr` or Rust-syntax local closure `|x: Int| expr`
    Closure {
        mode: Mode,
        params: Vec<Param>,
        body: Box<Expr>,
        span: Span,
    },
    /// CBPV thunk value `thunk(expr)`
    Thunk {
        body: Box<Expr>,
        span: Span,
    },
    /// Explicit CBPV lazy thunk `lazy { expr }` (`once Lazy<T>` single-force or `many Lazy<T>` memoized)
    Lazy {
        body: Box<Expr>,
        span: Span,
    },
    /// Grade-0 `Obs_0` live probe `#probe(e1, e2, ...)`
    ObsProbe {
        args: Vec<Expr>,
        span: Span,
    },
    /// Grade-0 `Obs_0` diagram `#diagram[label](args...)`
    ObsDiagram {
        label: String,
        args: Vec<Expr>,
        span: Span,
    },
    /// Explicit `T-DefEq-Pure` check `defeq(lhs, rhs)` in `Prop_0`
    DefEq {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    /// First-class `Prop_0` universal quantifier: `forall x: Nat. body`
    Forall {
        var: String,
        ty: String,
        body: Box<Expr>,
        span: Span,
    },
    /// First-class `Prop_0` existential quantifier: `exists x: Nat. body`
    Exists {
        var: String,
        ty: String,
        body: Box<Expr>,
        span: Span,
    },
    Block(Block),
}

impl Expr {
    pub fn span(&self) -> Span {
        match self {
            Self::Unit(s)
            | Self::Int(_, s)
            | Self::Float(_, s)
            | Self::Bool(_, s)
            | Self::Str(_, s)
            | Self::Var(_, s)
            | Self::Binary { span: s, .. }
            | Self::Unary { span: s, .. }
            | Self::Call { span: s, .. }
            | Self::MethodCall { span: s, .. }
            | Self::Field { span: s, .. }
            | Self::Index { span: s, .. }
            | Self::Tuple(_, s)
            | Self::ArrayLit(_, s)
            | Self::StructLit { span: s, .. }
            | Self::Match { span: s, .. }
            | Self::Region { span: s, .. }
            | Self::Provide { span: s, .. }
            | Self::Perform { span: s, .. }
            | Self::Closure { span: s, .. }
            | Self::Thunk { span: s, .. }
            | Self::Lazy { span: s, .. }
            | Self::ObsProbe { span: s, .. }
            | Self::ObsDiagram { span: s, .. }
            | Self::DefEq { span: s, .. }
            | Self::Forall { span: s, .. }
            | Self::Exists { span: s, .. } => *s,
            Self::Block(b) => b.span,
        }
    }
}

/// Helper to build a mode from partial axis overrides on top of `(aliased, many, global)`.
pub fn mode_with_overrides(
    uniqueness: Option<Uniqueness>,
    linearity: Option<Linearity>,
    locality: Option<Locality>,
) -> Mode {
    Mode::new(
        uniqueness.unwrap_or(Uniqueness::Aliased),
        linearity.unwrap_or(Linearity::Many),
        locality.unwrap_or(Locality::Global),
    )
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unit(_) => write!(f, "()"),
            Self::Int(n, _) => write!(f, "{n}"),
            Self::Float(s, _) => write!(f, "{s}"),
            Self::Bool(b, _) => write!(f, "{b}"),
            Self::Str(s, _) => write!(f, "{s:?}"),
            Self::Var(v, _) => write!(f, "{v}"),
            Self::Binary { op, lhs, rhs, .. } => write!(f, "({lhs} {op} {rhs})"),
            Self::Unary { op, operand, .. } => write!(f, "{op}{operand}"),
            Self::Call { callee, args, .. } => {
                write!(f, "{callee}(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
            Self::MethodCall {
                receiver,
                method,
                args,
                ..
            } => {
                write!(f, "{receiver}.{method}(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
            Self::Field { base, field, .. } => write!(f, "{base}.{field}"),
            Self::Index { base, index, .. } => write!(f, "{base}[{index}]"),
            Self::Tuple(elems, _) => {
                write!(f, "(")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{e}")?;
                }
                write!(f, ")")
            }
            Self::ArrayLit(elems, _) => {
                write!(f, "[")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{e}")?;
                }
                write!(f, "]")
            }
            Self::StructLit {
                name, fields, base, ..
            } => {
                write!(f, "{name} {{ ")?;
                if let Some(b) = base {
                    write!(f, "..{b}")?;
                    if !fields.is_empty() {
                        write!(f, ", ")?;
                    }
                }
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                write!(f, " }}")
            }
            Self::Match {
                scrutinee, arms, ..
            } => {
                write!(f, "match {scrutinee} {{ ")?;
                for (i, arm) in arms.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{} => {}", arm.pattern, arm.body)?;
                }
                write!(f, " }}")
            }
            Self::Region { name, .. } => write!(f, "region {name} {{ ... }}"),
            Self::Provide {
                cap_name,
                effect_name,
                ..
            } => write!(f, "provide {cap_name}: Cap<{effect_name}> {{ ... }}"),
            Self::Perform { cap, op, args, .. } => {
                write!(f, "perform {cap}.{op}(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
            Self::Closure { mode, body, .. } => write!(f, "fn[{mode}](...) => {body}"),
            Self::Thunk { body, .. } => write!(f, "thunk({body})"),
            Self::Lazy { body, .. } => write!(f, "lazy {{ {body} }}"),
            Self::ObsProbe { args, .. } => {
                write!(f, "#probe(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ")")
            }
            Self::ObsDiagram { label, .. } => write!(f, "#diagram[{label}]"),
            Self::DefEq { lhs, rhs, .. } => write!(f, "defeq({lhs}, {rhs})"),
            Self::Forall { var, ty, body, .. } => write!(f, "forall {var}: {ty}. {body}"),
            Self::Exists { var, ty, body, .. } => write!(f, "exists {var}: {ty}. {body}"),
            Self::Block(_) => write!(f, "{{ ... }}"),
        }
    }
}
