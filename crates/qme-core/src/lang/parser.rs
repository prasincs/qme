//! Recursive-descent parser for standalone `.qme` Rust+Sub-DSL files (`ADR-011`).
//!
//! All `invariant`, `ensures`, `decreases`, `witness`, and dependent index clauses parse
//! directly into first-class AST expressions (never opaque strings).

use crate::effects::ControlFlowLinearity;
use crate::lang::ast::{
    BinOp, Block, EffectDecl, EffectOp, EnumDecl, EnumVariant, Expr, ExternFnDecl, FnDecl,
    HandlerOpClause, Item, MatchArm, Param, Pattern, Program, ProofStmt, Span, SpecDecl, SpecOp,
    SpecPredicate, Stmt, StructDecl, StructField, TupleBinding, TypeExpr, TypeKind, UnOp,
    WitnessDecl, ZoomChainDecl, ZoomDecl, ZoomEffectRule, ZoomModeRule, mode_with_overrides,
};
use crate::lang::lexer::{Token, TokenKind, lex};
use crate::modes::{Linearity, Locality, Mode, Uniqueness};
use crate::qtt::Grade;
use crate::zoom::LivenessBadge;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub span: Span,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: parse error: {}", self.span, self.message)
    }
}

impl std::error::Error for ParseError {}

/// Parses a `.qme` source string into a [`Program`].
pub fn parse_program(source: &str) -> Result<Program, ParseError> {
    let lexed = lex(source).map_err(|e| ParseError {
        message: e.message,
        span: e.span,
    })?;
    let mut parser = Parser {
        tokens: lexed.tokens,
        pos: 0,
        in_type_args: false,
        no_struct_literal: false,
    };
    let mut items = Vec::new();
    while !parser.at_eof() {
        items.push(parser.parse_item()?);
    }
    Ok(Program {
        items,
        expected_errors: lexed.expected_errors,
    })
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    in_type_args: bool,
    no_struct_literal: bool,
}

impl Parser {
    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("EOF token"))
    }

    fn peek_n(&self, offset: usize) -> &Token {
        self.tokens
            .get(self.pos + offset)
            .unwrap_or_else(|| self.tokens.last().expect("EOF token"))
    }

    fn span(&self) -> Span {
        self.peek().span
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Eof)
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if !self.at_eof() {
            self.pos += 1;
        }
        tok
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokenKind::Ident(s) if s == kw)
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.is_kw(kw) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<Span, ParseError> {
        let span = self.span();
        if self.eat_kw(kw) {
            Ok(span)
        } else {
            Err(ParseError {
                message: format!("expected keyword `{kw}`, found `{:?}`", self.peek().kind),
                span,
            })
        }
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if &self.peek().kind == kind {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: TokenKind) -> Result<Span, ParseError> {
        let span = self.span();
        if self.peek().kind == kind {
            self.bump();
            Ok(span)
        } else {
            Err(ParseError {
                message: format!("expected `{kind:?}`, found `{:?}`", self.peek().kind),
                span,
            })
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), ParseError> {
        let tok = self.bump();
        match tok.kind {
            TokenKind::Ident(s) => Ok((s, tok.span)),
            other => Err(ParseError {
                message: format!("expected identifier, found `{other:?}`"),
                span: tok.span,
            }),
        }
    }

    fn parse_item(&mut self) -> Result<Item, ParseError> {
        if self.is_kw("effect") {
            Ok(Item::Effect(self.parse_effect_decl()?))
        } else if self.is_kw("spec") {
            Ok(Item::Spec(self.parse_spec_decl()?))
        } else if self.is_kw("struct") {
            Ok(Item::Struct(self.parse_struct_decl()?))
        } else if self.is_kw("enum") {
            Ok(Item::Enum(self.parse_enum_decl()?))
        } else if self.is_kw("extern") {
            Ok(Item::ExternFn(self.parse_extern_fn_decl()?))
        } else if self.is_kw("fn") || self.is_kw("comptime") {
            Ok(Item::Fn(self.parse_fn_decl()?))
        } else if self.is_kw("zoom") {
            Ok(Item::Zoom(self.parse_zoom_decl()?))
        } else if self.is_kw("zoom_chain") {
            Ok(Item::ZoomChain(self.parse_zoom_chain_decl()?))
        } else {
            Err(ParseError {
                message: format!(
                    "expected top-level item (`effect`, `spec`, `struct`, `enum`, `extern fn`, `[comptime] fn`, `zoom`, or `zoom_chain`), found `{:?}`",
                    self.peek().kind
                ),
                span: self.span(),
            })
        }
    }

    fn parse_struct_decl(&mut self) -> Result<StructDecl, ParseError> {
        let span = self.expect_kw("struct")?;
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_optional_type_params()?;
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let f_span = self.span();
            let (f_name, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;
            fields.push(StructField {
                name: f_name,
                ty,
                span: f_span,
            });
            if !(self.eat(&TokenKind::Comma) || self.eat(&TokenKind::Semi)) {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(StructDecl {
            name,
            type_params,
            fields,
            span,
        })
    }

    fn parse_enum_decl(&mut self) -> Result<EnumDecl, ParseError> {
        let span = self.expect_kw("enum")?;
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_optional_type_params()?;
        self.expect(TokenKind::LBrace)?;
        let mut variants = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let v_span = self.span();
            let (v_name, _) = self.expect_ident()?;
            let mut fields = Vec::new();
            if self.eat(&TokenKind::LParen) {
                while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                    // Optional named payload label `label: Type` inside tuple variant
                    if matches!(self.peek().kind, TokenKind::Ident(_))
                        && matches!(self.peek_n(1).kind, TokenKind::Colon)
                    {
                        self.bump();
                        self.bump();
                    }
                    fields.push(self.parse_type()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RParen)?;
            }
            let refinement = if self.eat_kw("where") {
                let prev_no_struct = self.no_struct_literal;
                self.no_struct_literal = true;
                let pred = self.parse_expr()?;
                self.no_struct_literal = prev_no_struct;
                Some(pred)
            } else {
                None
            };
            variants.push(EnumVariant {
                name: v_name,
                fields,
                refinement,
                span: v_span,
            });
            if !(self.eat(&TokenKind::Comma) || self.eat(&TokenKind::Semi)) {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(EnumDecl {
            name,
            type_params,
            variants,
            span,
        })
    }

    fn parse_effect_decl(&mut self) -> Result<EffectDecl, ParseError> {
        let span = self.expect_kw("effect")?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::Colon)?;
        let (cfl_name, cfl_span) = self.expect_ident()?;
        let cfl = match cfl_name.as_str() {
            "LinearOneShot" => ControlFlowLinearity::LinearOneShot,
            "AbortiveOneShot" => ControlFlowLinearity::AbortiveOneShot,
            "Multishot" => ControlFlowLinearity::Multishot,
            other => {
                return Err(ParseError {
                    message: format!(
                        "unknown control-flow linearity `{other}` (expected `LinearOneShot`, `AbortiveOneShot`, or `Multishot`)"
                    ),
                    span: cfl_span,
                });
            }
        };
        self.expect(TokenKind::LBrace)?;
        let mut ops = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let op_span = self.expect_kw("op")?;
            let (op_name, _) = self.expect_ident()?;
            let params = self.parse_param_list()?;
            let ret_ty = if self.eat(&TokenKind::Arrow) {
                self.parse_type()?
            } else {
                TypeExpr::unit()
            };
            self.eat(&TokenKind::Semi);
            ops.push(EffectOp {
                name: op_name,
                params,
                ret_ty,
                span: op_span,
            });
        }
        self.expect(TokenKind::RBrace)?;
        Ok(EffectDecl {
            name,
            cfl,
            ops,
            span,
        })
    }

    fn parse_spec_decl(&mut self) -> Result<SpecDecl, ParseError> {
        let span = self.expect_kw("spec")?;
        let (name, _) = self.expect_ident()?;
        // Optional generic parameters `<T, cap: Nat>`
        let _ = self.parse_optional_type_params()?;
        self.expect(TokenKind::LBrace)?;
        let mut predicates = Vec::new();
        let mut invariants = Vec::new();
        let mut ops = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            if self.is_kw("predicate") {
                let p_span = self.expect_kw("predicate")?;
                let (p_name, _) = self.expect_ident()?;
                let params = self.parse_param_list()?;
                self.expect(TokenKind::ColonEq)?;
                let body = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                predicates.push(SpecPredicate {
                    name: p_name,
                    params,
                    body,
                    span: p_span,
                });
            } else if self.is_kw("invariant") {
                self.expect_kw("invariant")?;
                let expr = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                invariants.push(expr);
            } else if self.is_kw("op") {
                let op_span = self.expect_kw("op")?;
                let (op_name, _) = self.expect_ident()?;
                let params = self.parse_param_list()?;
                let ret_ty = if self.eat(&TokenKind::Arrow) {
                    self.parse_type()?
                } else {
                    TypeExpr::unit()
                };
                let ensures = if self.eat_kw("ensures") {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                self.eat(&TokenKind::Semi);
                ops.push(SpecOp {
                    name: op_name,
                    params,
                    ret_ty,
                    ensures,
                    span: op_span,
                });
            } else {
                return Err(ParseError {
                    message: format!(
                        "expected `predicate`, `invariant`, or `op` inside `spec`, found `{:?}`",
                        self.peek().kind
                    ),
                    span: self.span(),
                });
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(SpecDecl {
            name,
            predicates,
            invariants,
            ops,
            span,
        })
    }

    fn parse_extern_fn_decl(&mut self) -> Result<ExternFnDecl, ParseError> {
        let span = self.expect_kw("extern")?;
        self.expect_kw("fn")?;
        let (name, _) = self.expect_ident()?;
        let _ = self.parse_optional_type_params()?;
        let params = self.parse_param_list()?;
        let ret_ty = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            TypeExpr::unit()
        };
        let effects = self.parse_optional_effect_row()?;
        self.expect(TokenKind::Semi)?;
        Ok(ExternFnDecl {
            name,
            params,
            ret_ty,
            effects,
            span,
        })
    }

    fn parse_fn_decl(&mut self) -> Result<FnDecl, ParseError> {
        let is_comptime = self.eat_kw("comptime");
        let span = self.expect_kw("fn")?;
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_optional_type_params()?;
        let params = self.parse_param_list()?;
        let ret_ty = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            TypeExpr::unit()
        };
        let effects = self.parse_optional_effect_row()?;
        let body = if self.eat(&TokenKind::Eq) {
            let expr = self.parse_expr()?;
            let e_span = expr.span();
            self.eat(&TokenKind::Semi);
            Block {
                stmts: Vec::new(),
                tail_expr: Some(Box::new(expr)),
                span: e_span,
            }
        } else {
            self.parse_block()?
        };
        Ok(FnDecl {
            is_comptime,
            name,
            type_params,
            params,
            ret_ty,
            effects,
            body,
            span,
        })
    }

    fn parse_zoom_decl(&mut self) -> Result<ZoomDecl, ParseError> {
        let span = self.expect_kw("zoom")?;
        let (first_ident, _) = self.expect_ident()?;
        let (name, source_layer) = if self.eat(&TokenKind::Colon) {
            let (src, _) = self.expect_ident()?;
            (first_ident, src)
        } else {
            (String::new(), first_ident)
        };
        self.expect(TokenKind::Le)?;
        self.expect(TokenKind::LBracket)?;
        let (proven_badge, claimed_badge) = if self.eat_kw("proven") {
            self.expect(TokenKind::Colon)?;
            let proven = self.parse_badge()?;
            self.expect(TokenKind::Comma)?;
            self.expect_kw("claim")?;
            self.expect(TokenKind::Colon)?;
            let claimed = self.parse_badge()?;
            (proven, claimed)
        } else {
            let b = self.parse_badge()?;
            (b, b)
        };
        self.expect(TokenKind::RBracket)?;
        let (target_layer, _) = self.expect_ident()?;
        let final_name = if name.is_empty() {
            format!("{source_layer}_to_{target_layer}")
        } else {
            name
        };

        self.expect(TokenKind::LBrace)?;
        let mut sequential_bounded = false;
        let mut invariants = Vec::new();
        let mut witnesses = Vec::new();
        let mut mode_rules = Vec::new();
        let mut effect_rules = Vec::new();

        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            if self.eat_kw("sequential_bounded") {
                self.expect(TokenKind::Colon)?;
                sequential_bounded = self.parse_bool_kw()?;
                self.eat(&TokenKind::Semi);
            } else if self.eat_kw("invariant") {
                let expr = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                invariants.push(expr);
            } else if self.eat_kw("witness") {
                let w_span = self.span();
                let (w_name, _) = self.expect_ident()?;
                self.expect(TokenKind::ColonEq)?;
                let expr = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                witnesses.push(WitnessDecl {
                    name: w_name,
                    expr,
                    span: w_span,
                });
            } else if self.is_kw("collapse") || self.is_kw("preserve") {
                let rule_span = self.span();
                let is_collapse = self.eat_kw("collapse");
                if !is_collapse {
                    self.expect_kw("preserve")?;
                }
                if self.eat_kw("mode") {
                    let (binding, _) = self.expect_ident()?;
                    self.expect(TokenKind::Colon)?;
                    let low_mode = self.parse_mode_modifiers()?;
                    let high_mode = if self.eat(&TokenKind::Arrow) {
                        if self.eat_kw("pure") {
                            None
                        } else {
                            Some(self.parse_mode_modifiers()?)
                        }
                    } else if is_collapse {
                        None
                    } else {
                        Some(low_mode)
                    };
                    let mut lexical_discharge_proved = false;
                    if self.eat_kw("via") {
                        let (via_kw, via_span) = self.expect_ident()?;
                        match via_kw.as_str() {
                            "lexical_defer" | "lexical_discharge" => {
                                lexical_discharge_proved = true;
                            }
                            other => {
                                return Err(ParseError {
                                    message: format!(
                                        "unknown mode collapse justification `via {other}` (expected `lexical_defer`)"
                                    ),
                                    span: via_span,
                                });
                            }
                        }
                    }
                    self.eat(&TokenKind::Semi);
                    mode_rules.push(ZoomModeRule {
                        binding,
                        low_mode,
                        high_mode,
                        lexical_discharge_proved,
                        span: rule_span,
                    });
                } else if self.eat_kw("effect") {
                    let (effect, _) = self.expect_ident()?;
                    let (is_private_provide, outer_context_cannot_intercept, retained_in_high) =
                        if is_collapse {
                            if self.eat_kw("via") {
                                let (via_kw, via_span) = self.expect_ident()?;
                                match via_kw.as_str() {
                                    "context_local" | "context_local_handler_exclusion" => {
                                        (true, true, false)
                                    }
                                    "unverified" => (true, false, false),
                                    "external" => (false, true, false),
                                    other => {
                                        return Err(ParseError {
                                            message: format!(
                                                "unknown effect collapse justification `via {other}` (expected `context_local`, `unverified`, or `external`)"
                                            ),
                                            span: via_span,
                                        });
                                    }
                                }
                            } else {
                                // Collapsing without explicit justification -> unverified context-local exclusion
                                (true, false, false)
                            }
                        } else {
                            (true, true, true)
                        };
                    self.eat(&TokenKind::Semi);
                    effect_rules.push(ZoomEffectRule {
                        effect,
                        is_private_provide,
                        outer_context_cannot_intercept,
                        retained_in_high,
                        span: rule_span,
                    });
                } else {
                    return Err(ParseError {
                        message: "expected `mode` or `effect` after `collapse`/`preserve`"
                            .to_string(),
                        span: self.span(),
                    });
                }
            } else {
                return Err(ParseError {
                    message: format!(
                        "unexpected token `{:?}` inside `zoom` block (expected `invariant`, `witness`, `collapse`, `preserve`, or `sequential_bounded`)",
                        self.peek().kind
                    ),
                    span: self.span(),
                });
            }
        }
        self.expect(TokenKind::RBrace)?;

        Ok(ZoomDecl {
            name: final_name,
            source_layer,
            target_layer,
            proven_badge,
            claimed_badge,
            sequential_bounded,
            invariants,
            witnesses,
            mode_rules,
            effect_rules,
            span,
        })
    }

    fn parse_zoom_chain_decl(&mut self) -> Result<ZoomChainDecl, ParseError> {
        let span = self.expect_kw("zoom_chain")?;
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::Le)?;
        self.expect(TokenKind::LBracket)?;
        let claimed_badge = self.parse_badge()?;
        self.expect(TokenKind::RBracket)?;
        self.expect(TokenKind::LBrace)?;
        let mut edges = Vec::new();
        let mut allow_ts_lift = false;
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            if self.eat_kw("edges") {
                self.expect(TokenKind::Colon)?;
                self.expect(TokenKind::LBracket)?;
                while !matches!(self.peek().kind, TokenKind::RBracket | TokenKind::Eof) {
                    let (e, _) = self.expect_ident()?;
                    edges.push(e);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RBracket)?;
                self.eat(&TokenKind::Semi);
            } else if self.eat_kw("allow_ts_lift") {
                self.expect(TokenKind::Colon)?;
                allow_ts_lift = self.parse_bool_kw()?;
                self.eat(&TokenKind::Semi);
            } else {
                return Err(ParseError {
                    message: format!(
                        "unexpected token `{:?}` inside `zoom_chain` (expected `edges` or `allow_ts_lift`)",
                        self.peek().kind
                    ),
                    span: self.span(),
                });
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(ZoomChainDecl {
            name,
            edges,
            claimed_badge,
            allow_ts_lift,
            span,
        })
    }

    fn parse_badge(&mut self) -> Result<LivenessBadge, ParseError> {
        let (s, span) = self.expect_ident()?;
        match s.as_str() {
            "TI" => Ok(LivenessBadge::Ti),
            "TS" => Ok(LivenessBadge::Ts),
            "LIVE" => Ok(LivenessBadge::Live),
            other => Err(ParseError {
                message: format!("unknown liveness badge `{other}` (expected `TI`, `TS`, or `LIVE`)"),
                span,
            }),
        }
    }

    fn parse_bool_kw(&mut self) -> Result<bool, ParseError> {
        let (s, span) = self.expect_ident()?;
        match s.as_str() {
            "true" => Ok(true),
            "false" => Ok(false),
            other => Err(ParseError {
                message: format!("expected `true` or `false`, found `{other}`"),
                span,
            }),
        }
    }

    fn parse_optional_type_params(&mut self) -> Result<Vec<String>, ParseError> {
        if !self.eat(&TokenKind::Lt) {
            return Ok(Vec::new());
        }
        let mut type_params = Vec::new();
        while !matches!(self.peek().kind, TokenKind::Gt | TokenKind::Eof) {
            let (ident, _) = self.expect_ident()?;
            // Filter out lowercase length-index params like `k`/`n` or value-typed `cap: Nat`
            // so existing `Array<Int, k>` dependent index code stays 100% compatible.
            let mut is_value_index = ident.chars().next().is_some_and(|c| c.is_ascii_lowercase());
            if self.eat(&TokenKind::Colon) {
                if let TokenKind::Ident(bound_ty) = &self.peek().kind
                    && matches!(
                        bound_ty.as_str(),
                        "Nat" | "Int" | "U8" | "U32" | "U64" | "I64" | "Usize" | "Bool" | "Float"
                    )
                {
                    is_value_index = true;
                }
                let mut depth = 0usize;
                while !self.at_eof() {
                    match self.peek().kind {
                        TokenKind::Lt => {
                            depth += 1;
                            self.bump();
                        }
                        TokenKind::Gt => {
                            if depth == 0 {
                                break;
                            }
                            depth -= 1;
                            self.bump();
                        }
                        TokenKind::Comma if depth == 0 => break,
                        _ => {
                            self.bump();
                        }
                    }
                }
            }
            if !is_value_index {
                type_params.push(ident);
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::Gt)?;
        Ok(type_params)
    }

    fn parse_param_list(&mut self) -> Result<Vec<Param>, ParseError> {
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
            let p_span = self.span();
            let _is_mut = self.eat_kw("mut");
            let (prefix_grade, prefix_mode, prefix_secret) = self.try_parse_qualifiers(true);
            let (name, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;
            let grade = prefix_grade.unwrap_or(ty.grade);
            let mode = combine_mode_override(prefix_mode, ty.mode);
            let is_secret = prefix_secret || ty.is_secret;
            params.push(Param {
                name,
                grade,
                mode,
                is_secret,
                ty: TypeExpr {
                    grade,
                    mode,
                    is_secret,
                    kind: ty.kind,
                },
                span: p_span,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(TokenKind::RParen)?;
        Ok(params)
    }

    fn parse_optional_effect_row(&mut self) -> Result<Vec<String>, ParseError> {
        if !self.eat(&TokenKind::Bang) {
            return Ok(Vec::new());
        }
        let mut effects = Vec::new();
        if self.eat(&TokenKind::LParen) {
            while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                let (eff, _) = self.expect_ident()?;
                effects.push(eff);
                if !(self.eat(&TokenKind::Plus) || self.eat(&TokenKind::Comma)) {
                    break;
                }
            }
            self.expect(TokenKind::RParen)?;
        } else {
            let (eff, _) = self.expect_ident()?;
            effects.push(eff);
        }
        Ok(effects)
    }

    /// Parses optional QTT grade, 3-axis mode modifiers, and `secret` qualifier in any order.
    /// When `binding_pos` is true, contextual keywords (`omega`, `secret`) are NOT consumed if
    /// immediately followed by `:`, `=`, `,`, or `)` so they work as normal variable/param names.
    #[allow(clippy::type_complexity)]
    fn try_parse_qualifiers(
        &mut self,
        binding_pos: bool,
    ) -> (
        Option<Grade>,
        (Option<Uniqueness>, Option<Linearity>, Option<Locality>),
        bool,
    ) {
        let mut grade = None;
        let mut u = None;
        let mut l = None;
        let mut r = None;
        let mut is_secret = false;
        loop {
            let followed_by_delim = matches!(
                self.peek_n(1).kind,
                TokenKind::Colon | TokenKind::Eq | TokenKind::Comma | TokenKind::RParen
            );
            match &self.peek().kind {
                TokenKind::Int(0) if grade.is_none() => {
                    self.bump();
                    grade = Some(Grade::Zero);
                }
                TokenKind::Int(1) if grade.is_none() => {
                    self.bump();
                    grade = Some(Grade::One);
                }
                TokenKind::Ident(s) if s == "Aff" && grade.is_none() => {
                    self.bump();
                    grade = Some(Grade::Aff);
                }
                TokenKind::Ident(s) if s == "Rel" && grade.is_none() => {
                    self.bump();
                    grade = Some(Grade::Rel);
                }
                TokenKind::Ident(s)
                    if s == "omega" && grade.is_none() && (!binding_pos || !followed_by_delim) =>
                {
                    self.bump();
                    grade = Some(Grade::Omega);
                }
                TokenKind::Ident(s) if s == "secret" && (!binding_pos || !followed_by_delim) => {
                    self.bump();
                    is_secret = true;
                }
                TokenKind::Ident(s) if s == "unique" && (!binding_pos || !followed_by_delim) => {
                    self.bump();
                    u = Some(Uniqueness::Unique);
                }
                TokenKind::Ident(s) if s == "aliased" && (!binding_pos || !followed_by_delim) => {
                    self.bump();
                    u = Some(Uniqueness::Aliased);
                }
                TokenKind::Ident(s) if s == "once" && (!binding_pos || !followed_by_delim) => {
                    self.bump();
                    l = Some(Linearity::Once);
                }
                TokenKind::Ident(s) if s == "many" && (!binding_pos || !followed_by_delim) => {
                    self.bump();
                    l = Some(Linearity::Many);
                }
                TokenKind::Ident(s) if s == "local" && (!binding_pos || !followed_by_delim) => {
                    self.bump();
                    r = Some(Locality::Local);
                }
                TokenKind::Ident(s) if s == "global" && (!binding_pos || !followed_by_delim) => {
                    self.bump();
                    r = Some(Locality::Global);
                }
                _ => break,
            }
        }
        (grade, (u, l, r), is_secret)
    }

    fn try_parse_mode_overrides(
        &mut self,
    ) -> (Option<Uniqueness>, Option<Linearity>, Option<Locality>) {
        let mut u = None;
        let mut l = None;
        let mut r = None;
        loop {
            match &self.peek().kind {
                TokenKind::Ident(s) if s == "unique" => {
                    self.bump();
                    u = Some(Uniqueness::Unique);
                }
                TokenKind::Ident(s) if s == "aliased" => {
                    self.bump();
                    u = Some(Uniqueness::Aliased);
                }
                TokenKind::Ident(s) if s == "once" => {
                    self.bump();
                    l = Some(Linearity::Once);
                }
                TokenKind::Ident(s) if s == "many" => {
                    self.bump();
                    l = Some(Linearity::Many);
                }
                TokenKind::Ident(s) if s == "local" => {
                    self.bump();
                    r = Some(Locality::Local);
                }
                TokenKind::Ident(s) if s == "global" => {
                    self.bump();
                    r = Some(Locality::Global);
                }
                _ => break,
            }
        }
        (u, l, r)
    }

    fn parse_mode_modifiers(&mut self) -> Result<Mode, ParseError> {
        let span = self.span();
        let (u, l, r) = self.try_parse_mode_overrides();
        if u.is_none() && l.is_none() && r.is_none() {
            return Err(ParseError {
                message: "expected at least one mode modifier (`unique`/`aliased`, `once`/`many`, `local`/`global`)".to_string(),
                span,
            });
        }
        Ok(mode_with_overrides(u, l, r))
    }

    fn parse_type(&mut self) -> Result<TypeExpr, ParseError> {
        let (opt_grade, (u, l, r), is_secret) = self.try_parse_qualifiers(false);
        let grade = opt_grade.unwrap_or(Grade::Omega);
        let mode = mode_with_overrides(u, l, r);
        let _is_ref = self.eat(&TokenKind::Amp);

        // Tuple or Unit type
        if self.eat(&TokenKind::LParen) {
            if self.eat(&TokenKind::RParen) {
                return Ok(TypeExpr {
                    grade,
                    mode,
                    is_secret,
                    kind: TypeKind::Unit,
                });
            }
            let mut elems = Vec::new();
            loop {
                elems.push(self.parse_type()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RParen)?;
            return Ok(TypeExpr {
                grade,
                mode,
                is_secret,
                kind: TypeKind::Tuple(elems),
            });
        }

        // Refinement type `{ x : Base | pred }`
        if self.eat(&TokenKind::LBrace) {
            let (var, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let base = Box::new(self.parse_type()?);
            self.expect(TokenKind::Pipe)?;
            let pred = Box::new(self.parse_expr()?);
            self.expect(TokenKind::RBrace)?;
            return Ok(TypeExpr {
                grade,
                mode,
                is_secret,
                kind: TypeKind::Refined { var, base, pred },
            });
        }

        // Function type `fn[mode](T1, T2) -> Ret ! Eff`
        if self.eat_kw("fn") {
            let closure_mode = if self.eat(&TokenKind::LBracket) {
                let m = self.parse_mode_modifiers()?;
                self.expect(TokenKind::RBracket)?;
                m
            } else {
                Mode::global_shared()
            };
            self.expect(TokenKind::LParen)?;
            let mut params = Vec::new();
            while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                params.push(self.parse_type()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RParen)?;
            let ret = if self.eat(&TokenKind::Arrow) {
                Box::new(self.parse_type()?)
            } else {
                Box::new(TypeExpr::unit())
            };
            let effects = self.parse_optional_effect_row()?;
            return Ok(TypeExpr {
                grade,
                mode,
                is_secret,
                kind: TypeKind::Fn {
                    closure_mode,
                    params,
                    ret,
                    effects,
                },
            });
        }

        let (name, _) = self.expect_ident()?;
        let kind = match name.as_str() {
            "Unit" => TypeKind::Unit,
            "Bool" => TypeKind::Bool,
            "Nat" => TypeKind::Nat,
            "Int" => TypeKind::Int,
            "Float" => TypeKind::Float,
            "U8" => TypeKind::U8,
            "U32" => TypeKind::U32,
            "U64" => TypeKind::U64,
            "I64" => TypeKind::I64,
            "Usize" => TypeKind::Usize,
            "String" => TypeKind::String,
            "View" => TypeKind::View,
            "Cap" => {
                self.expect(TokenKind::Lt)?;
                let (eff_name, _) = self.expect_ident()?;
                self.expect(TokenKind::Gt)?;
                TypeKind::Cap(eff_name)
            }
            "Lazy" => {
                self.expect(TokenKind::Lt)?;
                let inner = Box::new(self.parse_type()?);
                self.expect(TokenKind::Gt)?;
                TypeKind::Lazy(inner)
            }
            _ => {
                let mut type_args = Vec::new();
                let mut value_indices = Vec::new();
                if self.eat(&TokenKind::Lt) {
                    let prev_in_type_args = self.in_type_args;
                    self.in_type_args = true;
                    while !matches!(self.peek().kind, TokenKind::Gt | TokenKind::Eof) {
                        if self.looks_like_value_index_arg() {
                            value_indices.push(self.parse_expr()?);
                        } else {
                            type_args.push(self.parse_type()?);
                        }
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.in_type_args = prev_in_type_args;
                    self.expect(TokenKind::Gt)?;
                }
                TypeKind::Named {
                    name,
                    type_args,
                    value_indices,
                }
            }
        };

        Ok(TypeExpr {
            grade,
            mode,
            is_secret,
            kind,
        })
    }

    fn looks_like_value_index_arg(&self) -> bool {
        match &self.peek().kind {
            TokenKind::Int(_) | TokenKind::Hash => true,
            TokenKind::Ident(s) => {
                if matches!(
                    s.as_str(),
                    "perform" | "thunk" | "lazy" | "true" | "false" | "region" | "provide"
                ) {
                    return true;
                }
                // Contextual `omega` / `secret` followed by `,` `>` or binary operator is a value index!
                if matches!(s.as_str(), "omega" | "secret") {
                    let starts_type = matches!(
                        self.peek_n(1).kind,
                        TokenKind::Ident(_)
                            | TokenKind::LParen
                            | TokenKind::LBrace
                            | TokenKind::Amp
                            | TokenKind::Int(0)
                            | TokenKind::Int(1)
                    );
                    return !starts_type;
                }
                // Lowercase identifiers (not grades/modes) followed by `,` `>` or operator are value indices
                let is_lower = s.chars().next().is_some_and(|c| c.is_ascii_lowercase());
                let is_qualifier = matches!(
                    s.as_str(),
                    "unique" | "aliased" | "once" | "many" | "local" | "global" | "fn"
                );
                is_lower && !is_qualifier
            }
            _ => false,
        }
    }

    fn parse_block(&mut self) -> Result<Block, ParseError> {
        let span = self.expect(TokenKind::LBrace)?;
        let prev_no_struct = self.no_struct_literal;
        self.no_struct_literal = false;
        let mut stmts = Vec::new();
        let mut tail_expr = None;

        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            if self.is_kw("let")
                || (self.is_kw("comptime")
                    && matches!(&self.peek_n(1).kind, TokenKind::Ident(s) if s == "let"))
            {
                let is_comptime = self.eat_kw("comptime");
                stmts.push(self.parse_let_stmt(is_comptime)?);
            } else if self.is_kw("break") {
                let b_span = self.expect_kw("break")?;
                self.eat(&TokenKind::Semi);
                stmts.push(Stmt::Break { span: b_span });
            } else if self.is_kw("continue") {
                let c_span = self.expect_kw("continue")?;
                self.eat(&TokenKind::Semi);
                stmts.push(Stmt::Continue { span: c_span });
            } else if self.is_kw("return") {
                let r_span = self.expect_kw("return")?;
                let value = if matches!(self.peek().kind, TokenKind::Semi | TokenKind::RBrace) {
                    Expr::Unit(r_span)
                } else {
                    self.parse_expr()?
                };
                self.eat(&TokenKind::Semi);
                stmts.push(Stmt::Return {
                    value,
                    span: r_span,
                });
            } else if self.is_kw("defer") {
                stmts.push(self.parse_defer_stmt()?);
            } else if self.is_kw("for") {
                stmts.push(self.parse_for_stmt()?);
            } else if self.is_kw("while") {
                stmts.push(self.parse_while_stmt()?);
            } else if self.is_kw("loop") {
                let l_span = self.expect_kw("loop")?;
                let body = self.parse_block()?;
                stmts.push(Stmt::Loop { body, span: l_span });
            } else if self.is_kw("if") {
                stmts.push(self.parse_if_stmt()?);
            } else if self.is_kw("proof") {
                stmts.push(self.parse_proof_block()?);
            } else if self.is_kw("obs") {
                stmts.push(self.parse_obs_block()?);
            } else {
                let expr = self.parse_expr()?;
                let e_span = expr.span();
                if self.eat(&TokenKind::Eq) {
                    let value = self.parse_expr()?;
                    self.expect(TokenKind::Semi)?;
                    match expr {
                        Expr::Var(name, a_span) => {
                            stmts.push(Stmt::Assign {
                                name,
                                value,
                                span: a_span,
                            });
                        }
                        Expr::Index { base, index, span } => {
                            if let Expr::Var(target, _) = *base {
                                stmts.push(Stmt::IndexAssign {
                                    target,
                                    index: *index,
                                    value,
                                    span,
                                });
                            } else {
                                self.no_struct_literal = prev_no_struct;
                                return Err(ParseError {
                                    message: "index assignment target must be an array variable"
                                        .to_string(),
                                    span,
                                });
                            }
                        }
                        Expr::Field { base, field, span } => {
                            if let Expr::Var(target, _) = *base {
                                stmts.push(Stmt::FieldAssign {
                                    target,
                                    field,
                                    value,
                                    span,
                                });
                            } else {
                                self.no_struct_literal = prev_no_struct;
                                return Err(ParseError {
                                    message: "field assignment target must be a struct variable"
                                        .to_string(),
                                    span,
                                });
                            }
                        }
                        other => {
                            self.no_struct_literal = prev_no_struct;
                            return Err(ParseError {
                                message: format!("invalid assignment target `{other}`"),
                                span: other.span(),
                            });
                        }
                    }
                } else if self.eat(&TokenKind::Semi) {
                    stmts.push(Stmt::Expr { expr, span: e_span });
                } else if matches!(self.peek().kind, TokenKind::RBrace) {
                    tail_expr = Some(Box::new(expr));
                    break;
                } else {
                    // Block-bodied expression statements (`provide`, `region`, `match`, `{ ... }`) don't require `;`
                    if matches!(
                        expr,
                        Expr::Region { .. }
                            | Expr::Provide { .. }
                            | Expr::Block(_)
                            | Expr::Match { .. }
                    ) {
                        stmts.push(Stmt::Expr { expr, span: e_span });
                    } else {
                        self.no_struct_literal = prev_no_struct;
                        return Err(ParseError {
                            message: format!(
                                "expected `;` or `}}` after expression, found `{:?}`",
                                self.peek().kind
                            ),
                            span: self.span(),
                        });
                    }
                }
            }
        }
        self.no_struct_literal = prev_no_struct;
        self.expect(TokenKind::RBrace)?;
        Ok(Block {
            stmts,
            tail_expr,
            span,
        })
    }

    fn parse_let_stmt(&mut self, is_comptime: bool) -> Result<Stmt, ParseError> {
        let span = self.expect_kw("let")?;
        let mutable = self.eat_kw("mut");
        let (prefix_grade, prefix_mode, prefix_secret) = self.try_parse_qualifiers(true);

        // Tuple destructuring: `let (a, mut b) = expr;`
        if self.eat(&TokenKind::LParen) {
            let mut bindings = Vec::new();
            while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                let b_span = self.span();
                let b_mut = self.eat_kw("mut") || mutable;
                let (b_name, _) = self.expect_ident()?;
                bindings.push(TupleBinding {
                    name: b_name,
                    mutable: b_mut,
                    span: b_span,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::RParen)?;
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_type()?)
            } else {
                None
            };
            self.expect(TokenKind::Eq)?;
            let value = self.parse_expr()?;
            self.expect(TokenKind::Semi)?;
            let grade =
                prefix_grade.unwrap_or_else(|| ty.as_ref().map_or(Grade::Omega, |t| t.grade));
            let base_mode = ty.as_ref().map_or(Mode::global_shared(), |t| t.mode);
            let mode = combine_mode_override(prefix_mode, base_mode);
            let is_secret = prefix_secret || ty.as_ref().is_some_and(|t| t.is_secret);
            return Ok(Stmt::LetTuple {
                bindings,
                grade,
                mode,
                is_secret,
                is_comptime,
                ty,
                value,
                span,
            });
        }

        let (name, _) = self.expect_ident()?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr()?;
        self.expect(TokenKind::Semi)?;
        let grade = prefix_grade.unwrap_or_else(|| ty.as_ref().map_or(Grade::Omega, |t| t.grade));
        let base_mode = ty.as_ref().map_or(Mode::global_shared(), |t| t.mode);
        let mode = combine_mode_override(prefix_mode, base_mode);
        let is_secret = prefix_secret || ty.as_ref().is_some_and(|t| t.is_secret);
        Ok(Stmt::Let {
            name,
            mutable,
            grade,
            mode,
            is_secret,
            is_comptime,
            ty,
            value,
            span,
        })
    }

    fn parse_defer_stmt(&mut self) -> Result<Stmt, ParseError> {
        let span = self.expect_kw("defer")?;
        let (binding, _) = self.expect_ident()?;
        self.expect(TokenKind::FatArrow)?;
        let prev_no_struct = self.no_struct_literal;
        self.no_struct_literal = true;
        let cleanup = self.parse_expr()?;
        self.no_struct_literal = prev_no_struct;
        let body = self.parse_block()?;
        Ok(Stmt::Defer {
            binding,
            cleanup,
            body,
            span,
        })
    }

    fn parse_for_stmt(&mut self) -> Result<Stmt, ParseError> {
        let span = self.expect_kw("for")?;
        let (var, _) = self.expect_ident()?;
        self.expect_kw("in")?;
        let prev_no_struct = self.no_struct_literal;
        self.no_struct_literal = true;
        let start = self.parse_expr()?;
        let inclusive = if self.eat(&TokenKind::DotDotEq) {
            true
        } else {
            self.expect(TokenKind::DotDot)?;
            false
        };
        let end = self.parse_expr()?;
        self.no_struct_literal = prev_no_struct;
        let body = self.parse_block()?;
        Ok(Stmt::For {
            var,
            start,
            end,
            inclusive,
            body,
            span,
        })
    }

    fn parse_while_stmt(&mut self) -> Result<Stmt, ParseError> {
        let span = self.expect_kw("while")?;
        let prev_no_struct = self.no_struct_literal;
        self.no_struct_literal = true;
        let cond = self.parse_expr()?;
        self.no_struct_literal = prev_no_struct;
        let body = self.parse_block()?;
        Ok(Stmt::While { cond, body, span })
    }

    fn parse_if_stmt(&mut self) -> Result<Stmt, ParseError> {
        let span = self.expect_kw("if")?;
        let prev_no_struct = self.no_struct_literal;
        self.no_struct_literal = true;
        let cond = self.parse_expr()?;
        self.no_struct_literal = prev_no_struct;
        let then_block = self.parse_block()?;
        let else_block = if self.eat_kw("else") {
            if self.is_kw("if") {
                let nested = self.parse_if_stmt()?;
                let n_span = span;
                Some(Block {
                    stmts: vec![nested],
                    tail_expr: None,
                    span: n_span,
                })
            } else {
                Some(self.parse_block()?)
            }
        } else {
            None
        };
        Ok(Stmt::If {
            cond,
            then_block,
            else_block,
            span,
        })
    }

    fn parse_proof_block(&mut self) -> Result<Stmt, ParseError> {
        let span = self.expect_kw("proof")?;
        self.expect(TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let s_span = self.span();
            if self.eat_kw("decreases") {
                let expr = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                stmts.push(ProofStmt::Decreases(expr, s_span));
            } else if self.eat_kw("assert") {
                let expr = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                stmts.push(ProofStmt::Assert(expr, s_span));
            } else if self.eat_kw("defeq") {
                self.expect(TokenKind::LParen)?;
                let lhs = self.parse_expr()?;
                self.expect(TokenKind::Comma)?;
                let rhs = self.parse_expr()?;
                self.expect(TokenKind::RParen)?;
                self.eat(&TokenKind::Semi);
                stmts.push(ProofStmt::DefEq {
                    lhs,
                    rhs,
                    span: s_span,
                });
            } else {
                return Err(ParseError {
                    message: format!(
                        "expected `decreases`, `assert`, or `defeq` inside `proof {{ ... }}`, found `{:?}`",
                        self.peek().kind
                    ),
                    span: s_span,
                });
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(Stmt::ProofBlock { stmts, span })
    }

    fn parse_obs_block(&mut self) -> Result<Stmt, ParseError> {
        let span = self.expect_kw("obs")?;
        self.expect(TokenKind::LBrace)?;
        let mut exprs = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            exprs.push(self.parse_expr()?);
            self.eat(&TokenKind::Semi);
        }
        self.expect(TokenKind::RBrace)?;
        Ok(Stmt::ObsBlock { exprs, span })
    }

    fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_pipe()?;
        while self.eat(&TokenKind::FatArrow) {
            let span = lhs.span();
            let rhs = self.parse_implies()?;
            lhs = Expr::Binary {
                op: BinOp::Implies,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    /// Left-associative pipe operator `|>`:
    /// `a |> f` lowers to `f(a)`, `a |> f(b, c)` lowers to `f(a, b, c)`.
    /// Lower precedence than arithmetic/comparison/logical ops so `x + 1 |> double |> add(3)` works cleanly.
    fn parse_pipe(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_or()?;
        while self.eat(&TokenKind::PipeGt) {
            let span = lhs.span();
            let rhs = self.parse_or()?;
            lhs = match rhs {
                Expr::Var(callee, _) => Expr::Call {
                    callee,
                    args: vec![lhs],
                    span,
                },
                Expr::Call {
                    callee, mut args, ..
                } => {
                    args.insert(0, lhs);
                    Expr::Call { callee, args, span }
                }
                other => {
                    return Err(ParseError {
                        message: format!(
                            "right-hand side of `|>` must be a function name or call, found `{other}`"
                        ),
                        span: other.span(),
                    });
                }
            };
        }
        Ok(lhs)
    }

    fn parse_or(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_and()?;
        while self.eat(&TokenKind::OrOr) {
            let span = lhs.span();
            let rhs = self.parse_and()?;
            lhs = Expr::Binary {
                op: BinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_cmp()?;
        while self.eat(&TokenKind::AndAnd) {
            let span = lhs.span();
            let rhs = self.parse_cmp()?;
            lhs = Expr::Binary {
                op: BinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_bit_or()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::BangEq => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt if !self.in_type_args => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            self.bump();
            let span = lhs.span();
            let rhs = self.parse_bit_or()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bit_or(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_bit_xor()?;
        while self.eat(&TokenKind::Pipe) {
            let span = lhs.span();
            let rhs = self.parse_bit_xor()?;
            lhs = Expr::Binary {
                op: BinOp::BitOr,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bit_xor(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_bit_and()?;
        while self.eat(&TokenKind::Caret) {
            let span = lhs.span();
            let rhs = self.parse_bit_and()?;
            lhs = Expr::Binary {
                op: BinOp::BitXor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_bit_and(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_shift()?;
        while self.eat(&TokenKind::Amp) {
            let span = lhs.span();
            let rhs = self.parse_shift()?;
            lhs = Expr::Binary {
                op: BinOp::BitAnd,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr if !self.in_type_args => BinOp::Shr,
                _ => break,
            };
            self.bump();
            let span = lhs.span();
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.bump();
            let span = lhs.span();
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Rem,
                _ => break,
            };
            self.bump();
            let span = lhs.span();
            let rhs = self.parse_unary()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, ParseError> {
        let span = self.span();
        if self.eat(&TokenKind::Bang) {
            let operand = Box::new(self.parse_unary()?);
            return Ok(Expr::Unary {
                op: UnOp::Not,
                operand,
                span,
            });
        }
        if self.eat(&TokenKind::Minus) {
            let operand = Box::new(self.parse_unary()?);
            return Ok(Expr::Unary {
                op: UnOp::Neg,
                operand,
                span,
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<Expr, ParseError> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat(&TokenKind::Dot) {
                let span = expr.span();
                if let TokenKind::Int(idx) = self.peek().kind {
                    self.bump();
                    expr = Expr::Field {
                        base: Box::new(expr),
                        field: idx.to_string(),
                        span,
                    };
                } else {
                    let (member, _) = self.expect_ident()?;
                    if matches!(self.peek().kind, TokenKind::LParen) {
                        let args = self.parse_arg_list()?;
                        expr = Expr::MethodCall {
                            receiver: Box::new(expr),
                            method: member,
                            args,
                            span,
                        };
                    } else {
                        expr = Expr::Field {
                            base: Box::new(expr),
                            field: member,
                            span,
                        };
                    }
                }
            } else if self.eat(&TokenKind::LBracket) {
                let span = expr.span();
                let prev_no_struct = self.no_struct_literal;
                self.no_struct_literal = false;
                let index = Box::new(self.parse_expr()?);
                self.no_struct_literal = prev_no_struct;
                self.expect(TokenKind::RBracket)?;
                expr = Expr::Index {
                    base: Box::new(expr),
                    index,
                    span,
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        let span = self.span();

        // Grade-0 `Obs_0` constructs: `#probe(...)` and `#diagram[label](...)`
        if self.eat(&TokenKind::Hash) {
            let (tag, tag_span) = self.expect_ident()?;
            match tag.as_str() {
                "probe" => {
                    let args = self.parse_arg_list()?;
                    return Ok(Expr::ObsProbe { args, span });
                }
                "diagram" => {
                    self.expect(TokenKind::LBracket)?;
                    let (label, _) = self.expect_ident()?;
                    self.expect(TokenKind::RBracket)?;
                    let args = if matches!(self.peek().kind, TokenKind::LParen) {
                        self.parse_arg_list()?
                    } else {
                        Vec::new()
                    };
                    return Ok(Expr::ObsDiagram { label, args, span });
                }
                other => {
                    return Err(ParseError {
                        message: format!(
                            "unknown Obs_0 macro `#{other}` (expected `#probe` or `#diagram`)"
                        ),
                        span: tag_span,
                    });
                }
            }
        }

        // First-class `Prop_0` quantifiers
        if self.eat_kw("forall") {
            let (var, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let (ty, _) = self.expect_ident()?;
            self.expect(TokenKind::Dot)?;
            let body = Box::new(self.parse_expr()?);
            return Ok(Expr::Forall {
                var,
                ty,
                body,
                span,
            });
        }
        if self.eat_kw("exists") {
            let (var, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let (ty, _) = self.expect_ident()?;
            self.expect(TokenKind::Dot)?;
            let body = Box::new(self.parse_expr()?);
            return Ok(Expr::Exists {
                var,
                ty,
                body,
                span,
            });
        }

        // `match scrutinee { pat => body, ... }`
        if self.eat_kw("match") {
            return self.parse_match_expr(span);
        }

        // `region r { ... }`
        if self.eat_kw("region") {
            let (name, _) = self.expect_ident()?;
            let body = self.parse_block()?;
            return Ok(Expr::Region { name, body, span });
        }

        // `provide cap : Cap<Eff> { ... }`
        // or `provide cap : Cap<Eff> with { op name(params) [-> RetTy] { ... } } in { ... }`
        if self.eat_kw("provide") {
            let (cap_name, _) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let cap_ty = self.parse_type()?;
            let effect_name = cap_ty
                .cap_effect_name()
                .ok_or_else(|| ParseError {
                    message: "expected `Cap<EffectName>` in `provide` handler".to_string(),
                    span,
                })?
                .to_string();
            let mut clauses = Vec::new();
            if self.eat_kw("with") {
                self.expect(TokenKind::LBrace)?;
                while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                    let op_span = self.expect_kw("op")?;
                    let (op_name, _) = self.expect_ident()?;
                    let op_params = self.parse_param_list()?;
                    let op_ret_ty = if self.eat(&TokenKind::Arrow) {
                        Some(self.parse_type()?)
                    } else {
                        None
                    };
                    let op_body = self.parse_block()?;
                    clauses.push(HandlerOpClause {
                        name: op_name,
                        params: op_params,
                        ret_ty: op_ret_ty,
                        body: op_body,
                        span: op_span,
                    });
                    self.eat(&TokenKind::Comma);
                    self.eat(&TokenKind::Semi);
                }
                self.expect(TokenKind::RBrace)?;
                let _ = self.eat_kw("in");
            }
            let body = self.parse_block()?;
            return Ok(Expr::Provide {
                cap_name,
                effect_name,
                clauses,
                body,
                span,
            });
        }

        // `perform cap.op(args...)`
        if self.eat_kw("perform") {
            let (cap, _) = self.expect_ident()?;
            self.expect(TokenKind::Dot)?;
            let (op, _) = self.expect_ident()?;
            let args = self.parse_arg_list()?;
            return Ok(Expr::Perform {
                cap,
                op,
                args,
                span,
            });
        }

        // `thunk(expr)`
        if self.eat_kw("thunk") {
            self.expect(TokenKind::LParen)?;
            let prev_no_struct = self.no_struct_literal;
            self.no_struct_literal = false;
            let body = Box::new(self.parse_expr()?);
            self.no_struct_literal = prev_no_struct;
            self.expect(TokenKind::RParen)?;
            return Ok(Expr::Thunk { body, span });
        }

        // Explicit CBPV lazy thunk: `lazy { ... }` (or `lazy(expr)`)
        if self.is_kw("lazy")
            && matches!(self.peek_n(1).kind, TokenKind::LBrace | TokenKind::LParen)
        {
            self.bump();
            let body = if matches!(self.peek().kind, TokenKind::LBrace) {
                Box::new(Expr::Block(self.parse_block()?))
            } else {
                self.expect(TokenKind::LParen)?;
                let prev_no_struct = self.no_struct_literal;
                self.no_struct_literal = false;
                let inner = Box::new(self.parse_expr()?);
                self.no_struct_literal = prev_no_struct;
                self.expect(TokenKind::RParen)?;
                inner
            };
            return Ok(Expr::Lazy { body, span });
        }

        // Rust-syntax zero-arg local closure `|| body` (in expression-start position, never logical OR)
        if self.eat(&TokenKind::OrOr) {
            let body = Box::new(self.parse_expr()?);
            return Ok(Expr::Closure {
                mode: Mode::new(Uniqueness::Aliased, Linearity::Many, Locality::Local),
                params: Vec::new(),
                body,
                span,
            });
        }

        // Rust-syntax local closure `|x: Int, y| body`
        if self.eat(&TokenKind::Pipe) {
            let mut params = Vec::new();
            while !matches!(self.peek().kind, TokenKind::Pipe | TokenKind::Eof) {
                let p_span = self.span();
                let _is_mut = self.eat_kw("mut");
                let (prefix_grade, prefix_mode, prefix_secret) = self.try_parse_qualifiers(true);
                let (pname, _) = self.expect_ident()?;
                let ty = if self.eat(&TokenKind::Colon) {
                    self.parse_type()?
                } else {
                    TypeExpr::infer()
                };
                let grade = prefix_grade.unwrap_or(ty.grade);
                let mode = combine_mode_override(prefix_mode, ty.mode);
                let is_secret = prefix_secret || ty.is_secret;
                params.push(Param {
                    name: pname,
                    grade,
                    mode,
                    is_secret,
                    ty: TypeExpr {
                        grade,
                        mode,
                        is_secret,
                        kind: ty.kind,
                    },
                    span: p_span,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::Pipe)?;
            let body = Box::new(self.parse_expr()?);
            return Ok(Expr::Closure {
                mode: Mode::new(Uniqueness::Aliased, Linearity::Many, Locality::Local),
                params,
                body,
                span,
            });
        }

        // `defeq(lhs, rhs)`
        if self.eat_kw("defeq") {
            self.expect(TokenKind::LParen)?;
            let prev_no_struct = self.no_struct_literal;
            self.no_struct_literal = false;
            let lhs = Box::new(self.parse_expr()?);
            self.expect(TokenKind::Comma)?;
            let rhs = Box::new(self.parse_expr()?);
            self.no_struct_literal = prev_no_struct;
            self.expect(TokenKind::RParen)?;
            return Ok(Expr::DefEq { lhs, rhs, span });
        }

        // Mode-annotated closure `fn[many](x: Int) => expr`
        if self.eat_kw("fn") {
            let mode = if self.eat(&TokenKind::LBracket) {
                let m = self.parse_mode_modifiers()?;
                self.expect(TokenKind::RBracket)?;
                m
            } else {
                Mode::global_shared()
            };
            let params = self.parse_param_list()?;
            let body = if self.eat(&TokenKind::FatArrow) {
                Box::new(self.parse_expr()?)
            } else {
                Box::new(Expr::Block(self.parse_block()?))
            };
            return Ok(Expr::Closure {
                mode,
                params,
                body,
                span,
            });
        }

        // Block expression
        if matches!(self.peek().kind, TokenKind::LBrace) {
            return Ok(Expr::Block(self.parse_block()?));
        }

        // Array literal `[e1, e2, e3]`
        if self.eat(&TokenKind::LBracket) {
            let prev_no_struct = self.no_struct_literal;
            self.no_struct_literal = false;
            let mut elems = Vec::new();
            while !matches!(self.peek().kind, TokenKind::RBracket | TokenKind::Eof) {
                elems.push(self.parse_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.no_struct_literal = prev_no_struct;
            self.expect(TokenKind::RBracket)?;
            return Ok(Expr::ArrayLit(elems, span));
        }

        // Parenthesized expression, tuple, or unit `()`
        if self.eat(&TokenKind::LParen) {
            if self.eat(&TokenKind::RParen) {
                return Ok(Expr::Unit(span));
            }
            let prev_no_struct = self.no_struct_literal;
            self.no_struct_literal = false;
            let first = self.parse_expr()?;
            if self.eat(&TokenKind::Comma) {
                let mut elems = vec![first];
                while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                    elems.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.no_struct_literal = prev_no_struct;
                self.expect(TokenKind::RParen)?;
                return Ok(Expr::Tuple(elems, span));
            }
            self.no_struct_literal = prev_no_struct;
            self.expect(TokenKind::RParen)?;
            return Ok(first);
        }

        match self.bump() {
            Token {
                kind: TokenKind::Int(n),
                span,
            } => Ok(Expr::Int(n, span)),
            Token {
                kind: TokenKind::FloatLit(s),
                span,
            } => Ok(Expr::Float(s, span)),
            Token {
                kind: TokenKind::StrLit(s),
                span,
            } => Ok(Expr::Str(s, span)),
            Token {
                kind: TokenKind::Ident(s),
                span,
            } => {
                if s == "true" {
                    return Ok(Expr::Bool(true, span));
                }
                if s == "false" {
                    return Ok(Expr::Bool(false, span));
                }
                let mut full_name = s;
                while self.eat(&TokenKind::ColonColon) {
                    let (seg, _) = self.expect_ident()?;
                    full_name.push_str("::");
                    full_name.push_str(&seg);
                }
                if matches!(self.peek().kind, TokenKind::LParen) {
                    let args = self.parse_arg_list()?;
                    Ok(Expr::Call {
                        callee: full_name,
                        args,
                        span,
                    })
                } else if !self.no_struct_literal
                    && matches!(self.peek().kind, TokenKind::LBrace)
                    && full_name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    && (matches!(self.peek_n(1).kind, TokenKind::RBrace | TokenKind::DotDot)
                        || (matches!(self.peek_n(1).kind, TokenKind::Ident(_))
                            && matches!(self.peek_n(2).kind, TokenKind::Colon)))
                {
                    self.expect(TokenKind::LBrace)?;
                    let prev_no_struct = self.no_struct_literal;
                    self.no_struct_literal = false;
                    let mut fields = Vec::new();
                    let mut base: Option<Box<Expr>> = None;
                    while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                        if self.eat(&TokenKind::DotDot) {
                            if base.is_some() {
                                self.no_struct_literal = prev_no_struct;
                                return Err(ParseError {
                                    message: format!(
                                        "duplicate struct update base `..` in `{full_name}`"
                                    ),
                                    span: self.span(),
                                });
                            }
                            base = Some(Box::new(self.parse_expr()?));
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                            continue;
                        }
                        let (fname, _) = self.expect_ident()?;
                        self.expect(TokenKind::Colon)?;
                        let fval = self.parse_expr()?;
                        fields.push((fname, fval));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.no_struct_literal = prev_no_struct;
                    self.expect(TokenKind::RBrace)?;
                    Ok(Expr::StructLit {
                        name: full_name,
                        fields,
                        base,
                        span,
                    })
                } else {
                    Ok(Expr::Var(full_name, span))
                }
            }
            other => Err(ParseError {
                message: format!("unexpected token `{:?}` in expression", other.kind),
                span: other.span,
            }),
        }
    }

    fn parse_match_expr(&mut self, span: Span) -> Result<Expr, ParseError> {
        let prev_no_struct = self.no_struct_literal;
        self.no_struct_literal = true;
        let scrutinee = Box::new(self.parse_expr()?);
        self.no_struct_literal = prev_no_struct;
        self.expect(TokenKind::LBrace)?;
        let mut arms = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let arm_span = self.span();
            let pattern = self.parse_pattern()?;
            let guard = if self.eat_kw("if") {
                Some(self.parse_or()?)
            } else {
                None
            };
            self.expect(TokenKind::FatArrow)?;
            let prev_ns = self.no_struct_literal;
            self.no_struct_literal = false;
            let body = self.parse_expr()?;
            self.no_struct_literal = prev_ns;
            let is_block_body = matches!(
                body,
                Expr::Block(_) | Expr::Match { .. } | Expr::Region { .. } | Expr::Provide { .. }
            );
            arms.push(MatchArm {
                pattern,
                guard,
                body,
                span: arm_span,
            });
            if !self.eat(&TokenKind::Comma)
                && !is_block_body
                && !matches!(self.peek().kind, TokenKind::RBrace)
            {
                return Err(ParseError {
                    message: format!(
                        "expected `,` or `}}` after match arm, found `{:?}`",
                        self.peek().kind
                    ),
                    span: self.span(),
                });
            }
        }
        self.expect(TokenKind::RBrace)?;
        Ok(Expr::Match {
            scrutinee,
            arms,
            span,
        })
    }

    fn parse_pattern(&mut self) -> Result<Pattern, ParseError> {
        let span = self.span();
        if self.eat(&TokenKind::Minus) {
            let tok = self.bump();
            match tok.kind {
                TokenKind::Int(n) => return Ok(Pattern::Int(-n, span)),
                other => {
                    return Err(ParseError {
                        message: format!("expected integer literal after `-` in pattern, found `{other:?}`"),
                        span: tok.span,
                    });
                }
            }
        }
        if self.eat(&TokenKind::LParen) {
            if self.eat(&TokenKind::RParen) {
                return Ok(Pattern::Unit(span));
            }
            let first = self.parse_pattern()?;
            if self.eat(&TokenKind::Comma) {
                let mut pats = vec![first];
                while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                    pats.push(self.parse_pattern()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(TokenKind::RParen)?;
                return Ok(Pattern::Tuple(pats, span));
            }
            self.expect(TokenKind::RParen)?;
            return Ok(first);
        }

        match self.bump() {
            Token {
                kind: TokenKind::Int(n),
                span,
            } => Ok(Pattern::Int(n, span)),
            Token {
                kind: TokenKind::Ident(s),
                span,
            } => {
                if s == "_" {
                    return Ok(Pattern::Wildcard(span));
                }
                if s == "true" {
                    return Ok(Pattern::Bool(true, span));
                }
                if s == "false" {
                    return Ok(Pattern::Bool(false, span));
                }
                if self.eat(&TokenKind::ColonColon) {
                    let (variant, _) = self.expect_ident()?;
                    let fields = if self.eat(&TokenKind::LParen) {
                        let mut sub = Vec::new();
                        while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                            sub.push(self.parse_pattern()?);
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(TokenKind::RParen)?;
                        sub
                    } else {
                        Vec::new()
                    };
                    return Ok(Pattern::Enum {
                        enum_name: Some(s),
                        variant,
                        fields,
                        span,
                    });
                }
                if matches!(self.peek().kind, TokenKind::LBrace)
                    && s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                {
                    self.expect(TokenKind::LBrace)?;
                    let mut fields = Vec::new();
                    let mut rest = false;
                    while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                        if self.eat(&TokenKind::DotDot) {
                            rest = true;
                            self.eat(&TokenKind::Comma);
                            break;
                        }
                        let (fname, fspan) = self.expect_ident()?;
                        let fpat = if self.eat(&TokenKind::Colon) {
                            self.parse_pattern()?
                        } else {
                            Pattern::Var(fname.clone(), fspan)
                        };
                        fields.push((fname, fpat));
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::RBrace)?;
                    return Ok(Pattern::Struct {
                        name: s,
                        fields,
                        rest,
                        span,
                    });
                }
                if matches!(self.peek().kind, TokenKind::LParen) {
                    self.expect(TokenKind::LParen)?;
                    let mut sub = Vec::new();
                    while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                        sub.push(self.parse_pattern()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(TokenKind::RParen)?;
                    return Ok(Pattern::Enum {
                        enum_name: None,
                        variant: s,
                        fields: sub,
                        span,
                    });
                }
                if s.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    Ok(Pattern::Enum {
                        enum_name: None,
                        variant: s,
                        fields: Vec::new(),
                        span,
                    })
                } else {
                    Ok(Pattern::Var(s, span))
                }
            }
            other => Err(ParseError {
                message: format!("unexpected token `{:?}` in pattern", other.kind),
                span: other.span,
            }),
        }
    }

    fn parse_arg_list(&mut self) -> Result<Vec<Expr>, ParseError> {
        self.expect(TokenKind::LParen)?;
        let prev_no_struct = self.no_struct_literal;
        self.no_struct_literal = false;
        let mut args = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
            args.push(self.parse_expr()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.no_struct_literal = prev_no_struct;
        self.expect(TokenKind::RParen)?;
        Ok(args)
    }
}

fn combine_mode_override(
    overrides: (Option<Uniqueness>, Option<Linearity>, Option<Locality>),
    base: Mode,
) -> Mode {
    Mode::new(
        overrides.0.unwrap_or(base.uniqueness),
        overrides.1.unwrap_or(base.linearity),
        overrides.2.unwrap_or(base.locality),
    )
}
