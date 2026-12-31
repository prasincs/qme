//! Comprehensive soundness & expressiveness tests for OxCaml Uniqueness + Borrowing +
//! 3-Axis Mode Lattice + Mode Crossing and all remaining cited literature invariants:
//!
//! 1. OxCaml Uniqueness & Modes Reference (`https://oxcaml.org/documentation/uniqueness/reference/`,
//!    `https://oxcaml.org/documentation/modes/reference/`, Lorenzen et al. ICFP 2024, Peters et al. 2026)
//! 2. Effekt (OOPSLA 2020) & Blaze (POPL 2026) second-class `Cap<E>` capability secrecy
//! 3. `F°_eff` Control-Flow Linearity (POPL 2024; Tang et al. Met) handler-clause purity
//! 4. CBPV Fire Triangle (Levy 1999; Pédrot & Tabareau POPL 2020) `Expr::Thunk` parity
//! 5. Verified Semantic Zoom (CertiKOS CAL/CCAL, Event-B, CCR 2.0 WET) `once` anti-laundering

use qme_core::lang::{check_source, CheckReport};

fn assert_ok(label: &str, src: &str) -> CheckReport {
    let report = check_source(src);
    assert!(
        report.is_ok(),
        "[{label}] expected OK, got diagnostics: {:#?}\nsource:\n{src}",
        report.diagnostics
    );
    report
}

fn assert_err(label: &str, src: &str, expected_code: &str) -> CheckReport {
    let report = check_source(src);
    assert!(
        report.diagnostics.iter().any(|d| d.code == expected_code),
        "[{label}] expected `{expected_code}`, got diagnostics: {:#?}\nsource:\n{src}",
        report.diagnostics
    );
    report
}

#[test]
fn oxcaml_sequential_unique_use_and_two_phase_initialization() {
    // 1. Sequential double-unique consumption MUST fail with E-Mode-UniqueViolation
    assert_err(
        "double unique consume",
        r#"
fn consume(x: unique Array<Int, 4>) -> Int {
  return x[0];
}
fn bad(x: unique Array<Int, 4>) -> Int {
  let a: Int = consume(x);
  let b: Int = consume(x);
  return a + b;
}
"#,
        "E-Mode-UniqueViolation",
    );

    // 2. Two-phase initialization: mutate uniquely first, then permanently alias globally -> PASSES
    assert_ok(
        "two-phase init mutate then share globally",
        r#"
fn share_global(x: Array<Int, 4>) -> Int {
  return x[0];
}
fn good() -> Int {
  let mut buf: unique Array<Int, 4> = Array::fill(4, 0);
  buf = buf.set_inplace(0, 42);
  let a: Int = share_global(buf);
  let b: Int = share_global(buf);
  return a + b;
}
"#,
    );

    // 3. Permanent global aliasing invalidates subsequent unique consumption -> E-Mode-UniqueViolation
    assert_err(
        "share globally then consume uniquely",
        r#"
fn share_global(x: Array<Int, 4>) -> Int {
  return x[0];
}
fn consume_unique(x: unique Array<Int, 4>) -> Int {
  return x[0];
}
fn bad(x: unique Array<Int, 4>) -> Int {
  let a: Int = share_global(x);
  let b: Int = consume_unique(x);
  return a + b;
}
"#,
        "E-Mode-UniqueViolation",
    );

    // 4. Permanent global aliasing invalidates subsequent in-place mutation -> E-Mode-AliasedMutation
    assert_err(
        "share globally then set_inplace",
        r#"
fn share_global(x: Array<Int, 4>) -> Int {
  return x[0];
}
fn bad() -> unique Array<Int, 4> {
  let mut buf: unique Array<Int, 4> = Array::fill(4, 0);
  let _ = share_global(buf);
  buf = buf.set_inplace(0, 99);
  return buf;
}
"#,
        "E-Mode-AliasedMutation",
    );
}

#[test]
fn oxcaml_borrowing_local_vs_global_and_simultaneous_args() {
    // 1. OxCaml Borrowing: `local` read-only borrow restores caller uniqueness!
    assert_ok(
        "local borrow restores uniqueness",
        r#"
fn read_local(x: local Array<Int, 4>) -> Int {
  return x[0];
}
fn consume_unique(x: unique Array<Int, 4>) -> Int {
  return x[0];
}
fn good(x: unique Array<Int, 4>) -> Int {
  let a: Int = read_local(x);
  let b: Int = read_local(x);
  let c: Int = consume_unique(x);
  return a + b + c;
}
"#,
    );

    // 2. Multiple simultaneous `local` borrows in the same call PASSES (e.g. `mul(a, a)`)
    assert_ok(
        "simultaneous local borrows allowed",
        r#"
fn dot_local(a: local Array<Int, 4>, b: local Array<Int, 4>) -> Int {
  return a[0] * b[0];
}
fn good(x: unique Array<Int, 4>) -> Int {
  return dot_local(x, x);
}
"#,
    );

    // 3. Simultaneous `local` borrow + `unique` consumption in the same call -> E-Mode-UniqueAlias
    assert_err(
        "simultaneous local borrow and unique consume",
        r#"
fn borrow_and_consume(a: local Array<Int, 4>, b: unique Array<Int, 4>) -> Int {
  return a[0] + b[0];
}
fn bad(x: unique Array<Int, 4>) -> Int {
  return borrow_and_consume(x, x);
}
"#,
        "E-Mode-UniqueAlias",
    );
}

#[test]
fn oxcaml_branch_mixing_unique_and_aliased() {
    // 1. OxCaml Reference: mixing unique consumption in one branch & repeated global sharing in the other PASSES!
    assert_ok(
        "branch mixes unique consume and aliased share",
        r#"
fn free_buf(x: unique Array<Int, 4>) -> Int {
  return x[0];
}
fn share_buf(x: Array<Int, 4>) -> Int {
  return x[0];
}
fn good(cond: Bool, t: unique Array<Int, 4>) -> Int {
  if cond {
    return free_buf(t);
  } else {
    let a: Int = share_buf(t);
    let b: Int = share_buf(t);
    return a + b;
  }
}
"#,
    );

    // 2. MAY-consume join: consuming `t` in one branch forbids ANY use after `if`
    assert_err(
        "use after consumed in one branch",
        r#"
fn free_buf(x: unique Array<Int, 4>) -> Int {
  return x[0];
}
fn share_buf(x: Array<Int, 4>) -> Int {
  return x[0];
}
fn bad(cond: Bool, t: unique Array<Int, 4>) -> Int {
  if cond {
    let _ = free_buf(t);
  } else {
    let _ = share_buf(t);
  }
  return share_buf(t);
}
"#,
        "E-Mode-UniqueViolation",
    );

    // 3. MAY-alias join: aliasing `t` in one branch forbids unique use after `if`, but allows global sharing!
    assert_err(
        "unique use after aliased in one branch",
        r#"
fn free_buf(x: unique Array<Int, 4>) -> Int {
  return x[0];
}
fn share_buf(x: Array<Int, 4>) -> Int {
  return x[0];
}
fn bad(cond: Bool, t: unique Array<Int, 4>) -> Int {
  if cond {
    let _ = share_buf(t);
  }
  return free_buf(t);
}
"#,
        "E-Mode-UniqueViolation",
    );

    assert_ok(
        "shared use after aliased in one branch is fine",
        r#"
fn share_buf(x: Array<Int, 4>) -> Int {
  return x[0];
}
fn good(cond: Bool, t: unique Array<Int, 4>) -> Int {
  if cond {
    let _ = share_buf(t);
  }
  return share_buf(t);
}
"#,
    );
}

#[test]
fn oxcaml_field_projection_tree_and_syntactic_aliases() {
    let header = r#"
struct Pair {
  a: unique Array<Int, 4>,
  b: unique Array<Int, 4>,
}
fn free_arr(x: unique Array<Int, 4>) -> Int { return x[0]; }
fn free_pair(p: unique Pair) -> Int { return p.a[0]; }
fn id_pair(p: unique Pair) -> unique Pair { return p; }
fn pair_consume(x: unique Array<Int, 4>, y: unique Array<Int, 4>) -> Int { return x[0] + y[0]; }
"#;

    // 1. Disjoint fields consumed sequentially -> PASSES
    assert_ok(
        "disjoint fields consumed sequentially",
        &format!(
            "{header}\nfn good(r: unique Pair) -> Int {{\n  let x: Int = free_arr(r.a);\n  let y: Int = free_arr(r.b);\n  return x + y;\n}}\n"
        ),
    );

    // 2. Disjoint fields moved simultaneously in one call -> PASSES
    assert_ok(
        "disjoint fields in same call",
        &format!(
            "{header}\nfn good(r: unique Pair) -> Int {{\n  return pair_consume(r.a, r.b);\n}}\n"
        ),
    );

    // 3. Same field moved twice in same call -> E-Mode-UniqueAlias
    assert_err(
        "overlapping field in same call",
        &format!(
            "{header}\nfn bad(r: unique Pair) -> Int {{\n  return pair_consume(r.a, r.a);\n}}\n"
        ),
        "E-Mode-UniqueAlias",
    );

    // 4. OxCaml syntactic alias `let x = r; free(x.a); free(r.b)` -> PASSES
    assert_ok(
        "syntactic alias disjoint fields",
        &format!(
            "{header}\nfn good(r: unique Pair) -> Int {{\n  let x: unique Pair = r;\n  let u: Int = free_arr(x.a);\n  let v: Int = free_arr(r.b);\n  return u + v;\n}}\n"
        ),
    );

    // 5. Partial child consumption invalidates parent `r` -> E-Mode-UniqueViolation
    assert_err(
        "partial child invalidates parent",
        &format!(
            "{header}\nfn bad(r: unique Pair) -> Int {{\n  let _ = free_arr(r.a);\n  return free_pair(r);\n}}\n"
        ),
        "E-Mode-UniqueViolation",
    );

    // 6. Syntactic alias child consumption invalidates parent `r` -> E-Mode-UniqueViolation
    assert_err(
        "syntactic alias child invalidates parent",
        &format!(
            "{header}\nfn bad(r: unique Pair) -> Int {{\n  let x: unique Pair = r;\n  let _ = free_arr(x.a);\n  return free_pair(r);\n}}\n"
        ),
        "E-Mode-UniqueViolation",
    );

    // 7. Non-syntactic function call `id_pair(r)` consumes whole `r` -> E-Mode-UniqueViolation
    assert_err(
        "non-syntactic id_pair consumes r",
        &format!(
            "{header}\nfn bad(r: unique Pair) -> Int {{\n  let x: unique Pair = id_pair(r);\n  let u: Int = free_arr(x.a);\n  let v: Int = free_arr(r.b);\n  return u + v;\n}}\n"
        ),
        "E-Mode-UniqueViolation",
    );

    // 8. Reconstructing a fresh struct consumes its moved fields -> E-Mode-UniqueViolation
    assert_err(
        "struct literal consumes moved unique fields",
        &format!(
            "{header}\nfn bad(r: unique Pair) -> Int {{\n  let x: unique Pair = Pair {{ a: r.a, b: r.b }};\n  let u: Int = free_arr(x.a);\n  let v: Int = free_arr(r.b);\n  return u + v;\n}}\n"
        ),
        "E-Mode-UniqueViolation",
    );
}

#[test]
fn oxcaml_tuple_matching_independent_element_modes() {
    let header = r#"
fn consume_u(x: unique Array<Int, 4>) -> Int { return x[0]; }
fn read_g(x: Array<Int, 4>) -> Int { return x[0]; }
"#;

    // 1. Matching `(u, a)` preserves `u`'s uniqueness independently of `a`'s aliasing!
    assert_ok(
        "tuple match preserves independent uniqueness",
        &format!(
            "{header}\nfn good(u: unique Array<Int, 4>, a: Array<Int, 4>) -> Int {{\n  match (u, a) {{\n    (p, q) => consume_u(p) + read_g(q)\n  }}\n}}\n"
        ),
    );

    // 2. Trying to consume the aliased tuple element `q` uniquely fails -> E-Mode-UniqueViolation
    assert_err(
        "tuple match rejects consuming aliased element uniquely",
        &format!(
            "{header}\nfn bad(u: unique Array<Int, 4>, a: Array<Int, 4>) -> Int {{\n  match (u, a) {{\n    (p, q) => consume_u(p) + consume_u(q)\n  }}\n}}\n"
        ),
        "E-Mode-UniqueViolation",
    );

    // 3. Consuming `p` inside tuple match consumes the underlying outer `u` -> E-Mode-UniqueViolation
    assert_err(
        "tuple match propagates consumption to outer unique var",
        &format!(
            "{header}\nfn bad(u: unique Array<Int, 4>, a: Array<Int, 4>) -> Int {{\n  let v: Int = match (u, a) {{\n    (p, q) => consume_u(p) + read_g(q)\n  }};\n  return v + consume_u(u);\n}}\n"
        ),
        "E-Mode-UniqueViolation",
    );
}

#[test]
fn oxcaml_three_axis_submoding_mode_crossing_loops_and_closures() {
    // 1. `aliased -> unique` rejected on let/return/call
    assert_err(
        "aliased to unique via let",
        r#"
fn bad(x: Array<Int, 4>) -> Int {
  let y: unique Array<Int, 4> = x;
  return y[0];
}
"#,
        "E-Mode-UniqueViolation",
    );

    // 2. `once -> many` rejected via call
    assert_err(
        "once to many via call",
        r#"
fn takes_many(x: many Int) -> Int { return x; }
fn bad(x: 1 once Int) -> Int {
  return takes_many(x);
}
"#,
        "E-Mode-Linearity",
    );

    // 3. `local -> global` rejected via Enum constructor escape (`Option::Some(local)`)
    assert_err(
        "local escape wrapped in enum",
        r#"
enum MaybeBuf {
  None,
  Some(Array<Int, 4>),
}
fn bad(x: local Array<Int, 4>) -> MaybeBuf {
  return MaybeBuf::Some(x);
}
"#,
        "E-Local-Escape",
    );

    // 4. Scalar & C-like unit enum mode crossing PASSES, whereas nominal struct does NOT cross
    assert_ok(
        "scalar and unit enum cross uniqueness and locality",
        r#"
enum Color { Red, Black }
fn take_u_color(c: unique Color) -> Color { return c; }
fn good(c: local Color, x: local Int) -> (Color, Int) {
  let c2: Color = take_u_color(c);
  return (c2, x);
}
"#,
    );

    assert_err(
        "nominal struct does not cross locality",
        r#"
struct Token { id: Int }
fn bad(t: local Token) -> Token {
  return t;
}
"#,
        "E-Local-Escape",
    );

    assert_err(
        "nominal struct does not cross uniqueness",
        r#"
struct Token { id: Int }
fn consume_tok(t: unique Token) -> Int { return t.id; }
fn bad(t: Token) -> Int {
  return consume_tok(t);
}
"#,
        "E-Mode-UniqueViolation",
    );

    // 5. Loop consuming outer `unique` without reassignment -> E-Mode-UniqueViolation
    assert_err(
        "loop consumes outer unique without reassignment",
        r#"
fn consume(x: unique Array<Int, 4>) -> Int { return x[0]; }
fn bad(u: unique Array<Int, 4>) -> Int {
  let mut s: Int = 0;
  for _i in 0..3 {
    s = s + consume(u);
  }
  return s;
}
"#,
        "E-Mode-UniqueViolation",
    );

    // 6. Loop consuming AND reassigning `u = step(u)` -> PASSES
    assert_ok(
        "loop consumes and reassigns unique",
        r#"
fn step(x: unique Array<Int, 4>) -> unique Array<Int, 4> {
  return x.set_inplace(0, x[0] + 1);
}
fn good(u0: unique Array<Int, 4>) -> unique Array<Int, 4> {
  let mut u: unique Array<Int, 4> = u0;
  for _i in 0..3 {
    u = step(u);
  }
  return u;
}
"#,
    );

    // 7. `once` closure capturing `unique` consumes it in outer scope + calling `1 once` closure twice fails
    assert_err(
        "once closure consumes captured unique in outer scope",
        r#"
fn consume(x: unique Array<Int, 4>) -> Int { return x[0]; }
fn bad(u: unique Array<Int, 4>) -> Int {
  let f: 1 once fn[once](Int) -> Int = fn[once](k: Int) => consume(u) + k;
  let a: Int = f(1);
  let b: Int = consume(u);
  return a + b;
}
"#,
        "E-Mode-UniqueViolation",
    );

    assert_err(
        "calling 1 once closure twice fails",
        r#"
fn bad(x: Int) -> Int {
  let f: 1 once fn[once](Int) -> Int = fn[once](k: Int) => x + k;
  let a: Int = f(1);
  let b: Int = f(2);
  return a + b;
}
"#,
        "E-QTT-Linearity",
    );
}

#[test]
fn effekt_blaze_second_class_capability_secrecy() {
    let header = r#"
effect Log : LinearOneShot { op write(x: Int) -> () }
enum CapWrap { None, Some(Cap<Log>) }
struct CapHolder { cap: Cap<Log> }
"#;

    // 1. Passing `Cap<Log>` downward to a helper and using inside a `local` closure PASSES!
    assert_ok(
        "downward cap passing and local closure capture",
        &format!(
            r#"{header}
fn helper(c: Cap<Log>, v: Int) -> Int ! Log {{
  let _ = perform c.write(v);
  return v + 1;
}}
fn good(n: Int) -> Int {{
  return provide c : Cap<Log> with {{
    op write(x: Int) -> () {{ return (); }}
  }} in {{
    let f: local fn[local](Int) -> Int ! Log = fn[local](k: Int) => helper(c, k);
    return f(n);
  }};
}}
"#
        ),
    );

    // 2. Returning `Cap<Log>` directly from `provide` -> E-Cap-Escape
    assert_err(
        "return Cap from provide",
        &format!(
            r#"{header}
fn bad() -> Cap<Log> {{
  return provide c : Cap<Log> with {{
    op write(x: Int) -> () {{ return (); }}
  }} in {{
    return c;
  }};
}}
"#
        ),
        "E-Cap-Escape",
    );

    // 3. Returning `Cap<Log>` wrapped in an enum -> E-Cap-Escape
    assert_err(
        "return Cap wrapped in enum",
        &format!(
            r#"{header}
fn bad() -> CapWrap {{
  return provide c : Cap<Log> with {{
    op write(x: Int) -> () {{ return (); }}
  }} in {{
    return CapWrap::Some(c);
  }};
}}
"#
        ),
        "E-Cap-Escape",
    );

    // 4. Returning `Cap<Log>` wrapped in a struct -> E-Cap-Escape
    assert_err(
        "return Cap wrapped in struct",
        &format!(
            r#"{header}
fn bad() -> CapHolder {{
  return provide c : Cap<Log> with {{
    op write(x: Int) -> () {{ return (); }}
  }} in {{
    return CapHolder {{ cap: c }};
  }};
}}
"#
        ),
        "E-Cap-Escape",
    );

    // 5. Capturing `Cap<Log>` inside a `global` closure -> E-Cap-Escape
    assert_err(
        "capture Cap in global closure",
        &format!(
            r#"{header}
fn bad() -> fn[many](Int) -> () ! Log {{
  return provide c : Cap<Log> with {{
    op write(x: Int) -> () {{ return (); }}
  }} in {{
    return fn[many](x: Int) => perform c.write(x);
  }};
}}
"#
        ),
        "E-Cap-Escape",
    );

    // 6. Capturing `Cap<Log>` inside a `global` `lazy` thunk -> E-Cap-Escape
    assert_err(
        "capture Cap in global lazy",
        &format!(
            r#"{header}
fn bad() -> Lazy<Int> {{
  return provide c : Cap<Log> with {{
    op write(x: Int) -> () {{ return (); }}
  }} in {{
    let t: Lazy<Int> = lazy {{
      let _ = perform c.write(1);
      return 1;
    }};
    return t;
  }};
}}
"#
        ),
        "E-Cap-Escape",
    );
}

#[test]
fn cfl_linear_oneshot_handler_clause_cannot_abort_or_multishot() {
    // 1. `LinearOneShot` handler clause invoking unhandled `AbortiveOneShot` effect -> E-CFL-Violation
    assert_err(
        "linear handler clause performs abortive effect",
        r#"
effect Tick : LinearOneShot   { op tick(x: Int) -> Int }
effect Fail : AbortiveOneShot { op fail(code: Int) -> () }

fn bad(f: Cap<Fail>) -> Int ! Fail {
  return provide t : Cap<Tick> with {
    op tick(x: Int) -> Int {
      let _ = perform f.fail(x);
      return x;
    }
  } in {
    return perform t.tick(1);
  };
}
"#,
        "E-CFL-Violation",
    );

    // 2. `LinearOneShot` handler clause invoking unhandled `Multishot` effect -> E-CFL-Violation
    assert_err(
        "linear handler clause performs multishot effect",
        r#"
effect Tick   : LinearOneShot { op tick(x: Int) -> Int }
effect Choice : Multishot     { op flip() -> Bool }

fn bad(ch: Cap<Choice>) -> Int ! Choice {
  return provide t : Cap<Tick> with {
    op tick(x: Int) -> Int {
      if perform ch.flip() {
        return x + 1;
      }
      return x;
    }
  } in {
    return perform t.tick(1);
  };
}
"#,
        "E-CFL-Violation",
    );
}

#[test]
fn cbpv_fire_triangle_thunk_parity() {
    // 1. `thunk` capturing `once` linear variable inside `many` thunk -> E-Mode-Capture
    assert_err(
        "many thunk captures once binding",
        r#"
fn consume(x: 1 once Int) -> Int { return x; }
fn bad(x: 1 once Int) -> Int {
  let _t = thunk(consume(x));
  return 0;
}
"#,
        "E-Mode-Capture",
    );

    // 2. `thunk` capturing `Cap<E>` escapes into `global` -> E-Cap-Escape
    assert_err(
        "global thunk captures capability",
        r#"
effect Log : LinearOneShot { op write(x: Int) -> () }
fn bad() -> fn[many]() -> () ! Log {
  return provide c : Cap<Log> with {
    op write(x: Int) -> () { return (); }
  } in {
    return thunk(perform c.write(1));
  };
}
"#,
        "E-Cap-Escape",
    );

    // 3. Pure `thunk` in `Exec` PASSES
    assert_ok(
        "pure thunk in Exec passes",
        r#"
fn good(x: Int) -> Int {
  let _t = thunk(x + 1);
  return x;
}
"#,
    );
}

#[test]
fn semantic_zoom_anti_laundering_once_collapse() {
    // 1. Claiming `collapse mode tx: unique -> pure;` when `tx` is actually `1 once` in source `fn` -> E-Zoom-OnceCollapse
    assert_err(
        "zoom laundering once binding as unique",
        r#"
spec TxSpec {
  op commit(v: Int) -> Int;
}
fn tx_impl(tx: 1 once Int) -> Int {
  return tx + 1;
}
zoom LaunderingZoom : tx_impl <=[TS] TxSpec {
  sequential_bounded: true;
  invariant tx >= 0;
  witness out := tx + 1;
  collapse mode tx: unique -> pure;
}
"#,
        "E-Zoom-OnceCollapse",
    );

    // 2. Genuine `unique` (`many`) binding collapsing `unique -> pure` PASSES!
    assert_ok(
        "zoom genuine unique collapse passes",
        r#"
spec BufSpec {
  op read0(v: Seq<Int>) -> Int;
}
fn buf_impl(buf: unique Array<Int, 4>) -> Int {
  return buf[0];
}
zoom GenuineUniqueZoom : buf_impl <=[TS] BufSpec {
  sequential_bounded: true;
  invariant buf.len() == 4;
  witness out := buf[0];
  collapse mode buf: unique -> pure;
}
"#,
    );
}
