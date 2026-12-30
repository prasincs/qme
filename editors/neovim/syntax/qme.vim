" Core-QME syntax highlighting for Vim / Neovim
if exists("b:current_syntax")
  finish
endif

" Comments (line, expect-error directive, and nested /* ... */ block comments)
syntax match   qmeLineComment   "//.*$" contains=qmeTodo,@Spell
syntax match   qmeLineComment   ";\s*expect-error:.*$"
syntax region  qmeBlockComment  start="/\*" end="\*/" contains=qmeBlockComment,qmeTodo,@Spell
syntax keyword qmeTodo          contained TODO FIXME NOTE SAFETY

" Strings & escape sequences
syntax match   qmeEscape        contained "\\[ntr\"\\0]"
syntax region  qmeString        start="\"" skip="\\\"" end="\"" contains=qmeEscape

" Numbers (hex, float/scientific, decimal with underscores)
syntax match   qmeNumber        "\<\d[0-9_]*\>"
syntax match   qmeNumber        "\<0[xX][0-9a-fA-F_]\+\>"
syntax match   qmeFloat         "\<\d[0-9_]*\.\d[0-9_]*\([eE][+-]\?\d[0-9_]*\)\?\>"
syntax match   qmeFloat         "\<\d[0-9_]*[eE][+-]\?\d[0-9_]*\>"

" Declarations & control flow
syntax keyword qmeDecl          fn comptime extern struct enum let mut
syntax keyword qmeControl       if else for in while loop break continue return match where
syntax keyword qmeBoolean       true false

" QTT 5-point semiring grades, OxCaml 3-axis modes, and constant-time secret
syntax keyword qmeGrade         Aff Rel omega
syntax keyword qmeMode          unique aliased once many local global pure
syntax keyword qmeSecret        secret

" Algebraic effects & Control-Flow Linearity
syntax keyword qmeEffect        effect op provide with perform defer resume region context_local
syntax keyword qmeCfl           LinearOneShot AbortiveOneShot Multishot

" CBPV lazy thunks & pipeline operator
syntax keyword qmeLazy          lazy thunk force
syntax match   qmePipe          "|>"

" Grade-0 Prop_0 / Obs_0 verification & Verified Semantic Zoom
syntax keyword qmeVerify        spec predicate invariant ensures proof decreases assert defeq forall exists
syntax keyword qmeZoom          zoom zoom_chain proven claim witness collapse preserve mode via edges allow_ts_lift sequential_bounded obs
syntax keyword qmeBadge         TI TS LIVE
syntax match   qmeMacro         "#\<\(probe\|diagram\|view\|[A-Za-z_][A-Za-z0-9_]*\)\>"

" Built-in types & functions
syntax keyword qmeType          Int Nat Float U8 U32 U64 I64 Usize Bool String Unit Array Cap Lazy Stream View Seq Vec Option Result IO
syntax keyword qmeBuiltin       declassify_ct print_int print_str print_float read_file write_file old range filter map take fold sum

" Operators
syntax match   qmeOperator      "\.\.=\|\.\.\|->\|=>\|:=\|::\|==\|!=\|<=\|>=\|&&\|||\|<<\|>>"

" Highlight links
hi def link qmeLineComment   Comment
hi def link qmeBlockComment  Comment
hi def link qmeTodo          Todo
hi def link qmeString        String
hi def link qmeEscape        SpecialChar
hi def link qmeNumber        Number
hi def link qmeFloat         Float
hi def link qmeDecl          Keyword
hi def link qmeControl       Conditional
hi def link qmeBoolean       Boolean
hi def link qmeGrade         StorageClass
hi def link qmeMode          StorageClass
hi def link qmeSecret        Special
hi def link qmeEffect        Statement
hi def link qmeCfl           Type
hi def link qmeLazy          Keyword
hi def link qmePipe          Operator
hi def link qmeVerify        PreProc
hi def link qmeZoom          PreProc
hi def link qmeBadge         Constant
hi def link qmeMacro         Macro
hi def link qmeType          Type
hi def link qmeBuiltin       Function
hi def link qmeOperator      Operator

let b:current_syntax = "qme"
