# Core-QME Editor Integration & Syntax Highlighting (`qme lsp`)

Core-QME ships a **Pure-Rust incremental LSP server** (`qme lsp`, backed by `qme-salsa` and `qme_core::lang::lexer::lex`) alongside zero-Node.js syntax grammars for VS Code, Neovim, Helix, and Zed.

## Installing `qme`

Build or install the `qme` CLI binary from the repository root:

```bash
cargo install --path crates/qme-harness --bin qme
# Or run directly without installing:
# cargo run -q -p qme-harness --bin qme -- lsp
```

Verify the LSP server responds over stdio (`Content-Length` framed JSON-RPC 2.0):

```bash
qme lsp
```

### Supported LSP Features

- **Incremental Diagnostics (`textDocument/publishDiagnostics`)** — real Salsa-cached checking with cross-module `// use` signature cutoff, exact `E-*` codes, and actionable help hints.
- **Semantic Highlighting (`textDocument/semanticTokens/full`)** — powered directly by `qme_core::lang::lexer::lex` (keywords, QTT grades, OxCaml 3-axis modes, `secret`, algebraic effects, `lazy`/`force`, `spec`/`proof`/`zoom`/`obs`, `#probe` macros, types, numbers, strings, comments, operators).
- **Hover (`textDocument/hover`)** — Markdown signatures, QTT grades, OxCaml modes, effect rows, SMT discharge counts, Inferred Debug Zoom / Verified Semantic Zoom badges, and Salsa content hashes.
- **Document Symbols (`textDocument/documentSymbol`)** — `fn`, `comptime fn`, `extern fn`, `struct`, `enum`, `effect`, `spec`, `zoom`, and `zoom_chain` outlines.
- **Go to Definition (`textDocument/definition`)** — intra-file and cross-module (`// use`) navigation.
- **Completion (`textDocument/completion`)** — keywords, OxCaml modes, QTT grades, types, builtins, `#probe`/`#diagram`, and in-document / imported symbols.

---

## VS Code (and Shiki / Sublime / GitHub)

1. **Syntax Highlighting (TextMate):**
   Copy `editors/textmate/qme.tmLanguage.json` (`scopeName: "source.qme"`) into your local VS Code user extension or TextMate grammar folder (or load it directly in Sublime Text / Shiki / Bat).
2. **LSP (`qme lsp`):**
   Point any generic LSP client extension (such as `vscode-languageclient` or a custom language client) at:
   - Command: `qme`
   - Args: `["lsp"]`
   - Language ID / file glob: `qme` (`**/*.qme`)

*(Note: Core-QME follows a strict Pure-Rust workspace policy, so `editors/textmate/` intentionally contains only the pure-JSON grammar with zero `package.json` / Node.js / TypeScript files.)*

---

## Neovim (0.10+ / 0.11+)

1. Add `editors/neovim` to your Neovim runtimepath (for `ftdetect/qme.vim` and `syntax/qme.vim`), or copy those files into `~/.config/nvim/`.
2. Copy `editors/neovim/qme_lsp.lua` into `~/.config/nvim/lua/qme_lsp.lua` and enable it in `init.lua`:

```lua
require("qme_lsp").setup({
  cmd = { "qme", "lsp" },
})
```

Neovim will automatically enable syntax highlighting, semantic tokens, diagnostics, `K` hover, `gd` go-to-definition, and `gO` document symbols on all `*.qme` files.

---

## Helix

Merge `editors/helix/languages.toml` into `~/.config/helix/languages.toml`:

```toml
[language-server.qme-lsp]
command = "qme"
args = ["lsp"]

[[language]]
name = "qme"
scope = "source.qme"
file-types = ["qme"]
roots = ["Cargo.toml", ".git"]
comment-token = "//"
block-comment-tokens = { start = "/*", end = "*/" }
language-servers = ["qme-lsp"]
```

Verify with `hx --health qme`.

---

## Zed

Configure `qme lsp` in your Zed `settings.json` (`~/.config/zed/settings.json`):

```json
{
  "lsp": {
    "qme-lsp": {
      "binary": {
        "path": "qme",
        "arguments": ["lsp"]
      }
    }
  },
  "file_types": {
    "Core-QME": ["qme"]
  }
}
```

For syntax colors in Zed, import `editors/textmate/qme.tmLanguage.json` or pair with Zed's semantic token highlighting from `qme-lsp`.
