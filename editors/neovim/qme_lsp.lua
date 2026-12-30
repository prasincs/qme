-- Core-QME Pure-Rust Incremental LSP integration for Neovim (0.10+ / 0.11+).
--
-- Usage:
--   require("qme_lsp").setup({
--     cmd = { "qme", "lsp" }, -- or { "cargo", "run", "-q", "-p", "qme-harness", "--bin", "qme", "--", "lsp" }
--   })

local M = {}

local function find_root(fname)
  local markers = { "Cargo.toml", ".git" }
  if vim.fs and vim.fs.root then
    return vim.fs.root(fname, markers) or vim.fs.dirname(fname)
  end
  return vim.fn.fnamemodify(fname, ":h")
end

--- Starts the Core-QME LSP client automatically for `*.qme` buffers.
---@param opts? { cmd?: string[], on_attach?: fun(client: vim.lsp.Client, bufnr: integer) }
function M.setup(opts)
  opts = opts or {}
  local cmd = opts.cmd or { "qme", "lsp" }

  vim.filetype.add({
    extension = {
      qme = "qme",
    },
  })

  local group = vim.api.nvim_create_augroup("CoreQmeLsp", { clear = true })
  vim.api.nvim_create_autocmd("FileType", {
    group = group,
    pattern = "qme",
    callback = function(args)
      local bufnr = args.buf
      local fname = vim.api.nvim_buf_get_name(bufnr)
      vim.lsp.start({
        name = "qme-lsp",
        cmd = cmd,
        root_dir = find_root(fname),
        on_attach = function(client, attached_bufnr)
          local map = function(lhs, rhs, desc)
            vim.keymap.set("n", lhs, rhs, { buffer = attached_bufnr, desc = desc })
          end
          map("K", vim.lsp.buf.hover, "Core-QME Hover (QTT/Modes/SMT/Zoom)")
          map("gd", vim.lsp.buf.definition, "Core-QME Go to Definition")
          map("gO", vim.lsp.buf.document_symbol, "Core-QME Document Symbols")
          map("[d", vim.diagnostic.goto_prev, "Previous Core-QME Diagnostic")
          map("]d", vim.diagnostic.goto_next, "Next Core-QME Diagnostic")
          if opts.on_attach then
            opts.on_attach(client, attached_bufnr)
          end
        end,
      })
    end,
  })
end

return M
