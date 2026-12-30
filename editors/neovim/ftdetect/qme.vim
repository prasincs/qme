" Core-QME filetype detection for Vim / Neovim
augroup qme_ftdetect
  autocmd!
  autocmd BufRead,BufNewFile *.qme setfiletype qme
augroup END
