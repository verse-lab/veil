# tip, next free word, fallback -> {start, end}
lasso_emit:
  cmpq $0, %rdi
  je emit_default
  movq %rdi, %rcx
emit_walk:
  cmpq $0, %rcx
  je lasso_restore
  movq 8(%rcx), %rcx
  addq $8, %rsi
  jmp emit_walk
emit_default:
  movq %rdx, (%rsi)
  movq %rsi, %rcx
  addq $8, %rcx
  jmp restore_done
