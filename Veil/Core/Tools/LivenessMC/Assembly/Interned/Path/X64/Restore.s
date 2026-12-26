# Follow immutable parent links and fill the path backwards.
lasso_restore:
  movq %rsi, %rcx
restore_loop:
  cmpq $0, %rdi
  jz restore_done
  movq (%rdi), %rdx
  movq 8(%rdi), %rdi
  subq $8, %rsi
  movq %rdx, (%rsi)
  jmp restore_loop
restore_done:
  movq %rsi, %rax
  movq %rcx, %rdx
  ret
