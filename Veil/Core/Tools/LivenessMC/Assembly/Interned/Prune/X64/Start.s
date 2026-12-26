# (pass, component, regions, generation)
lasso_restart:
  movq 24(%rsi), %r8
  movq 32(%rsi), %r9
  movq %r8, 8(%rdi)
  movq %r9, 16(%rdi)
  movq %rdx, 136(%rdi)
  xorq %rax, %rax
restart_loop:
  cmpq %r9, %r8
  jz restart_done
  movq (%r8), %r10
  movq %rax, (%r10)
  movq %rcx, 8(%r10)
  addq $8, %r8
  jmp restart_loop
restart_done:
  ret
