# The first edge meeting a remaining mark wins. Return the length of
# the suffix starting at that edge, or zero when no such edge exists.
lasso_pick:
pick_loop:
  cmpq $0, %rsi
  jz pick_done
  movq 8(%rdi), %r8
  movq 16(%rdi), %r9
  andq %rdx, %r8
  andq %rcx, %r9
  orq %r9, %r8
  jnz pick_done
  addq $24, %rdi
  subq $1, %rsi
  jmp pick_loop
pick_done:
  movq %rdi, %rdx
  movq %rsi, %rax
  ret
