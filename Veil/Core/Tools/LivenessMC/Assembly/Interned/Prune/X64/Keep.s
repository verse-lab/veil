# src, n, edges, marks, generation -> number kept
lasso_filter:
  xorq %rax, %rax
keep_loop:
  cmpq $0, %rsi
  jz keep_done
  movq (%rdi), %r9
  movq 8(%r9), %r10
  cmpq %r8, %r10
  jnz keep_skip
  movq 8(%rdi), %r10
  movq 16(%rdi), %r11
  movq %r9, (%rdx)
  movq %r10, 8(%rdx)
  movq %r11, (%rcx)
  addq $16, %rdx
  addq $8, %rcx
  addq $1, %rax
keep_skip:
  addq $24, %rdi
  subq $1, %rsi
  jmp keep_loop
keep_done:
  ret
