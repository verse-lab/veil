# ctx, phase, response, edge -> next action
# first edge, seek marked edge, link, close = 1..4. Zero starts/ends.
lasso_stitch:
  cmpq $0, %rsi
  je stitch_initial
  cmpq $1, %rsi
  je stitch_first
  cmpq $2, %rsi
  je stitch_marked
  cmpq $3, %rsi
  je stitch_link
stitch_close:
  subq $8, %rdx
  movq %rdx, 24(%rdi)
stitch_done:
  movq $0, %rax
  ret
stitch_initial:
  movq 8(%rdi), %r8
  movq 16(%rdi), %r9
  orq %r9, %r8
  jnz stitch_seek
stitch_any:
  movq $1, %rax
  ret
stitch_first:
  cmpq $0, %rdx
  je stitch_done
  movq %rdx, 32(%rdi)
  movq %rcx, 40(%rdi)
stitch_connect:
  movq $3, %rax
  ret
stitch_link:
  movq 40(%rdi), %r8
  movq %r8, (%rdi)
  movq %rdx, 24(%rdi)
stitch_back:
  movq $4, %rax
  ret
stitch_marked:
  cmpq $0, %rcx
  je stitch_miss
  movq (%rcx), %r8
  movq %r8, (%rdi)
  movq %rdx, 24(%rdi)
  movq 8(%rdi), %r8
  movq 8(%rcx), %r10
  movq 16(%rdi), %r9
  movq 16(%rcx), %r11
  andq %r8, %r10
  andq %r9, %r11
  xorq %r10, %r8
  xorq %r11, %r9
  movq %r8, 8(%rdi)
  movq %r9, 16(%rdi)
  orq %r9, %r8
  jz stitch_back
stitch_seek:
  movq $2, %rax
  ret
stitch_miss:
  movq 24(%rdi), %rdx
  movq 48(%rdi), %r8
  cmpq %r8, %rdx
  jne stitch_close
  jmp stitch_done
