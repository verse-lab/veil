# (cursor, edges, low, pos, mask, fullMask) -> (action, rawStatus)
lasso_dispatch:
  movq (%rdi), %r10
  movq 8(%rdi), %r11
  cmpq %r11, %r10
  jz dispatch_exhausted
  movq %r10, %rax
  addq %rax, %rax
  movq (%rsi,%rax,8), %rdx
  movq (%rdx), %rdx
  addq $1, %r10
  movq %r10, (%rdi)
  cmpq $0, %rdx
  jz dispatch_push
  movq %rdx, %r11
  addq $1, %r11
  jz dispatch_skip
  movq $2, %rax
  ret
dispatch_push:
  movq $0, %rax
  ret
dispatch_skip:
  movq $1, %rax
  ret
dispatch_exhausted:
  cmpq %rcx, %rdx
  movq $0, %rdx
  jnz dispatch_merge
  cmpq %r9, %r8
  jnz dispatch_discard
  movq $4, %rax
  ret
dispatch_merge:
  movq $3, %rax
  ret
dispatch_discard:
  movq $5, %rax
  ret
