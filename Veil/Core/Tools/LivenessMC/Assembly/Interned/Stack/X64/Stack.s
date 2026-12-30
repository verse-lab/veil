# (live slot, DFS slot, status pointer, position) -> position
lasso_push:
  movq %rdx,(%rdi)
  xorq %r8,%r8
  movq %r8,8(%rdi)
  movq %r8,16(%rdi)
  movq %rcx,(%rsi)
  movq %r8,8(%rsi)
  movq %rcx,%rax
  addq $1,%rcx
  movq %rcx,(%rdx)
  ret
