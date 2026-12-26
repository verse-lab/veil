# (ids, states, size, key) -> (id, new size)
lasso_intern:
  movq (%rdi,%rcx,8),%rax
  cmpq $0,%rax
  jnz intern_found
  movq %rcx,(%rsi,%rdx,8)
  movq %rdx,%rax
  addq $1,%rdx
  movq %rdx,(%rdi,%rcx,8)
  ret
intern_found:
  subq $1,%rax
  ret
