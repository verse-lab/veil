# (end, begin) -> void
lasso_flush:
  movq $0,%rax
  subq $1,%rax
flush_loop:
  cmpq %rsi,%rdi
  jz flush_ret
  subq $24,%rdi
  movq (%rdi),%rdx
  movq %rax,(%rdx)
  jmp flush_loop
flush_ret:
  ret
