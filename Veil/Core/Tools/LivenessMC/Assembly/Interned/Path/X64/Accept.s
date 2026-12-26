# Packed option and group layout shared with lasso_select.
# The second result word is zero iff all property marks and groups pass.
lasso_accept:
  movq (%rcx), %r10
  andq %r8, %r10
  cmpq %r8, %r10
  jne accept_bad
  movq 8(%rcx), %r8
  movq 16(%rcx), %r9
  movq $0, %rcx
  jmp lasso_select
accept_bad:
  movq $1, %rdx
  movq $0, %rax
  ret
