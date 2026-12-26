# (base, top, target, edge, full) -> (newTop, found)
# Top points immediately past the last occupied 24-byte root record.
lasso_cross_update:
  movq %rsi,%rax
  cmpq %rdi,%rax
  jz cross_no
  subq $24,%rax
cross_fold:
  movq 8(%rax),%r10
  orq %r10,%rcx
  cmpq %rdi,%rax
  jz cross_keep
  movq 0(%rax),%r9
  cmpq %r9,%rdx
  js cross_more
cross_keep:
  movq %rcx,8(%rax)
  addq $24,%rax
  cmpq %r8,%rcx
  jz cross_yes
cross_no:
  movq $0,%rdx
  ret
cross_yes:
  movq $1,%rdx
  ret
cross_more:
  movq 16(%rax),%r10
  orq %r10,%rcx
  subq $24,%rax
  jmp cross_fold
