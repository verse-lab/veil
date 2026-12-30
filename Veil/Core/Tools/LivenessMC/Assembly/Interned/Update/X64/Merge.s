# (low, marks, target, edge, child, cycle) -> (low', marks')
lasso_merge:
  movq %rdi, %rax
  cmpq %rdx, %rdi
  js lasso_combine
  movq %rdx, %rax
lasso_combine:
  movq %rsi, %rdx
  orq %rcx, %rdx
  orq %r8, %rdx
  orq %r9, %rdx
  ret
