// (low, marks, target, edge, child, cycle) -> (low', marks')
lasso_merge:
  sub x6, x0, x2
  orr x6, xzr, x6, lsr #63
  cbnz x6, lasso_combine
  mov x0, x2
lasso_combine:
  orr x1, x1, x3
  orr x1, x1, x4
  orr x1, x1, x5
  ret
