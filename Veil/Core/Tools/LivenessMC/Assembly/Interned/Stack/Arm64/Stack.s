// (live slot, DFS slot, status pointer, position) -> position
lasso_push:
  str x2,[x0]
  str xzr,[x0,#8]
  str xzr,[x0,#16]
  str x3,[x1]
  str xzr,[x1,#8]
  add x4,x3,#1
  str x4,[x2]
  mov x0,x3
  ret
