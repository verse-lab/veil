// (ids, states, size, key) -> (id, new size)
lasso_intern:
  add x4,x0,x3,lsl #3
  ldr x5,[x4]
  cbnz x5,intern_found
  add x6,x1,x2,lsl #3
  str x3,[x6]
  mov x0,x2
  add x1,x2,#1
  str x1,[x4]
  ret
intern_found:
  sub x0,x5,#1
  mov x1,x2
  ret
