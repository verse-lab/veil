// (base, top, target, edge, full) -> (newTop, found)
// Top points immediately past the last occupied 24-byte root record.
lasso_cross_update:
  mov x9,x0
  mov x0,x1
  sub x10,x0,x9
  cbz x10,cross_no
  sub x0,x0,#24
cross_fold:
  ldr x10,[x0,#8]
  orr x3,x3,x10
  sub x10,x0,x9
  cbz x10,cross_keep
  ldr x5,[x0]
  sub x10,x2,x5
  orr x10,xzr,x10,lsr #63
  cbnz x10,cross_more
cross_keep:
  str x3,[x0,#8]
  add x0,x0,#24
  sub x10,x3,x4
  cbz x10,cross_yes
cross_no:
  mov x1,#0
  ret
cross_yes:
  mov x1,#1
  ret
cross_more:
  ldr x10,[x0,#16]
  orr x3,x3,x10
  sub x0,x0,#24
  b cross_fold
