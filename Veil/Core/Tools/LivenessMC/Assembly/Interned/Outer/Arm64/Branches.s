// (verdict, total, delta, cursor, stop) -> (code, total)
lasso_branches:
  cbnz x0,branches_stop
  eor x5,x2,x1
  add x6,x2,x1
  eor x7,x2,x6
  and x5,x5,x7
  eor x5,x5,x1
  orr x5,xzr,x5,lsr #63
  cbnz x5,branches_carry
  mov x1,x6
  sub x5,x3,x4
  cbz x5,branches_stop
  add x0,x3,#1
branches_stop:
  ret
branches_carry:
  mov x0,#3
  ret
