// (end, begin) -> void
lasso_flush:
  mov x4,#0
  sub x4,x4,#1
flush_loop:
  sub x2,x0,x1
  cbz x2,flush_ret
  sub x0,x0,#24
  ldr x3,[x0]
  str x4,[x3]
  b flush_loop
flush_ret:
  ret
