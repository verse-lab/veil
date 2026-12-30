// (pass, component, regions, generation)
lasso_restart:
  ldr x4, [x1, #24]
  ldr x5, [x1, #32]
  str x4, [x0, #8]
  str x5, [x0, #16]
  str x2, [x0, #136]
  mov x6, xzr
restart_loop:
  eor x7, x4, x5
  cbz x7, restart_done
  ldr x8, [x4]
  str x6, [x8]
  str x3, [x8, #8]
  add x4, x4, #8
  b restart_loop
restart_done:
  ret
