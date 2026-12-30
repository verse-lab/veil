// src, n, edges, marks, generation -> number kept
lasso_filter:
  mov x5, xzr
keep_loop:
  cbz x1, keep_done
  ldr x6, [x0]
  ldr x7, [x6, #8]
  eor x7, x7, x4
  cbnz x7, keep_skip
  ldr x7, [x0, #8]
  ldr x8, [x0, #16]
  str x6, [x2]
  str x7, [x2, #8]
  str x8, [x3]
  add x2, x2, #16
  add x3, x3, #8
  add x5, x5, #1
keep_skip:
  add x0, x0, #24
  sub x1, x1, #1
  b keep_loop
keep_done:
  mov x0, x5
  ret
