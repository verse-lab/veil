lasso_scc:
  mov x3, x2
  mov x2, #0
  add x9, x0, x1, lsl #3
  ldr x6, [x9, #0]
  cbnz x6, done
  mov x8, x1
  mov x1, #0
  mov x7, #0
push:
  add x3, x3, #1
  add x9, x0, x8, lsl #3
  str x3, [x9, #0]
  add x9, x0, x8, lsl #3
  str x3, [x9, #8]
  add x9, x0, x8, lsl #3
  str x2, [x9, #16]
  add x9, x0, x8, lsl #3
  str x1, [x9, #24]
  add x9, x0, x8, lsl #3
  str x7, [x9, #40]
  mov x2, x8
  mov x1, x8
  orr x4, xzr, #2013265920
  add x4, x4, #1
  mov x5, #0
scan:
  mov x7, x1
  mov x8, x5
  b lasso_edge
lasso_resume:
  mov x8, #0
  cbz x7, pop
  add x5, x5, #1
  mov x8, x7
  and x8, x8, #134217720
  and x7, x7, #2013265920
  add x9, x0, x8, lsl #3
  ldr x6, [x9, #0]
  cbz x6, descend
  eor x9, x6, #1
  cbz x9, scan
  and x4, x4, x7
  add x9, x0, x1, lsl #3
  ldr x7, [x9, #8]
  sub x9, x6, x7
  orr x9, xzr, x9, lsr #63
  cbnz x9, lower
  b scan
lower:
  add x9, x0, x1, lsl #3
  str x6, [x9, #8]
  b scan
descend:
  add x9, x0, x1, lsl #3
  str x5, [x9, #32]
  add x9, x0, x1, lsl #3
  str x4, [x9, #48]
  b push
pop:
  add x9, x0, x1, lsl #3
  ldr x7, [x9, #8]
  add x9, x0, x1, lsl #3
  ldr x8, [x9, #0]
  eor x9, x7, x8
  cbnz x9, merge
  cbz x4, report
  add x3, x3, #1
  mov x6, #1
flush:
  add x9, x0, x2, lsl #3
  str x3, [x9, #56]
  add x9, x0, x2, lsl #3
  str x4, [x9, #48]
  add x9, x0, x2, lsl #3
  str x6, [x9, #0]
  add x9, x0, x2, lsl #3
  ldr x8, [x9, #16]
  mov x7, x2
  mov x2, x8
  eor x9, x7, x1
  cbnz x9, flush
  add x9, x0, x1, lsl #3
  ldr x1, [x9, #24]
  cbz x1, done
  add x9, x0, x1, lsl #3
  ldr x4, [x9, #48]
  add x9, x0, x1, lsl #3
  ldr x5, [x9, #32]
  b scan
merge:
  add x9, x0, x1, lsl #3
  ldr x6, [x9, #40]
  and x4, x4, x6
  add x9, x0, x1, lsl #3
  ldr x1, [x9, #24]
  add x9, x0, x1, lsl #3
  ldr x6, [x9, #48]
  and x4, x4, x6
  add x9, x0, x1, lsl #3
  ldr x5, [x9, #32]
  add x9, x0, x1, lsl #3
  ldr x6, [x9, #8]
  sub x9, x7, x6
  orr x9, xzr, x9, lsr #63
  cbnz x9, lower_parent
  b scan
lower_parent:
  add x9, x0, x1, lsl #3
  str x7, [x9, #8]
  b scan
done:
  mov x1, #0
  mov x2, x3
report:
  mov x0, x1
  mov x1, x2
  ret
lasso_edge:
