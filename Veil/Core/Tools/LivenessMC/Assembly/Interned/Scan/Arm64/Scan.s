lasso_scan:
  mov x4, xzr
scan_loop:
  cbz x1, scan_done
  ldr x5, [x0]
  ldr x5, [x5]
  sub x5, x5, x2
  orr x5, xzr, x5, lsr #63
  cbnz x5, scan_next
  ldr x6, [x0, #8]
  and x3, x3, x6
  orr x4, x4, x6
scan_next:
  add x0, x0, #16
  sub x1, x1, #1
  b scan_loop
scan_done:
  mov x0, x3
  mov x1, x4
  ret
