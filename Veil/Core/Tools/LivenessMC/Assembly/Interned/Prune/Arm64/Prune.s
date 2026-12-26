// Insert one pending SCC before the older queue.
lasso_offer:
  and x4, x2, x3
  eor x3, x3, x4
  cbz x3, offer_done
  ldr x5, [x0]
  str x5, [x1]
  str x2, [x1, #8]
  str x3, [x1, #16]
  str x1, [x0]
  mov x0, x1
offer_done:
  ret

// Pop the lowest outstanding option, retaining any sibling work.
lasso_next:
  mov x6, x0
  ldr x0, [x6]
  mov x1, xzr
  cbz x0, next_done
  ldr x2, [x0, #16]
  ldr x3, [x0, #8]
  sub x1, xzr, x2
  and x1, x1, x2
  eor x2, x2, x1
  str x2, [x0, #16]
  cbnz x2, next_region
  ldr x4, [x0]
  str x4, [x6]
next_region:
  orr x1, x1, x3
next_done:
  ret
