  // A closed cycle is a violation, independent of the cursor.
  and x8, x5, #128
  cbnz x8, lasso_failed

  // Stop when the property gate and phase bit are both set.
  and x8, x5, #48
  eor x8, x8, #48
  cbz x8, lasso_end

  // Toggle phase on every edge.
  and x8, x5, #64
  eor x7, x5, #16
  cbnz x8, lasso_tracking

  // First continue without tracking, then start tracking.
  cbz x6, lace_accept
  sub x8, x6, #1
  cbnz x8, lasso_end
  add x7, x7, #64
  b lace_accept

lasso_tracking:
  // A tracked edge closes the cycle. There is only one successor.
  cbnz x6, lasso_end
  add x7, x7, #128
  b lace_accept

lasso_end:
  mov x7, #0
  b lace_accept
lasso_failed:
  mov x7, #1
  b lace_accept
