// Packed option and group layout shared with lasso_select.
// The second result word is zero iff all property marks and groups pass.
lasso_accept:
  ldr x6, [x3]
  and x6, x6, x4
  eor x6, x6, x4
  cbnz x6, accept_bad
  ldr x4, [x3, #8]
  ldr x5, [x3, #16]
  mov x3, #0
  b lasso_select
accept_bad:
  mov x1, #1
  mov x0, #0
  ret
