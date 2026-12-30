// Reply to the previous edge, then request the next pair or finish.
// Context holds the next source pointer, stop, closing vertex, target,
// followed by summary.property, summary.alive and summary.seen.
lasso_validate:
  and x1, x1, x2
  cbz x1, validate_bad
  ldr x6, [x0, #32]
  orr x6, x6, x3
  str x6, [x0, #32]
  ldr x6, [x0, #40]
  and x6, x6, x4
  str x6, [x0, #40]
  ldr x6, [x0, #48]
  orr x6, x6, x5
  str x6, [x0, #48]
validate_next:
  ldr x6, [x0]
  ldr x7, [x0, #8]
  eor x8, x6, x7
  cbz x8, validate_done
  add x6, x6, #8
  eor x8, x6, x7
  cbz x8, validate_wrap
  ldr x8, [x6]
  b validate_pair
validate_wrap:
  ldr x8, [x0, #16]
  cbz x8, validate_done
validate_pair:
  str x6, [x0]
  str x8, [x0, #24]
validate_ask:
  mov x0, #1
  ret
validate_done:
  mov x0, #2
  ret
validate_bad:
  mov x0, #0
  ret
