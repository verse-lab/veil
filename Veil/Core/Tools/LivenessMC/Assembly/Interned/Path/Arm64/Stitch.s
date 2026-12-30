// ctx, phase, response, edge -> next action
// first edge, seek marked edge, link, close = 1..4. Zero starts/ends.
lasso_stitch:
  cbz x1, stitch_initial
  eor x4, x1, #1
  cbz x4, stitch_first
  eor x4, x1, #2
  cbz x4, stitch_marked
  eor x4, x1, #3
  cbz x4, stitch_link
stitch_close:
  sub x2, x2, #8
  str x2, [x0, #24]
stitch_done:
  mov x0, #0
  ret
stitch_initial:
  ldr x4, [x0, #8]
  ldr x5, [x0, #16]
  orr x4, x4, x5
  cbnz x4, stitch_seek
stitch_any:
  mov x0, #1
  ret
stitch_first:
  cbz x2, stitch_done
  str x2, [x0, #32]
  str x3, [x0, #40]
stitch_connect:
  mov x0, #3
  ret
stitch_link:
  ldr x4, [x0, #40]
  str x4, [x0]
  str x2, [x0, #24]
stitch_back:
  mov x0, #4
  ret
stitch_marked:
  cbz x3, stitch_miss
  ldr x4, [x3]
  str x4, [x0]
  str x2, [x0, #24]
  ldr x4, [x0, #8]
  ldr x6, [x3, #8]
  ldr x5, [x0, #16]
  ldr x7, [x3, #16]
  and x6, x6, x4
  and x7, x7, x5
  eor x4, x4, x6
  eor x5, x5, x7
  str x4, [x0, #8]
  str x5, [x0, #16]
  orr x4, x4, x5
  cbz x4, stitch_back
stitch_seek:
  mov x0, #2
  ret
stitch_miss:
  ldr x2, [x0, #24]
  ldr x4, [x0, #48]
  eor x4, x2, x4
  cbnz x4, stitch_close
  b stitch_done
