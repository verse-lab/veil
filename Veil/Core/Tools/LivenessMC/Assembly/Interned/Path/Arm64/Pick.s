// The first edge meeting a remaining mark wins. Return the length of
// the suffix starting at that edge, or zero when no such edge exists.
lasso_pick:
pick_loop:
  cbz x1, pick_done
  ldr x4, [x0, #8]
  ldr x5, [x0, #16]
  and x4, x4, x2
  and x5, x5, x3
  orr x4, x4, x5
  cbnz x4, pick_done
  add x0, x0, #24
  sub x1, x1, #1
  b pick_loop
pick_done:
  mov x2, x0
  mov x0, x1
  mov x1, x2
  ret
