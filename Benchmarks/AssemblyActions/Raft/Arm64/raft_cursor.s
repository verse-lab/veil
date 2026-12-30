raft_cursor:
  sub x4, x0, #2
  cbz x4, cursor_both
  sub x4, x0, #3
  cbnz x4, cursor_outer
cursor_both:
  add x2, x2, #1
  sub x4, x2, x3
  cbnz x4, cursor_pack
cursor_outer:
  mov x2, #0
  add x1, x1, #1
  sub x4, x1, x3
  cbnz x4, cursor_pack
  mov x1, #0
  add x0, x0, #1
cursor_pack:
  add x0, x0, x1, lsl #3
  mov x1, x2
  ret
