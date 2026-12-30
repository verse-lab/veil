raft_append:
  eor x6, x2, #2
  cbnz x6, append_disabled
  sub x6, x4, x5
  orr x6, xzr, x6, lsr #63
  cbnz x6, append_entry
append_disabled:
  mov x0, #0
  ret
append_entry:
  add x6, x0, x1, lsl #4
  str x3, [x6]
  str x4, [x6, #8]
  add x0, x4, #1
  ret
