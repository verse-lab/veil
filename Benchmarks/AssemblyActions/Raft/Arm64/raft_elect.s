raft_elect:
  ldr x2, [x0]
  eor x2, x2, #1
  cbnz x2, elect_disabled
  ldr x2, [x0, #16]
  orr x1, xzr, x1, lsr #1
  sub x3, x1, x2
  orr x3, xzr, x3, lsr #63
  cbnz x3, elect_success
elect_disabled:
  mov x0, #0
  ret
elect_success:
  ldr x2, [x0, #24]
  add x2, x2, #1
  str x2, [x0, #16]
  str xzr, [x0, #24]
  mov x2, #2
  str x2, [x0]
  mov x0, #1
  ret
