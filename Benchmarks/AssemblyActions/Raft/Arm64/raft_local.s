raft_local:
  add x1, x1, x2, lsl #6
  cbz x3, restart
  ldr x4, [x1]
  eor x4, x4, #2
  cbz x4, disabled
  ldr x4, [x1, #8]
  add x4, x4, #1
  str x4, [x1, #8]
  str xzr, [x1, #16]
  b reset
restart:
  str xzr, [x1, #48]
  str xzr, [x1, #56]
reset:
  str x3, [x1]
  str xzr, [x1, #24]
  str xzr, [x1, #32]
  str xzr, [x1, #40]
  mov x4, #1
  str x4, [x0]
  mov x0, #1
  ret
disabled:
  mov x0, #0
  ret
