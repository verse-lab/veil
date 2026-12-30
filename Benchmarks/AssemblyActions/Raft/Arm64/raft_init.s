raft_init:
  add x1, x1, #1
  mov x2, #1
init_loop:
  cbz x1, init_finish
  str xzr, [x0]
  str x2, [x0, #8]
  str xzr, [x0, #16]
  str xzr, [x0, #24]
  str xzr, [x0, #32]
  str xzr, [x0, #40]
  str xzr, [x0, #48]
  str xzr, [x0, #56]
  add x0, x0, #64
  sub x1, x1, #1
  b init_loop
init_finish:
  ret
