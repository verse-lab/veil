paxos_prepare:
  add x2, x0, x1, lsl #3
  ldr x2, [x2]
  cbnz x2, prepare_disabled
  cbz x1, prepare_disabled
  mov x0, #1
  ret
prepare_disabled:
  mov x0, #0
  ret
