raft_replicate:
  eor x6, x0, #2
  cbnz x6, vote_disabled
  ldr x6, [x1, #8]
  eor x6, x6, x2
  cbz x6, vote_disabled
  ldr x6, [x1, #24]
  mov x7, x5
  cbz x7, rep_check
  sub x7, x7, #1
rep_check:
  sub x9, x6, x7
  orr x9, xzr, x9, lsr #63
  cbnz x9, rep_error
  sub x9, x6, x5
  orr x9, xzr, x9, lsr #63
  cbnz x9, rep_clip
  mov x6, x5
rep_clip:
  ldr x8, [x1, #32]
  sub x9, x6, x8
  orr x9, xzr, x9, lsr #63
  cbnz x9, rep_write
  mov x6, x8
  b rep_write
rep_error:
  mov x0, #3
  ret
rep_write:
  str x2, [x1]
  str x7, [x1, #24]
  str x6, [x1, #32]
