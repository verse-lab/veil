vote_loop:
  cbz x4, vote_absent
  ldr x5, [x1]
  ldr x6, [x3]
  eor x5, x5, x6
  ldr x6, [x1, #8]
  ldr x7, [x3, #8]
  eor x6, x6, x7
  orr x5, x5, x6
  ldr x6, [x1, #16]
  ldr x7, [x3, #16]
  eor x6, x6, x7
  orr x5, x5, x6
  ldr x6, [x1, #24]
  ldr x7, [x3, #24]
  eor x6, x6, x7
  orr x5, x5, x6
  ldr x6, [x1, #32]
  ldr x7, [x3, #32]
  eor x6, x6, x7
  orr x5, x5, x6
  cbz x5, vote_present
  add x3, x3, #40
  sub x4, x4, #1
  b vote_loop
vote_present:
  mov x0, #2
  ret
vote_absent:
  mov x0, #1
  ret
vote_disabled:
  mov x0, #0
  ret
