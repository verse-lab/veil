raft_validate:
  ldr x2, [x0, #16]
  add x0, x0, #64
  mov x3, #0
  mov x4, #0
  mov x5, #0
validate_loop:
  cbz x1, validate_finish
  ldr x8, [x0, #8]
  cbz x8, validate_0
  sub x8, x8, #1
  cbz x8, validate_1
  sub x8, x8, #1
  cbnz x8, validate_excluded
validate_2:
  ldr x8, [x0]
  eor x8, x8, #2
  cbnz x8, validate_next
  orr x2, x2, x5
  mov x5, #1
  b validate_next
validate_1:
  ldr x8, [x0]
  eor x8, x8, #2
  cbnz x8, validate_next
  orr x2, x2, x4
  mov x4, #1
  b validate_next
validate_0:
  ldr x8, [x0]
  eor x8, x8, #2
  cbnz x8, validate_next
  orr x2, x2, x3
  mov x3, #1
validate_next:
  add x0, x0, #64
  sub x1, x1, #1
  b validate_loop
validate_excluded:
  mov x2, #2
validate_finish:
  mov x0, x2
  ret
