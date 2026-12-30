raft_history:
  b history_scan
history_scan:
  cbz x3, history_insert
  ldr x8, [x2]
  ldr x5, [x2, #8]
  mov x4, #0
history_compare:
  eor x9, x4, x1
  cbz x9, history_end
history_right:
  eor x9, x4, x5
  cbz x9, history_next
history_word:
  add x9, x0, x4, lsl #3
  ldr x9, [x9]
  add x10, x8, x4, lsl #3
  ldr x10, [x10]
  sub x9, x9, x10
  orr x10, xzr, x9, lsr #63
  cbnz x10, history_insert
  cbnz x9, history_next
  add x4, x4, #1
  b history_compare
history_end:
  eor x9, x4, x5
  cbnz x9, history_insert
  mov x0, #0
  b history_finish
history_next:
  add x2, x2, #16
  sub x3, x3, #1
  b history_scan
history_insert:
  mov x0, #1
history_finish:
  mov x1, x3
  ret
