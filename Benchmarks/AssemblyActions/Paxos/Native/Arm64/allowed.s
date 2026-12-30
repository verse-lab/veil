// uint64_t paxos_allowed(const Query *q)
// x4 and x5 are the maximum prior ballots overall and with this value.
paxos_allowed:
  ldr x1, [x0, #16]
  ldr x8, [x0, #24]
  mov x4, #0
  mov x5, #0
member_loop:
  cbz x8, tally
  ldr x3, [x1, #16]
  ldr x6, [x1, #8]
  cbz x6, member_done
  ldr x2, [x0]
reply_loop:
  ldr x6, [x0, #8]
  eor x6, x2, x6
  cbz x6, member_done
  ldr x6, [x2]
  sub x6, x6, #3
  cbnz x6, reply_next
  ldr x6, [x2, #8]
  ldr x7, [x0, #32]
  eor x6, x6, x7
  cbnz x6, reply_next
  ldr x6, [x2, #16]
  ldr x7, [x1]
  eor x6, x6, x7
  cbnz x6, reply_next
reply_accept:
  mov x3, #0
  ldr x6, [x2, #24]
  sub x7, x6, x4
  orr x7, xzr, x7, lsr #63
  cbnz x7, test_value
  mov x4, x6
test_value:
  ldr x6, [x2, #32]
  ldr x7, [x0, #40]
  eor x6, x6, x7
  cbnz x6, reply_next
  ldr x6, [x2, #24]
  sub x7, x6, x5
  orr x7, xzr, x7, lsr #63
  cbnz x7, reply_next
  mov x5, x6
reply_next:
  add x2, x2, #40
  b reply_loop
member_done:
  cbnz x3, deny
  add x1, x1, #24
  sub x8, x8, #1
  b member_loop
tally:
  cbz x4, allow
  eor x6, x4, x5
  cbnz x6, deny
  ldr x6, [x0, #32]
  sub x6, x4, x6
  orr x6, xzr, x6, lsr #63
  cbnz x6, allow
deny:
  mov x0, #0
  ret
allow:
  mov x0, #1
  ret
