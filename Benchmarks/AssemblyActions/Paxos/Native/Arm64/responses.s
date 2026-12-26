// Msg *paxos_responses(const Msg *in, size_t count, const Slot *slot, Msg *out, uint64_t phase)
paxos_responses:
response_loop:
  cbz x1, response_done
  ldr x5, [x0]
  eor x5, x5, x4
  cbnz x5, response_next
  ldr x6, [x0, #8]
  ldr x7, [x2, #8]
  sub x5, x4, #1
  cbnz x5, response_vote
  sub x5, x7, x6
  orr x5, xzr, x5, lsr #63
  cbnz x5, response_promise
  b response_next
response_promise:
  ldr x7, [x2, #16]
  ldr x8, [x2, #24]
  b response_emit
response_vote:
  sub x5, x6, x7
  orr x5, xzr, x5, lsr #63
  cbnz x5, response_next
  mov x7, #0
  ldr x8, [x0, #32]
response_emit:
  ldr x5, [x2]
  add x9, x4, #2
  str x9, [x3]
  str x6, [x3, #8]
  str x5, [x3, #16]
  str x7, [x3, #24]
  str x8, [x3, #32]
  add x3, x3, #40
response_next:
  add x0, x0, #40
  sub x1, x1, #1
  b response_loop
response_done:
  mov x0, x3
  ret
