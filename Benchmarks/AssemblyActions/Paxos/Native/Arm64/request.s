// Msg *paxos_request(const Msg *in, size_t count, uint64_t tag,
//                    uint64_t ballot, uint64_t value, Msg *out)
paxos_request:
  cbz x3, request_done
request_loop:
  cbz x1, request_send
  ldr x6, [x0]
  eor x6, x6, x2
  cbnz x6, request_next
  ldr x6, [x0, #8]
  eor x6, x6, x3
  cbz x6, request_done
request_next:
  add x0, x0, #40
  sub x1, x1, #1
  b request_loop
request_send:
  str x2, [x5]
  str x3, [x5, #8]
  str xzr, [x5, #16]
  str xzr, [x5, #24]
  str x4, [x5, #32]
  add x5, x5, #40
request_done:
  mov x0, x5
  ret
