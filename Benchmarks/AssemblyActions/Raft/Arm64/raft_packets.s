raft_packets:
packets_loop:
  cbz x1, packets_done
  ldr x4, [x0, #8]
  cbz x3, packets_drop
  eor x5, x4, #1
  cbnz x5, packets_next
  mov x4, #2
  b packets_emit
packets_drop:
  cbz x4, packets_next
  sub x4, x4, #1
packets_emit:
  ldr x5, [x0]
  str x5, [x2]
  str x4, [x2, #8]
  add x2, x2, #16
packets_next:
  add x0, x0, #16
  sub x1, x1, #1
  b packets_loop
packets_done:
  mov x0, x2
  ret
