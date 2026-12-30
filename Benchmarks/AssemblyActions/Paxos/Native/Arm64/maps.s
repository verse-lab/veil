// uint64_t paxos_maps(const Slot *src, size_t count, const Msg *operation, Slot *dst)
paxos_maps:
  mov x8, #1
maps_loop:
  cbz x1, maps_done
  ldr x4, [x0]
  ldr x5, [x2]
  cbz x5, maps_reset
  ldr x6, [x2, #16]
  eor x6, x4, x6
  cbnz x6, maps_copy
  sub x6, x5, #4
  cbz x6, maps_vote
  sub x6, x5, #3
  cbnz x6, maps_copy
maps_promise:
  ldr x5, [x2, #8]
  b maps_old
maps_copy:
  ldr x5, [x0, #8]
maps_old:
  ldr x6, [x0, #16]
  ldr x7, [x0, #24]
  b maps_check
maps_reset:
  mov x5, #0
  mov x6, #0
  b maps_value
maps_vote:
  ldr x5, [x2, #8]
  mov x6, x5
maps_value:
  ldr x7, [x2, #32]
maps_check:
  sub x9, x5, x6
  orr x9, xzr, x9, lsr #63
  cbnz x9, maps_bad
  b maps_store
maps_bad:
  mov x8, #0
maps_store:
  str x4, [x3]
  str x5, [x3, #8]
  str x6, [x3, #16]
  str x7, [x3, #24]
  add x0, x0, #32
  add x3, x3, #32
  sub x1, x1, #1
  b maps_loop
maps_done:
  mov x0, x8
  ret
