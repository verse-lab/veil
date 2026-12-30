// x0 = context, x1 = parent snapshot, x2 = index, x3 = candidate
// x28 = private runtime. Index and parent are also saved by the wrapper.
model_next:
  ldr x8, [x0, #88]
  eor x8, x8, x1
  cbz x8, paxos_cached
  ldr x2, [x1, #24]
  str x2, [x0, #16]
  ldr x4, [x1]
  add x4, x4, x1
  add x4, x4, #24
  str x4, [x0, #8]
  add x1, x1, #32
  ldr x4, [x0, #96]
  add x4, x4, x1
  str x4, [x0]
  ldr x2, [x0, #104]
  ldr x3, [x0, #64]
  ldr x4, [x0, #24]
  mov x0, x1
  mov x1, x4
  bl maps_entry
  cbz x0, model_bad
  ldr x0, [x28, #96]
  bl consistent_entry
  cbz x0, model_bad
  ldr x0, [x28, #96]
  ldr x1, [x0, #72]
  bl expand_entry
  ldr x4, [x28, #96]
  str x0, [x4, #80]
  ldr x1, [x28, #112]
  str x1, [x4, #88]
  mov x0, x4
paxos_cached:
  ldr x2, [x28, #48]
  add x8, x2, x2, lsl #2
  ldr x2, [x0, #72]
  add x2, x2, x8, lsl #3
  ldr x8, [x0, #80]
  sub x8, x8, x2
  cbz x8, model_done
  orr x8, xzr, x8, lsr #63
  cbnz x8, model_done
  str x2, [x0, #112]
  ldr x8, [x1]
  add x8, x8, #64
  ldr x4, [x28, #88]
  sub x4, x4, x8
  orr x4, xzr, x4, lsr #63
  cbnz x4, model_overflow
  ldr x3, [x28, #80]
  add x3, x3, #32
  ldr x4, [x0, #24]
  add x0, x1, #32
  mov x1, x4
  bl maps_entry
  ldr x0, [x28, #96]
  ldr x3, [x28, #80]
  add x3, x3, #32
  ldr x8, [x0, #96]
  add x3, x3, x8
  ldr x2, [x0, #112]
  ldr x1, [x0, #16]
  ldr x0, [x0]
  bl insert_entry
  ldr x3, [x28, #80]
  sub x0, x0, x3
  sub x0, x0, #24
  str x0, [x3]
  ldr x4, [x28, #112]
  ldr x1, [x4, #24]
  ldr x2, [x4]
  eor x8, x0, x2
  cbz x8, paxos_record
  add x1, x1, #1
paxos_record:
  str x1, [x3, #24]
  b model_emit
