// x0 = table, x1 = candidate, x2 = byte length
// x3 = hash, then bucket address, x4 = chain cursor, x5 = byte index
lace_intern:
  ldr x2, [x1]
  mov x3, x2
  mov x5, #0
intern_hash:
  eor x6, x5, x2
  cbz x6, intern_bucket
  add x6, x1, #24
  ldr x8, [x6, x5]
  add x3, x3, x3, lsl #5
  eor x3, x3, x8
  eor x3, x3, x3, lsr #7
  add x5, x5, #8
  b intern_hash
intern_bucket:
  ldr x6, [x0, #8]
  and x3, x3, x6
  ldr x6, [x0]
  add x3, x3, x6
  ldr x4, [x3]
intern_probe:
  cbz x4, intern_absent
  ldr x8, [x4]
  eor x8, x8, x2
  cbnz x8, intern_next
  mov x5, #0
intern_compare:
  eor x6, x5, x2
  cbz x6, intern_known
  add x6, x1, #24
  ldr x6, [x6, x5]
  add x7, x4, #24
  ldr x7, [x7, x5]
  eor x6, x6, x7
  cbnz x6, intern_next
  add x5, x5, #8
  b intern_compare
intern_next:
  ldr x4, [x4, #8]
  b intern_probe
intern_known:
  ldr x0, [x4, #16]
  ret
intern_absent:
  ldr x8, [x0, #24]
  ldr x6, [x0, #32]
  eor x6, x8, x6
  cbz x6, intern_full
  ldr x4, [x3]
  ldr x5, [x0, #16]
  str x4, [x1, #8]
  str x8, [x1, #16]
  str x1, [x3]
  str x1, [x5, x8]
  add x6, x8, #8
  str x6, [x0, #24]
  mov x0, x8
  ret
intern_full:
  mov x0, #0
  ret
