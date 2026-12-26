// (first live slot, length, empty buckets, mask, root buffer, batch)
lasso_capture:
caps_insert:
  cbz x1, caps_begin
  ldr x6, [x0]
  ldr x7, [x6, #16]
  and x7, x7, x3
  add x7, x2, x7, lsl #3
  ldr x8, [x7]
  str x8, [x6, #24]
  str x6, [x7]
  add x0, x0, #24
  sub x1, x1, #1
  b caps_insert
caps_begin:
  str x4, [x5, #24]
  add x3, x3, #1
caps_next:
  cbz x3, caps_done
  ldr x6, [x2]
  str x1, [x2]
  add x2, x2, #8
  sub x3, x3, #1
caps_chain:
  cbz x6, caps_next
  ldr x7, [x6, #24]
  str x1, [x6, #24]
  str x6, [x4]
  add x4, x4, #8
  mov x6, x7
  b caps_chain
caps_done:
  str x4, [x5, #32]
  ret
