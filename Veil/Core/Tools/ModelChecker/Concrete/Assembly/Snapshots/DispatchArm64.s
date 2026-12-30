// The FIFO reaches us at lace_next. Save the live registers and link
// register, and reserve x28 for the runtime across calls.
  ldr x8, [x2]
  str x0, [x8]
  str x1, [x8, #8]
  str x2, [x8, #16]
  str x3, [x8, #24]
  str x4, [x8, #32]
  str x5, [x8, #40]
  str x6, [x8, #48]
  str x28, [x8, #56]
  str x30, [x8, #64]
  mov x28, x8
  ldr x8, [x28, #72]
  ldr x8, [x8, #16]
  ldr x1, [x8, x5]
  str x1, [x28, #112]
  ldr x0, [x28, #96]
  mov x2, x6
  ldr x3, [x28, #80]
  b model_next
model_done:
  mov x7, #0
  b model_restore
model_bad:
  mov x7, #1
  b model_restore
model_emit:
  ldr x0, [x28, #72]
  ldr x1, [x28, #80]
  bl intern_entry
  cbz x0, model_overflow
  mov x7, x0
  ldr x1, [x28, #72]
  ldr x1, [x1, #16]
  ldr x1, [x1, x7]
  ldr x2, [x28, #80]
  eor x3, x1, x2
  cbnz x3, model_restore
  ldr x4, [x1]
  add x4, x4, #24
  add x2, x2, x4
  str x2, [x28, #80]
  ldr x3, [x28, #88]
  sub x3, x3, x4
  str x3, [x28, #88]
model_restore:
  ldr x0, [x28]
  ldr x1, [x28, #8]
  ldr x2, [x28, #16]
  ldr x3, [x28, #24]
  ldr x4, [x28, #32]
  ldr x5, [x28, #40]
  ldr x6, [x28, #48]
  ldr x30, [x28, #64]
  ldr x28, [x28, #56]
  b lace_accept
model_overflow:
  mov x0, #1
  str x0, [x28, #104]
  ldr x30, [x28, #64]
  ldr x28, [x28, #56]
  mov x0, #0
  b lace_done
