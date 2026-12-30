// Msg *paxos_insert(const Msg *src, size_t count, const Msg *op, Msg *dst)
paxos_insert:
  mov x4, #1
insert_loop:
  cbz x1, insert_end
  cbz x4, insert_equal
insert_tag:
  ldr x6, [x2]
  ldr x7, [x0]
  sub x8, x6, #1
  and x8, x8, #1
  add x8, x8, x8
  add x6, x6, x8
  sub x8, x7, #1
  and x8, x8, #1
  add x8, x8, x8
  add x7, x7, x8
  sub x8, x6, x7
  cbz x8, insert_acc
  orr x8, xzr, x8, lsr #63
  cbnz x8, insert_new
  b insert_copy
insert_acc:
  ldr x6, [x2, #16]
  ldr x7, [x0, #16]
  sub x8, x6, x7
  cbz x8, insert_bal
  orr x8, xzr, x8, lsr #63
  cbnz x8, insert_new
  b insert_copy
insert_bal:
  ldr x6, [x2, #8]
  ldr x7, [x0, #8]
  sub x8, x6, x7
  cbz x8, insert_prior
  orr x8, xzr, x8, lsr #63
  cbnz x8, insert_new
  b insert_copy
insert_prior:
  ldr x6, [x2, #24]
  ldr x7, [x0, #24]
  sub x8, x6, x7
  cbz x8, insert_value
  orr x8, xzr, x8, lsr #63
  cbnz x8, insert_new
  b insert_copy
insert_value:
  ldr x6, [x2, #32]
  ldr x7, [x0, #32]
  sub x8, x6, x7
  cbz x8, insert_equal
  orr x8, xzr, x8, lsr #63
  cbnz x8, insert_new
  b insert_copy
insert_end:
  cbz x4, insert_done
insert_new:
  mov x4, #0
  mov x5, x2
  b insert_store
insert_equal:
  mov x4, #0
insert_copy:
  mov x5, x0
  add x0, x0, #40
  sub x1, x1, #1
insert_store:
  ldr x6, [x5]
  str x6, [x3]
  ldr x6, [x5, #8]
  str x6, [x3, #8]
  ldr x6, [x5, #16]
  str x6, [x3, #16]
  ldr x6, [x5, #24]
  str x6, [x3, #24]
  ldr x6, [x5, #32]
  str x6, [x3, #32]
  add x3, x3, #40
  b insert_loop
insert_done:
  mov x0, x3
  ret
