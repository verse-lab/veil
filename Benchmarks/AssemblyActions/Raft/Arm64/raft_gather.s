raft_gather:
  add x3, x2, #24
  mov x6, #0
gather_parts:
  cbz x1, gather_done
  ldr x4, [x0]
  ldr x5, [x0, #8]
gather_words:
  cbz x5, gather_next
  ldr x7, [x4]
  str x7, [x3]
  add x4, x4, #8
  add x3, x3, #8
  add x6, x6, #8
  sub x5, x5, #1
  b gather_words
gather_next:
  add x0, x0, #16
  sub x1, x1, #1
  b gather_parts
gather_done:
  str x6, [x2]
  ret
