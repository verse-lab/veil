// Row *paxos_expand(const Model *model, Row *out)
paxos_expand:
  sub sp, sp, #48
  str x19, [sp]
  str x20, [sp, #8]
  str x21, [sp, #16]
  str x22, [sp, #24]
  str x23, [sp, #32]
  str x24, [sp, #40]
  mov x19, x0
  mov x20, x1
  ldr x21, [x19, #32]
labels:
  cbz x21, expand_done
  ldr x4, [x21, #16]
  sub x5, x4, #2
  cbz x5, propose
  sub x5, x4, #1
  cbz x5, prepare
respond:
  sub x4, x4, #2
  ldr x0, [x19]
  ldr x1, [x19, #16]
  ldr x2, [x21, #8]
  mov x3, x20
  b response_loop
response_end:
  mov x20, x3
  b label_next
prepare:
  mov x4, #0
  mov x2, #1
  b attempt
propose:
  ldr x22, [x19, #40]
values:
  cbz x22, label_next
  ldr x23, [x19, #48]
quorums:
  cbz x23, value_next
  ldr x24, [x19, #56]
selections:
  cbz x24, quorum_next
  mov x0, x19
  b paxos_allowed
allow_expand:
  ldr x4, [x22, #8]
  mov x2, #2
attempt:
  ldr x0, [x19]
  ldr x1, [x19, #16]
  ldr x3, [x21, #8]
  mov x5, x20
  b paxos_request
request_end:
  mov x20, x5
  sub x6, x2, #1
  cbz x6, label_next
selection_next:
  ldr x24, [x24]
  b selections
quorum_next:
  ldr x23, [x23]
  b quorums
value_next:
  ldr x22, [x22]
  b values
label_next:
  ldr x21, [x21]
  b labels
expand_done:
  mov x0, x20
  ldr x19, [sp]
  ldr x20, [sp, #8]
  ldr x21, [sp, #16]
  ldr x22, [sp, #24]
  ldr x23, [sp, #32]
  ldr x24, [sp, #40]
  add sp, sp, #48
  ret
