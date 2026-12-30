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
// Check the ballot once before enumerating proposal choices.
  ldr x3, [x21, #8]
  cbz x3, label_next
  ldr x0, [x19]
  ldr x1, [x19, #16]
fresh_loop:
  cbz x1, coverage
  ldr x6, [x0]
  sub x6, x6, #2
  cbnz x6, fresh_next
  ldr x6, [x0, #8]
  eor x6, x6, x3
  cbz x6, label_next
fresh_next:
  add x0, x0, #40
  sub x1, x1, #1
  b fresh_loop
coverage:
  ldr x24, [x19, #56]
  cbz x24, label_next
  ldr x23, [x19, #48]
coverage_quorum:
  cbz x23, label_next
  b cover
coverage_next:
  ldr x23, [x23]
  b coverage_quorum
viable:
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

// Check the required members of this quorum against Phase 1b replies.
// The selection supplies the ordered acceptor keys, ignoring its bits.
cover:
  ldr x0, [x23, #8]
  ldr x1, [x24, #8]
  ldr x8, [x19, #24]
  ldr x3, [x21, #8]
  ldr x5, [x19, #8]
cover_member:
  cbz x8, viable
  ldr x6, [x0, #8]
  cbz x6, cover_advance
  ldr x4, [x1]
  ldr x2, [x19]
cover_reply:
  eor x6, x2, x5
  cbz x6, coverage_next
  ldr x6, [x2]
  sub x6, x6, #3
  cbnz x6, cover_more
  ldr x6, [x2, #8]
  eor x6, x6, x3
  cbnz x6, cover_more
  ldr x6, [x2, #16]
  eor x6, x6, x4
  cbz x6, cover_advance
cover_more:
  add x2, x2, #40
  b cover_reply
cover_advance:
  add x0, x0, #16
  add x1, x1, #16
  sub x8, x8, #1
  b cover_member
