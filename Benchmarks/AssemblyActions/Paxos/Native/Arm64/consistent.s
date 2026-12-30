// Word paxos_consistent(const Model *model)
// x2 = candidate vote, x3 = chosen value (0 denotes none)
// x4 = quorum, x5 = member entry, x6 = members left, x7 = vote scan
paxos_consistent:
  ldr x2, [x0]
  mov x3, #0
check_vote:
  ldr x8, [x0, #8]
  eor x8, x2, x8
  cbz x8, votes_good
  ldr x8, [x2]
  sub x8, x8, #4
  cbnz x8, next_vote
  ldr x8, [x2, #32]
  eor x8, x8, x3
  cbz x8, next_vote
  ldr x4, [x0, #48]
check_quorum:
  cbz x4, next_vote
  ldr x5, [x4, #8]
  ldr x6, [x0, #24]
check_entry:
  cbz x6, quorum_found
  ldr x8, [x5, #8]
  cbz x8, next_entry
  ldr x7, [x0]
find_vote:
  ldr x8, [x0, #8]
  eor x8, x7, x8
  cbz x8, next_quorum
  ldr x8, [x7]
  sub x8, x8, #4
  cbnz x8, find_next
  ldr x8, [x7, #16]
  ldr x1, [x5]
  eor x8, x8, x1
  cbnz x8, find_next
  ldr x8, [x7, #8]
  ldr x1, [x2, #8]
  eor x8, x8, x1
  cbnz x8, find_next
  ldr x8, [x7, #32]
  ldr x1, [x2, #32]
  eor x8, x8, x1
  cbz x8, next_entry
find_next:
  add x7, x7, #40
  b find_vote
next_entry:
  add x5, x5, #16
  sub x6, x6, #1
  b check_entry
next_quorum:
  ldr x4, [x4]
  b check_quorum
quorum_found:
  cbnz x3, votes_bad
  ldr x3, [x2, #32]
next_vote:
  add x2, x2, #40
  b check_vote
votes_bad:
  mov x0, #0
  ret
votes_good:
  mov x0, #1
  ret
