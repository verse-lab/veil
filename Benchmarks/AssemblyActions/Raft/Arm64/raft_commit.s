raft_commit:
  ldr x8, [x0]
  eor x8, x8, #2
  cbnz x8, commit_disabled
  ldr x1, [x0, #56]
commit_search:
  cbz x1, commit_keep
  ldr x3, [x0, #32]
  ldr x4, [x0, #40]
  mov x5, #2
commit_vote:
  cbz x4, commit_tally
  ldr x8, [x3]
  sub x8, x8, x1
  orr x8, xzr, x8, lsr #63
  cbnz x8, commit_next
  add x5, x5, #2
commit_next:
  add x3, x3, #8
  sub x4, x4, #1
  b commit_vote
commit_tally:
  sub x2, x2, #16
  ldr x8, [x0, #24]
  sub x8, x8, x5
  orr x8, xzr, x8, lsr #63
  cbnz x8, commit_term
  sub x1, x1, #1
  b commit_search
commit_term:
  ldr x8, [x2]
  ldr x3, [x0, #8]
  eor x8, x8, x3
  cbz x8, commit_finish
commit_keep:
  ldr x1, [x0, #16]
commit_finish:
  ldr x4, [x0, #72]
  sub x8, x1, #2
  orr x8, xzr, x8, lsr #63
  cbnz x8, commit_empty
  ldr x8, [x0, #56]
  sub x8, x8, x1
  orr x8, xzr, x8, lsr #63
  cbnz x8, commit_error
  sub x8, x1, x4
  orr x8, xzr, x8, lsr #63
  cbnz x8, commit_changed
  ldr x3, [x0, #48]
  ldr x2, [x0, #64]
commit_compare:
  cbz x4, commit_valid
  ldr x8, [x3]
  ldr x5, [x2]
  eor x8, x8, x5
  ldr x6, [x3, #8]
  ldr x5, [x2, #8]
  eor x6, x6, x5
  orr x8, x8, x6
  cbnz x8, commit_changed
  add x3, x3, #16
  add x2, x2, #16
  sub x4, x4, #1
  b commit_compare
commit_empty:
  cbnz x4, commit_changed
commit_valid:
  mov x0, #1
  b commit_return
commit_changed:
  mov x0, #2
  b commit_return
commit_error:
  mov x0, #3
  b commit_return
commit_disabled:
  mov x0, #0
  mov x1, #0
commit_return:
  ret
