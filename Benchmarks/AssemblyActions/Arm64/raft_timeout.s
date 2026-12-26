raft_timeout:
  eor x2, x0, #2
  cbz x2, timeout_disabled
  eor x2, x1, #2
  cbz x2, timeout_disabled
  add x0, x1, #1
  ret
timeout_disabled:
  mov x0, #0
  ret
