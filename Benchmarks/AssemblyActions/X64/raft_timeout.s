raft_timeout:
  cmpq $2, %rdi
  jz timeout_disabled
  cmpq $2, %rsi
  jz timeout_disabled
  movq %rsi, %rax
  addq $1, %rax
  ret
timeout_disabled:
  movq $0, %rax
  ret
