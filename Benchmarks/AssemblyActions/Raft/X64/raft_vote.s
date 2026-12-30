raft_vote:
  cmpq $1, %rdi
  jnz vote_disabled
  movq %rdx, (%rsi)
