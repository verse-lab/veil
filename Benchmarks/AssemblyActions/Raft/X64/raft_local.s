raft_local:
  shlq $6, %rdx
  addq %rdx, %rsi
  cmpq $0, %rcx
  jz restart
  movq (%rsi), %r8
  cmpq $2, %r8
  jz disabled
  movq 8(%rsi), %r8
  addq $1, %r8
  movq %r8, 8(%rsi)
  movq $0, 16(%rsi)
  jmp reset
restart:
  movq $0, 48(%rsi)
  movq $0, 56(%rsi)
reset:
  movq %rcx, (%rsi)
  movq $0, 24(%rsi)
  movq $0, 32(%rsi)
  movq $0, 40(%rsi)
  movq $1, (%rdi)
  movq $1, %rax
  ret
disabled:
  movq $0, %rax
  ret
