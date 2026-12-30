raft_init:
  addq $1, %rsi
  movq $1, %rdx
init_loop:
  cmpq $0, %rsi
  jz init_finish
  movq $0, (%rdi)
  movq %rdx, 8(%rdi)
  movq $0, 16(%rdi)
  movq $0, 24(%rdi)
  movq $0, 32(%rdi)
  movq $0, 40(%rdi)
  movq $0, 48(%rdi)
  movq $0, 56(%rdi)
  addq $64, %rdi
  subq $1, %rsi
  jmp init_loop
init_finish:
  ret
