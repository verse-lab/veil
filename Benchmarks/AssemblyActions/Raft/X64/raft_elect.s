raft_elect:
  movq (%rdi), %rax
  cmpq $1, %rax
  jnz elect_disabled
  movq 16(%rdi), %rax
  shrq $1, %rsi
  cmpq %rax, %rsi
  js elect_success
elect_disabled:
  movq $0, %rax
  ret
elect_success:
  movq 24(%rdi), %rax
  addq $1, %rax
  movq %rax, 16(%rdi)
  movq $0, 24(%rdi)
  movq $2, (%rdi)
  movq $1, %rax
  ret
