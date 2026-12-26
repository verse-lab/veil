paxos_prepare:
  movq (%rdi,%rsi,8), %rax
  cmpq $0, %rax
  jnz prepare_disabled
  cmpq $0, %rsi
  jz prepare_disabled
  movq $1, %rax
  ret
prepare_disabled:
  movq $0, %rax
  ret
