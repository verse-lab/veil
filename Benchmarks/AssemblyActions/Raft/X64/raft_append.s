raft_append:
  cmpq $2, %rdx
  jnz append_disabled
  cmpq %r9, %r8
  js append_entry
append_disabled:
  movq $0, %rax
  ret
append_entry:
  shlq $4, %rsi
  addq %rsi, %rdi
  movq %rcx, (%rdi)
  movq %r8, 8(%rdi)
  movq %r8, %rax
  addq $1, %rax
  ret
