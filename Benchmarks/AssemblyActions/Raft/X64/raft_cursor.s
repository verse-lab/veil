raft_cursor:
  cmpq $2, %rdi
  jz cursor_both
  cmpq $3, %rdi
  jnz cursor_outer
cursor_both:
  addq $1, %rdx
  cmpq %rcx, %rdx
  jnz cursor_pack
cursor_outer:
  movq $0, %rdx
  addq $1, %rsi
  cmpq %rcx, %rsi
  jnz cursor_pack
  movq $0, %rsi
  addq $1, %rdi
cursor_pack:
  movq %rsi, %rax
  shlq $3, %rax
  addq %rdi, %rax
  ret
