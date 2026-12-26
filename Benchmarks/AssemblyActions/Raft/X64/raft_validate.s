raft_validate:
  movq 16(%rdi), %rdx
  addq $64, %rdi
  movq $0, %rcx
  movq $0, %r8
  movq $0, %r9
validate_loop:
  cmpq $0, %rsi
  jz validate_finish
  movq 8(%rdi), %rax
  cmpq $0, %rax
  jz validate_0
  subq $1, %rax
  jz validate_1
  subq $1, %rax
  jnz validate_excluded
validate_2:
  movq (%rdi), %rax
  cmpq $2, %rax
  jnz validate_next
  orq %r9, %rdx
  movq $1, %r9
  jmp validate_next
validate_1:
  movq (%rdi), %rax
  cmpq $2, %rax
  jnz validate_next
  orq %r8, %rdx
  movq $1, %r8
  jmp validate_next
validate_0:
  movq (%rdi), %rax
  cmpq $2, %rax
  jnz validate_next
  orq %rcx, %rdx
  movq $1, %rcx
validate_next:
  addq $64, %rdi
  subq $1, %rsi
  jmp validate_loop
validate_excluded:
  movq $2, %rdx
validate_finish:
  movq %rdx, %rax
  retq
