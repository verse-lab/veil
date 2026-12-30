raft_replicate:
  cmpq $2, %rdi
  jnz vote_disabled
  movq 8(%rsi), %r10
  cmpq %rdx, %r10
  jz vote_disabled
  movq 24(%rsi), %r10
  movq %r9, %r11
  cmpq $0, %r11
  jz rep_check
  subq $1, %r11
rep_check:
  cmpq %r11, %r10
  js rep_error
  cmpq %r9, %r10
  js rep_clip
  movq %r9, %r10
rep_clip:
  movq 32(%rsi), %rax
  cmpq %rax, %r10
  js rep_write
  movq %rax, %r10
  jmp rep_write
rep_error:
  movq $3, %rax
  ret
rep_write:
  movq %rdx, (%rsi)
  movq %r11, 24(%rsi)
  movq %r10, 32(%rsi)
