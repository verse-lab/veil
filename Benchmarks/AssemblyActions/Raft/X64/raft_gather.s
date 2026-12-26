raft_gather:
  movq %rdx, %rcx
  addq $24, %rcx
  movq $0, %rax
gather_parts:
  cmpq $0, %rsi
  jz gather_done
  movq (%rdi), %r8
  movq 8(%rdi), %r9
gather_words:
  cmpq $0, %r9
  jz gather_next
  movq (%r8), %r10
  movq %r10, (%rcx)
  addq $8, %r8
  addq $8, %rcx
  addq $8, %rax
  subq $1, %r9
  jmp gather_words
gather_next:
  addq $16, %rdi
  subq $1, %rsi
  jmp gather_parts
gather_done:
  movq %rax, (%rdx)
  ret
