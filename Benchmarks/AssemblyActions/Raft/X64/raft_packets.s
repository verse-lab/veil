raft_packets:
packets_loop:
  cmpq $0, %rsi
  jz packets_done
  movq 8(%rdi), %r8
  cmpq $0, %rcx
  jz packets_drop
  cmpq $1, %r8
  jnz packets_next
  movq $2, %r8
  jmp packets_emit
packets_drop:
  cmpq $0, %r8
  jz packets_next
  subq $1, %r8
packets_emit:
  movq (%rdi), %r9
  movq %r9, (%rdx)
  movq %r8, 8(%rdx)
  addq $16, %rdx
packets_next:
  addq $16, %rdi
  subq $1, %rsi
  jmp packets_loop
packets_done:
  movq %rdx, %rax
  ret
