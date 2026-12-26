# (first live slot, length, empty buckets, mask, root buffer, batch)
lasso_capture:
caps_insert:
  cmpq $0, %rsi
  jz caps_begin
  movq (%rdi), %rax
  movq 16(%rax), %r10
  andq %rcx, %r10
  movq (%rdx,%r10,8), %r11
  movq %r11, 24(%rax)
  movq %rax, (%rdx,%r10,8)
  addq $24, %rdi
  subq $1, %rsi
  jmp caps_insert
caps_begin:
  movq %r8, 24(%r9)
  addq $1, %rcx
caps_next:
  cmpq $0, %rcx
  jz caps_done
  movq (%rdx), %rax
  movq %rsi, (%rdx)
  addq $8, %rdx
  subq $1, %rcx
caps_chain:
  cmpq $0, %rax
  jz caps_next
  movq 24(%rax), %r10
  movq %rsi, 24(%rax)
  movq %rax, (%r8)
  addq $8, %r8
  movq %r10, %rax
  jmp caps_chain
caps_done:
  movq %r8, 32(%r9)
  ret
