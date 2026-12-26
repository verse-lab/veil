# src, n, tail, parent, domain, visited -> next free queue cell
# A null parent means ordered seeds, including repeated initial states.
lasso_enqueue:
  movq $0, %rax
enqueue_loop:
  cmpq $0, %rsi
  jz enqueue_done
  movq (%rdi), %r10
  movq 8(%r10), %r11
  cmpq %r8, %r11
  jnz enqueue_skip
  cmpq $0, %rcx
  jz enqueue_keep
  movq (%r10), %r11
  cmpq %r9, %r11
  jz enqueue_skip
enqueue_keep:
  movq %r9, (%r10)
  movq %r10, (%rdx)
  movq %rcx, 8(%rdx)
  addq $16, %rdx
enqueue_skip:
  addq $24, %rdi
  subq $1, %rsi
  jmp enqueue_loop
enqueue_done:
  cmpq $0, %rax
  jne bfs_after
  movq %rdx, %rax
  ret
