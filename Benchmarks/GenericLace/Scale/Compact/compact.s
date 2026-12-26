# Experimental x86-64 FIFO. The caller must enforce the bounds in README.md.
# Roots and provider keys remain 64-bit byte offsets. Queue entries store
# half of each key, which indexes the four-byte markers directly in bytes.
lace:
  movq %rcx, %r9
  movq %r8, %r10
  movq %rsi, %rcx
  movq $2, %r8
lace_seed:
  cmpq $0, %r10
  jz lace_loop
  movq (%r9), %rax
  shrq $1, %rax
  cmpl $0, (%rdx,%rax)
  jnz lace_advance
  movl %r10d, (%rdx,%rax)
  subq $4, %rsi
  movl %eax, (%rsi)
  addq $1, %r8
lace_advance:
  addq $8, %r9
  subq $1, %r10
  jmp lace_seed
lace_loop:
  testq %rdi, %rdi
  jz lace_fuel
  cmpq %rcx, %rsi
  jz lace_done
  subq $1, %rdi
  movl (%rsi), %r9d
  addq %r9, %r9
  addq $4, %rsi
  xorl %r10d, %r10d
  jmp lace_next
lace_accept:
  testq %rax, %rax
  jz lace_loop
  cmpq $1, %rax
  jz lace_fail
  shrq $1, %rax
  cmpl $0, (%rdx,%rax)
  jnz lace_skip
  # The first 2^24 values are reserved for unseen and root markers.
  leal 0x1000000(%r9,%r10), %r11d
  movl %r11d, (%rdx,%rax)
  movl %eax, (%rcx)
  addq $4, %rcx
  addq $1, %r8
lace_skip:
  addq $1, %r10
  jmp lace_next
lace_fail:
  movq %r9, %rdx
  jmp lace_return
lace_fuel:
  xorl %eax, %eax
  xorl %edx, %edx
  ret
lace_done:
  movq %r8, %rax
  xorl %edx, %edx
lace_return:
  ret
lace_next:
