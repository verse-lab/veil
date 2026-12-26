  # RDI is the remaining fuel. Keep the current key in RDX.
  movq %rsi, %rdx
  xorq %rax, %rax
flip_loop:
  cmpq $0, %rdi
  jz flip_exhausted
  cmpq $16, %rdx
  jz flip_return
  # The only action toggles the key. Retain its parent in RAX.
  movq %rdx, %rax
  xorq $24, %rdx
  subq $1, %rdi
  jmp flip_loop
flip_exhausted:
  xorq %rax, %rax
  xorq %rdx, %rdx
flip_return:
  ret
