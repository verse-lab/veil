  cmpq $16, %r9
  jnz flip_expand
  movq $1, %rax
  jmp lace_accept
flip_expand:
  cmpq $0, %r10
  jz flip_toggle
  movq $0, %rax
  jmp lace_accept
flip_toggle:
  movq %r9, %rax
  xorq $24, %rax
  jmp lace_accept
