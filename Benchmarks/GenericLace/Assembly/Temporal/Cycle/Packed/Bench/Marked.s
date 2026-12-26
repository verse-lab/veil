  # Unproved regression fixture. Vertex 4095 has a dead end and a cycle.
  # The cycle's edges miss complementary marks, so together they cover both.
  cmpq $32760, %rax
  jz marked_two
  cmpq $0, %r11
  jnz marked_end
  cmpq $8184, %rax
  jz marked_back
  # This self-loop misses the first mark forever.
  cmpq $4104, %rax
  jnz marked_end
  orq $134217728, %rax
  jmp lasso_resume
marked_back:
  movq $134250488, %rax
  jmp lasso_resume
marked_two:
  cmpq $1, %r11
  jz marked_forward
  cmpq $0, %r11
  jnz marked_end
  movq $402657280, %rax
  jmp lasso_resume
marked_forward:
  movq $268443640, %rax
  jmp lasso_resume
marked_end:
  xorq %rax, %rax
  jmp lasso_resume
