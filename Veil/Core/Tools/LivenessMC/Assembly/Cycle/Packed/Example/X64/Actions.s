  # One edge toggles phase unless the state satisfies the property.
  cmpq $0, %r11
  jnz rotor_end
  movq %rax, %r11
  andq $24, %r11
  cmpq $24, %r11
  jz rotor_end
  xorq $8, %rax
  jmp lasso_resume
rotor_end:
  xorq %rax, %rax
  jmp lasso_resume
