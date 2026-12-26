  # Offer toggle, then idle. Both require the property to be false.
  cmpq $0, %r11
  jz branch_toggle
  cmpq $1, %r11
  jnz branch_end
  movq %rax, %r11
  andq $8, %r11
  jz lasso_resume
branch_end:
  xorq %rax, %rax
  jmp lasso_resume
branch_toggle:
  movq %rax, %r11
  andq $8, %r11
  jnz branch_end
  xorq $8, %rax
  jmp lasso_resume
