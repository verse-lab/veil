  # A closed cycle is an accepting state of the monitor.
  movq %r9, %rax
  andq $128, %rax
  jz lasso_open
  movq $1, %rax
  jmp lace_accept
lasso_open:
  # Reject a transition when both phase and property gate are set.
  movq %r9, %rax
  andq $48, %rax
  cmpq $48, %rax
  jz lasso_end
  movq %r9, %rax
  xorq $16, %rax
  movq %r9, %r11
  andq $64, %r11
  jz lasso_prefix
  # The only tracked successor returns to the saved phase.
  cmpq $0, %r10
  jnz lasso_end
  addq $128, %rax
  jmp lace_accept
lasso_prefix:
  # Cursor zero skips. Cursor one starts tracking.
  cmpq $0, %r10
  jz lasso_yield
  cmpq $1, %r10
  jnz lasso_end
  addq $64, %rax
lasso_yield:
  jmp lace_accept
lasso_end:
  movq $0, %rax
  jmp lace_accept
