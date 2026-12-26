  # Compare the current product state with the saved state and outstanding marks.
  movq %r9, %rax
  andq $32760, %rax
  movq %r9, %r11
  shrq $15, %r11
  shlq $3, %r11
  cmpq %rax, %r11
  jz lasso_closed

  # Prefix rows yield two alternatives per edge. Tracking rows yield one.
  cmpq $0, %r11
  movq %r10, %r11
  jnz lasso_edge
  shrq $1, %r11
  jmp lasso_edge
lasso_closed:
  movq $1, %rax
  jmp lace_accept

lasso_resume:
  # Zero ends the row. Otherwise the low field contains the target.
  cmpq $0, %rax
  jz lasso_yield
  movq %r9, %r11
  shrq $15, %r11
  shlq $3, %r11
  jnz lasso_track
  movq %r10, %r11
  andq $1, %r11
  jz lasso_skip

  # Save the source and begin tracking on this edge.
  movq %r9, %r11
  shlq $12, %r11
  orq %r11, %rax
  jmp lace_accept
lasso_track:
  # Advance to the target, keep the saved state and intersect missing marks.
  movq $32760, %r11
  orq %r9, %r11
  orq $134184960, %rax
  andq %r11, %rax
  jmp lace_accept
lasso_skip:
  andq $32760, %rax
lasso_yield:
  jmp lace_accept

lasso_edge:
