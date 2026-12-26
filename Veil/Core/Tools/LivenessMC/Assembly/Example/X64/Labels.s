  # Cursor one returns the action label. Other queries use the low bit.
  movq %rdi, %rax
  cmpq $0, %rsi
  jz pulse_state_atoms
  cmpq $1, %rsi
  jz pulse_label_done
  andq $1, %rax
pulse_label_done:
  ret

pulse_state_atoms:
  # Toggle is always enabled. Bit two records the state predicate.
  andq $1, %rax
  shlq $2, %rax
  addq $1, %rax
  ret
