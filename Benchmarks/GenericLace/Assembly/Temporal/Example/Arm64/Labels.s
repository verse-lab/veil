  // Cursor one returns the action label. Other queries use the low bit.
  cbz x1, pulse_state_atoms
  sub x2, x1, #1
  cbz x2, pulse_label_done
  and x0, x0, #1
pulse_label_done:
  ret

pulse_state_atoms:
  // Toggle is always enabled. Bit two records the state predicate.
  and x0, x0, #1
  mov x2, #1
  add x0, x2, x0, lsl #2
  ret
