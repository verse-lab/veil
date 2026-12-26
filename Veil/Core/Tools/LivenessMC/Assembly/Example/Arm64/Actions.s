  cbz x1, pulse_toggle
  sub x2, x1, #1
  cbz x2, pulse_idle
  mov x0, #0
  ret
pulse_toggle:
  eor x0, x0, #1
  ret
pulse_idle:
  add x0, x0, #2
  ret
