  // State queries are zero for high and two for readyHigh.
  cbz x1, rotor_high
  sub x2, x1, #2
  cbz x2, rotor_both
rotor_empty:
  mov x0, #0
  ret
rotor_high:
  and x0, x0, #1
  ret
rotor_both:
  and x2, x0, #3
  sub x2, x2, #3
  cbnz x2, rotor_empty
  mov x0, #1
  ret
