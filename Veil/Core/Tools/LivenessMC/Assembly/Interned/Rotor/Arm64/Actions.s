  cbz x1, rotor_tick
  mov x0, #0
  ret
rotor_tick:
  eor x0, x0, #1
  ret
