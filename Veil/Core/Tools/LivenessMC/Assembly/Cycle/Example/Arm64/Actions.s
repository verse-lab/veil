  // A tick toggles the phase unless the property already holds.
  cbnz x8, rotor_end
  and x8, x7, #24
  eor x8, x8, #24
  cbz x8, rotor_end
  eor x7, x7, #8
  b lasso_resume
rotor_end:
  mov x7, #0
  b lasso_resume
