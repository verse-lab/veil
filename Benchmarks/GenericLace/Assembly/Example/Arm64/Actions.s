  eor x8, x5, #16
  cbnz x8, flip_expand
  mov x7, #1
  b lace_accept
flip_expand:
  cbz x6, flip_toggle
  mov x7, #0
  b lace_accept
flip_toggle:
  eor x7, x5, #24
  b lace_accept
