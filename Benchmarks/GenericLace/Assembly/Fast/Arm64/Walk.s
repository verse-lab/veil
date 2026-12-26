  // Preserve the fuel in X2 and retain the current key in X1.
  mov x2, x0
  mov x0, #0
flip_loop:
  cbz x2, flip_exhausted
  eor x3, x1, #16
  cbz x3, flip_return
  // Save the parent in X0 before taking the only action.
  mov x0, x1
  eor x1, x1, #24
  sub x2, x2, #1
  b flip_loop
flip_exhausted:
  mov x0, #0
  mov x1, #0
flip_return:
  ret
