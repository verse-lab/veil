// roots, n, stem, stem_end, loop, loop_end
lasso_shape:
  eor x6, x2, x3
  cbz x6, shape_bad
  eor x6, x4, x5
  cbz x6, shape_bad
  sub x3, x3, #8
  ldr x6, [x3]
  ldr x7, [x4]
  eor x6, x6, x7
  cbnz x6, shape_bad
  ldr x2, [x2]
shape_roots:
  cbz x1, shape_bad
  ldr x6, [x0]
  eor x6, x6, x2
  cbz x6, shape_yes
  add x0, x0, #8
  sub x1, x1, #1
  b shape_roots
shape_yes:
  mov x1, #1
  b pick_done
shape_bad:
  mov x1, #0
  b pick_done
