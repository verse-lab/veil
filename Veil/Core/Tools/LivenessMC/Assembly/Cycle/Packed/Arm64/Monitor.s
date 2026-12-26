  // Accept a return to the saved vertex when no mark is outstanding.
  and x7, x5, #32760
  orr x9, xzr, x5, lsr #15
  eor x8, x7, x9, lsl #3
  cbz x8, lasso_failed
  // Prefix edges have two children, tracked edges have one.
  mov x8, x6
  cbnz x9, lasso_edge
  orr x8, xzr, x6, lsr #1
  b lasso_edge
lasso_failed:
  mov x7, #1
  b lace_accept
lasso_resume:
  cbz x7, lace_accept
  orr x9, xzr, x5, lsr #15
  cbnz x9, lasso_track
  and x8, x6, #1
  cbnz x8, lasso_save
  and x7, x7, #32760
  b lace_accept
lasso_save:
  orr x7, x7, x5, lsl #12
  b lace_accept
lasso_track:
  // Keep the saved vertex and intersect outstanding marks.
  orr x8, x5, #32760
  orr x7, x7, #134184960
  and x7, x8, x7
  b lace_accept
lasso_edge:
