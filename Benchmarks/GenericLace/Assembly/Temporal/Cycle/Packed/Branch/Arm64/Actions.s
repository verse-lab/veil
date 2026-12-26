  // Stop when the property holds. Otherwise offer toggle, then idle.
  and x9, x7, #8
  cbnz x9, branch_end
  cbz x8, branch_toggle
  sub x8, x8, #1
  cbz x8, lasso_resume
branch_end:
  mov x7, #0
  b lasso_resume
branch_toggle:
  eor x7, x7, #8
  b lasso_resume
