// Restore the request and context and place the reply in X2.
  stp x0, x1, [sp, #-32]!
  str x30, [sp, #16]
  bl veil_lasso_handler
  mov x2, x0
  ldr x30, [sp, #16]
  ldp x0, x1, [sp], #32
  b dfs_resume
