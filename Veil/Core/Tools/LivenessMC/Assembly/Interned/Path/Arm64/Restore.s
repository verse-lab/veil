// Follow immutable parent links and fill the path backwards.
lasso_restore:
restore_loop:
  cbz x0, restore_done
  ldr x2, [x0]
  ldr x0, [x0, #8]
  sub x1, x1, #8
  str x2, [x1]
  b restore_loop
restore_done:
  mov x0, x1
  ret
