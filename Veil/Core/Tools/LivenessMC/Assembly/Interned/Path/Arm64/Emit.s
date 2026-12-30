// tip, next free word, fallback -> {start, end}
lasso_emit:
  cbz x0, emit_default
  mov x3, x0
emit_walk:
  cbz x3, lasso_restore
  ldr x3, [x3, #8]
  add x1, x1, #8
  b emit_walk
emit_default:
  str x2, [x1]
  add x3, x1, #8
  b restore_done
