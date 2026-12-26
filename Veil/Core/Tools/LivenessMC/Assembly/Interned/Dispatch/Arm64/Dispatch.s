// (cursor, edges, low, pos, mask, fullMask) -> (action, rawStatus)
lasso_dispatch:
  ldr x6, [x0]
  ldr x7, [x0, #8]
  sub x7, x6, x7
  cbz x7, dispatch_exhausted
  add x7, x1, x6, lsl #4
  ldr x7, [x7]
  ldr x1, [x7]
  add x6, x6, #1
  str x6, [x0]
  cbz x1, dispatch_push
  add x7, x1, #1
  cbz x7, dispatch_skip
  mov x0, #2
  ret
dispatch_push:
  mov x0, #0
  ret
dispatch_skip:
  mov x0, #1
  ret
dispatch_exhausted:
  mov x1, #0
  sub x6, x2, x3
  cbnz x6, dispatch_merge
  sub x6, x4, x5
  cbnz x6, dispatch_discard
  mov x0, #4
  ret
dispatch_merge:
  mov x0, #3
  ret
dispatch_discard:
  mov x0, #5
  ret
