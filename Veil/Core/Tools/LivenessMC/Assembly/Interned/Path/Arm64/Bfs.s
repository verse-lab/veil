// row, n, cursor, phase, domain, visited -> event
// 0 seeds the queue; 1 answers a target query; 2 answers an expansion.
lasso_bfs:
  mov x8, x2
  eor x6, x3, #1
  cbz x6, bfs_target
  ldr x2, [x8, #16]
  cbz x3, enqueue_loop
  ldr x3, [x8]
  b enqueue_loop
bfs_after:
  str x2, [x8, #16]
  cbz x3, bfs_begin
  add x3, x3, #16
  str x3, [x8]
  ldr x6, [x8, #8]
  eor x6, x3, x6
  cbnz x6, bfs_expand
bfs_begin:
  ldr x3, [x8]
  eor x6, x3, x2
  cbz x6, bfs_none
  str x2, [x8, #8]
bfs_check:
  str x3, [x8, #24]
bfs_probe:
  mov x0, #1
  ret
bfs_target:
  cbnz x1, bfs_found
  ldr x3, [x8, #24]
  add x3, x3, #16
  ldr x6, [x8, #8]
  eor x6, x3, x6
  cbnz x6, bfs_check
bfs_expand:
  mov x0, #2
  ret
bfs_none:
  mov x0, #0
  ret
bfs_found:
  mov x0, #3
  ret
