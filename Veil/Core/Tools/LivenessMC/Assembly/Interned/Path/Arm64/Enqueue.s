// src, n, tail, parent, domain, visited -> next free queue cell
// A null parent means ordered seeds, including repeated initial states.
lasso_enqueue:
  mov x8, #0
enqueue_loop:
  cbz x1, enqueue_done
  ldr x6, [x0]
  ldr x7, [x6, #8]
  eor x7, x7, x4
  cbnz x7, enqueue_skip
  cbz x3, enqueue_keep
  ldr x7, [x6]
  eor x7, x7, x5
  cbz x7, enqueue_skip
enqueue_keep:
  str x5, [x6]
  str x6, [x2]
  str x3, [x2, #8]
  add x2, x2, #16
enqueue_skip:
  add x0, x0, #24
  sub x1, x1, #1
  b enqueue_loop
enqueue_done:
  cbnz x8, bfs_after
  mov x0, x2
  ret
