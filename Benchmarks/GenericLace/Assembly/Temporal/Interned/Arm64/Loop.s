// X0 holds the handler context, X1 the request, X2 the reply.
// Only the two terminal requests return to the caller.
dfs_loop:
  sub x3, x1, #5
  cbz x3, dfs_empty
  sub x3, x1, #6
  cbnz x3, dfs_handler
  mov x0, #1
  ret
dfs_empty:
  mov x0, #0
  ret

dfs_resume:
  cbz x1, dfs_frame
  sub x3, x1, #1
  cbz x3, dfs_edge
  // A push always returns to inspection. Update and pop may find a witness.
  sub x3, x1, #3
  cbz x3, dfs_inspect
  cbz x2, dfs_inspect
  mov x1, #6
  b dfs_loop

dfs_frame:
  // No frame, unread edge, or frame ready to pop.
  cbz x2, dfs_exhausted
  sub x3, x2, #1
  cbnz x3, dfs_pop
  mov x1, #1
  b dfs_loop
dfs_pop:
  mov x1, #4
  b dfs_loop
dfs_exhausted:
  mov x1, #5
  b dfs_loop

dfs_edge:
  // Dead, live, or unknown target.
  cbz x2, dfs_inspect
  sub x3, x2, #1
  cbnz x3, dfs_push
  mov x1, #2
  b dfs_loop
dfs_push:
  mov x1, #3
  b dfs_loop
dfs_inspect:
  mov x1, #0
  b dfs_loop

dfs_handler:
