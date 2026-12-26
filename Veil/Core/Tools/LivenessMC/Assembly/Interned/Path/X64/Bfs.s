# row, n, cursor, phase, domain, visited -> event
# 0 seeds the queue; 1 answers a target query; 2 answers an expansion.
lasso_bfs:
  movq %rdx, %rax
  cmpq $1, %rcx
  je bfs_target
  movq 16(%rax), %rdx
  cmpq $0, %rcx
  je enqueue_loop
  movq (%rax), %rcx
  jmp enqueue_loop
bfs_after:
  movq %rdx, 16(%rax)
  cmpq $0, %rcx
  je bfs_begin
  addq $16, %rcx
  movq %rcx, (%rax)
  movq 8(%rax), %r10
  cmpq %r10, %rcx
  jne bfs_expand
bfs_begin:
  movq (%rax), %rcx
  cmpq %rdx, %rcx
  je bfs_none
  movq %rdx, 8(%rax)
bfs_check:
  movq %rcx, 24(%rax)
bfs_probe:
  movq $1, %rax
  ret
bfs_target:
  cmpq $0, %rsi
  jne bfs_found
  movq 24(%rax), %rcx
  addq $16, %rcx
  movq 8(%rax), %r10
  cmpq %r10, %rcx
  jne bfs_check
bfs_expand:
  movq $2, %rax
  ret
bfs_none:
  movq $0, %rax
  ret
bfs_found:
  movq $3, %rax
  ret
