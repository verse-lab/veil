# rdi is the context, rsi the next request, rax the last reply.
# The handler bridge immediately follows the verified symbol.
dfs_head:
  cmpq $5, %rsi
  jz dfs_empty
  cmpq $6, %rsi
  jz dfs_found
  jmp dfs_handler
dfs_empty:
  movq $0, %rax
  ret
dfs_found:
  movq $1, %rax
  ret

dfs_resume:
  cmpq $0, %rsi
  jz dfs_frame
  cmpq $1, %rsi
  jz dfs_edge
  cmpq $3, %rsi
  jz dfs_continue
  cmpq $0, %rax
  jz dfs_continue
  movq $6, %rsi
  jmp dfs_head
dfs_continue:
  movq $0, %rsi
  jmp dfs_head
dfs_frame:
  cmpq $0, %rax
  jz dfs_exhausted
  cmpq $1, %rax
  jz dfs_read
  movq $4, %rsi
  jmp dfs_head
dfs_exhausted:
  movq $5, %rsi
  jmp dfs_head
dfs_read:
  movq $1, %rsi
  jmp dfs_head
dfs_edge:
  cmpq $0, %rax
  jz dfs_continue
  cmpq $1, %rax
  jz dfs_live
  movq $3, %rsi
  jmp dfs_head
dfs_live:
  movq $2, %rsi
  jmp dfs_head
dfs_handler:
