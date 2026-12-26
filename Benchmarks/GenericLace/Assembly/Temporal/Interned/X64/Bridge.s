# The named assembly loop falls through here with the request in RSI.
# Align the stack before entering the host runtime.
  pushq %rdi
  pushq %rsi
  subq $8, %rsp
  callq veil_lasso_handler
  addq $8, %rsp
  popq %rsi
  popq %rdi
  jmp dfs_resume
