raft_commit:
  movq (%rdi), %rax
  cmpq $2, %rax
  jnz commit_disabled
  movq 56(%rdi), %rsi
commit_search:
  cmpq $0, %rsi
  jz commit_keep
  movq 32(%rdi), %rcx
  movq 40(%rdi), %r8
  movq $2, %r9
commit_vote:
  cmpq $0, %r8
  jz commit_tally
  movq (%rcx), %rax
  cmpq %rsi, %rax
  js commit_next
  addq $2, %r9
commit_next:
  addq $8, %rcx
  subq $1, %r8
  jmp commit_vote
commit_tally:
  subq $16, %rdx
  movq 24(%rdi), %rax
  cmpq %r9, %rax
  js commit_term
  subq $1, %rsi
  jmp commit_search
commit_term:
  movq (%rdx), %rax
  movq 8(%rdi), %rcx
  cmpq %rcx, %rax
  jz commit_finish
commit_keep:
  movq 16(%rdi), %rsi
commit_finish:
  movq 72(%rdi), %r8
  cmpq $2, %rsi
  js commit_empty
  movq 56(%rdi), %rax
  cmpq %rsi, %rax
  js commit_error
  cmpq %r8, %rsi
  js commit_changed
  movq 48(%rdi), %rcx
  movq 64(%rdi), %rdx
commit_compare:
  cmpq $0, %r8
  jz commit_valid
  movq (%rcx), %rax
  movq (%rdx), %r9
  xorq %r9, %rax
  movq 8(%rcx), %r10
  movq 8(%rdx), %r9
  xorq %r9, %r10
  orq %r10, %rax
  jnz commit_changed
  addq $16, %rcx
  addq $16, %rdx
  subq $1, %r8
  jmp commit_compare
commit_empty:
  cmpq $0, %r8
  jnz commit_changed
commit_valid:
  movq $1, %rax
  jmp commit_return
commit_changed:
  movq $2, %rax
  jmp commit_return
commit_error:
  movq $3, %rax
  jmp commit_return
commit_disabled:
  movq $0, %rax
  movq $0, %rsi
commit_return:
  movq %rsi, %rdx
  ret
