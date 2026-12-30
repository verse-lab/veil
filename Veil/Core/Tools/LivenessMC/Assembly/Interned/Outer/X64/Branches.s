# (verdict, total, delta, cursor, stop) -> (code, total)
# A non-empty verdict stops immediately. Carry is computed from the
# inputs and sum using only instructions shared with the proof encoder.
lasso_branches:
  movq %rdi,%rax
  cmpq $0,%rax
  jnz branches_stop
  movq %rdx,%r9
  xorq %rsi,%r9
  movq %rdx,%r10
  addq %rsi,%rdx
  xorq %rdx,%r10
  andq %r10,%r9
  xorq %rsi,%r9
  js branches_carry
  cmpq %r8,%rcx
  jz branches_done
  movq %rcx,%rax
  addq $1,%rax
branches_done:
  ret
branches_carry:
  movq $3,%rax
branches_stop:
  movq %rsi,%rdx
  ret
