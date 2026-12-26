# (packed spec, option count, conjunct count, committed, alive, seen)
# Returns (option mask, remaining conjuncts). A nonzero count means failure.
lasso_select:
  xorq %r10, %r10
select_live:
  cmpq $0, %rsi
  jz select_ready
  movq (%rdi), %r11
  movq %r11, %rax
  andq %r9, %rax
  xorq %r11, %rax
  jnz select_skip
  movq 8(%rdi), %rax
  orq %rax, %r10
select_skip:
  addq $16, %rdi
  subq $1, %rsi
  jmp select_live
select_ready:
  andq %r10, %r8
  xorq %rax, %rax
select_group:
  cmpq $0, %rdx
  jz select_done
  movq (%rdi), %r11
  movq %r11, %r9
  andq %r8, %r9
  jz select_fail
  movq %r9, %rsi
  andq %rcx, %rsi
  jz select_choose
  movq %rsi, %r9
select_choose:
  xorq %rsi, %rsi
  subq %r9, %rsi
  andq %r9, %rsi
  orq %rsi, %rax
  addq $8, %rdi
  subq $1, %rdx
  jmp select_group
select_fail:
  xorq %rax, %rax
  andq %r11, %rcx
  jnz select_done
  movq %r11, %rax
  andq %r10, %rax
select_done:
  ret
