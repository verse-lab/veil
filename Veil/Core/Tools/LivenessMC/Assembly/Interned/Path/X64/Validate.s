# Reply to the previous edge, then request the next pair or finish.
# Context holds the next source pointer, stop, closing vertex, target,
# followed by summary.property, summary.alive and summary.seen.
lasso_validate:
  andq %rdx, %rsi
  jz validate_bad
  movq 32(%rdi), %r10
  orq %rcx, %r10
  movq %r10, 32(%rdi)
  movq 40(%rdi), %r10
  andq %r8, %r10
  movq %r10, 40(%rdi)
  movq 48(%rdi), %r10
  orq %r9, %r10
  movq %r10, 48(%rdi)
validate_next:
  movq (%rdi), %r10
  movq 8(%rdi), %r11
  cmpq %r11, %r10
  je validate_done
  addq $8, %r10
  cmpq %r11, %r10
  je validate_wrap
  movq (%r10), %rax
  jmp validate_pair
validate_wrap:
  movq 16(%rdi), %rax
  cmpq $0, %rax
  je validate_done
validate_pair:
  movq %r10, (%rdi)
  movq %rax, 24(%rdi)
validate_ask:
  movq $1, %rax
  ret
validate_done:
  movq $2, %rax
  ret
validate_bad:
  movq $0, %rax
  ret
