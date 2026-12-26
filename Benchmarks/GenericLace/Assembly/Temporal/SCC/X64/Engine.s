lasso_scc:
  movq %rdx, %rcx
  movq $0, %rdx
  movq 0(%rdi,%rsi,8), %r10
  cmpq $0, %r10
  jne done
  movq %rsi, %r11
  movq $0, %rsi
  movq $0, %rax
lasso_push:
  addq $1, %rcx
  movq %rcx, 0(%rdi,%r11,8)
  movq %rcx, 8(%rdi,%r11,8)
  movq %rdx, 16(%rdi,%r11,8)
  movq %rsi, 24(%rdi,%r11,8)
  movq %rax, 40(%rdi,%r11,8)
  movq %r11, %rdx
  movq %r11, %rsi
  movq $2013265921, %r8
  movq $0, %r9
scan:
  movq %rsi, %rax
  movq %r9, %r11
  jmp lasso_edge
lasso_resume:
  movq $0, %r11
  cmpq $0, %rax
  je lasso_pop
  addq $1, %r9
  movq %rax, %r11
  andq $134217720, %r11
  andq $2013265920, %rax
  movq 0(%rdi,%r11,8), %r10
  cmpq $0, %r10
  je descend
  cmpq $1, %r10
  je scan
  andq %rax, %r8
  movq 8(%rdi,%rsi,8), %rax
  cmpq %rax, %r10
  js lower
  jmp scan
lower:
  movq %r10, 8(%rdi,%rsi,8)
  jmp scan
descend:
  movq %r9, 32(%rdi,%rsi,8)
  movq %r8, 48(%rdi,%rsi,8)
  jmp lasso_push
lasso_pop:
  movq 8(%rdi,%rsi,8), %rax
  movq 0(%rdi,%rsi,8), %r11
  cmpq %r11, %rax
  jne merge
  cmpq $0, %r8
  je report
  addq $1, %rcx
  movq $1, %r10
flush:
  movq %rcx, 56(%rdi,%rdx,8)
  movq %r8, 48(%rdi,%rdx,8)
  movq %r10, 0(%rdi,%rdx,8)
  movq 16(%rdi,%rdx,8), %r11
  movq %rdx, %rax
  movq %r11, %rdx
  cmpq %rsi, %rax
  jne flush
  movq 24(%rdi,%rsi,8), %rsi
  cmpq $0, %rsi
  je done
  movq 48(%rdi,%rsi,8), %r8
  movq 32(%rdi,%rsi,8), %r9
  jmp scan
merge:
  movq 40(%rdi,%rsi,8), %r10
  andq %r10, %r8
  movq 24(%rdi,%rsi,8), %rsi
  movq 48(%rdi,%rsi,8), %r10
  andq %r10, %r8
  movq 32(%rdi,%rsi,8), %r9
  movq 8(%rdi,%rsi,8), %r10
  cmpq %r10, %rax
  js lower_parent
  jmp scan
lower_parent:
  movq %rax, 8(%rdi,%rsi,8)
  jmp scan
done:
  movq $0, %rsi
  movq %rcx, %rdx
report:
  movq %rsi, %rax
  ret
lasso_edge:
