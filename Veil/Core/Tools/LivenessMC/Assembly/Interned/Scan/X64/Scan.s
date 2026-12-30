lasso_scan:
  xorq %r8, %r8
scan_loop:
  cmpq $0, %rsi
  jz scan_done
  movq (%rdi), %r9
  movq (%r9), %r9
  cmpq %rdx, %r9
  js scan_next
  movq 8(%rdi), %r10
  andq %r10, %rcx
  orq %r10, %r8
scan_next:
  addq $16, %rdi
  subq $1, %rsi
  jmp scan_loop
scan_done:
  movq %rcx, %rax
  movq %r8, %rdx
  ret
