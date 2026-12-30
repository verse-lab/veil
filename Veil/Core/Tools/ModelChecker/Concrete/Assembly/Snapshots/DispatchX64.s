# The FIFO reaches us at lace_next. Save live FIFO registers, reserve
# r15 for the runtime across calls and align rsp for the SysV ABI.
  movq (%rdx), %rax
  movq %rdi, (%rax)
  movq %rsi, 8(%rax)
  movq %rdx, 16(%rax)
  movq %rcx, 24(%rax)
  movq %r8, 32(%rax)
  movq %r9, 40(%rax)
  movq %r10, 48(%rax)
  movq %r15, 56(%rax)
  movq %rax, %r15
  subq $8, %rsp
  movq 72(%r15), %rax
  movq 16(%rax), %rax
  movq (%rax,%r9), %rsi
  movq %rsi, 112(%r15)
  movq 96(%r15), %rdi
  movq %r10, %rdx
  movq 80(%r15), %rcx
  jmp model_next
model_done:
  movq $0, %rax
  jmp model_restore
model_bad:
  movq $1, %rax
  jmp model_restore
model_emit:
  movq 72(%r15), %rdi
  movq 80(%r15), %rsi
  call intern_entry
  cmpq $0, %rax
  jz model_overflow
  movq 72(%r15), %rdi
  movq 16(%rdi), %rdi
  movq (%rdi,%rax), %rdi
  movq 80(%r15), %rsi
  cmpq %rsi, %rdi
  jnz model_restore
  movq (%rdi), %r8
  addq $24, %r8
  addq %r8, %rsi
  movq %rsi, 80(%r15)
  movq 88(%r15), %rdx
  subq %r8, %rdx
  movq %rdx, 88(%r15)
model_restore:
  movq (%r15), %rdi
  movq 8(%r15), %rsi
  movq 16(%r15), %rdx
  movq 24(%r15), %rcx
  movq 32(%r15), %r8
  movq 40(%r15), %r9
  movq 48(%r15), %r10
  movq 56(%r15), %r15
  addq $8, %rsp
  jmp lace_accept
model_overflow:
  movq $1, %rax
  movq %rax, 104(%r15)
  movq 56(%r15), %r15
  addq $8, %rsp
  movq $0, %rax
  jmp lace_done
