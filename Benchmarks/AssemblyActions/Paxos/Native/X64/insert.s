# Msg *paxos_insert(const Msg *src, size_t count, const Msg *op, Msg *dst)
paxos_insert:
  movq $1, %r8
insert_loop:
  cmpq $0, %rsi
  jz insert_end
  cmpq $0, %r8
  jz insert_equal
insert_tag:
  movq (%rdx), %r10
  movq (%rdi), %r11
  movq %r10, %rax
  subq $1, %rax
  andq $1, %rax
  addq %rax, %rax
  addq %rax, %r10
  movq %r11, %rax
  subq $1, %rax
  andq $1, %rax
  addq %rax, %rax
  addq %rax, %r11
  cmpq %r11, %r10
  jz insert_acc
  js insert_new
  jmp insert_copy
insert_acc:
  movq 16(%rdx), %r10
  movq 16(%rdi), %r11
  cmpq %r11, %r10
  jz insert_bal
  js insert_new
  jmp insert_copy
insert_bal:
  movq 8(%rdx), %r10
  movq 8(%rdi), %r11
  cmpq %r11, %r10
  jz insert_prior
  js insert_new
  jmp insert_copy
insert_prior:
  movq 24(%rdx), %r10
  movq 24(%rdi), %r11
  cmpq %r11, %r10
  jz insert_value
  js insert_new
  jmp insert_copy
insert_value:
  movq 32(%rdx), %r10
  movq 32(%rdi), %r11
  cmpq %r11, %r10
  jz insert_equal
  js insert_new
  jmp insert_copy
insert_end:
  cmpq $0, %r8
  jz insert_done
insert_new:
  movq $0, %r8
  movq %rdx, %r9
  jmp insert_store
insert_equal:
  movq $0, %r8
insert_copy:
  movq %rdi, %r9
  addq $40, %rdi
  subq $1, %rsi
insert_store:
  movq (%r9), %r10
  movq %r10, (%rcx)
  movq 8(%r9), %r10
  movq %r10, 8(%rcx)
  movq 16(%r9), %r10
  movq %r10, 16(%rcx)
  movq 24(%r9), %r10
  movq %r10, 24(%rcx)
  movq 32(%r9), %r10
  movq %r10, 32(%rcx)
  addq $40, %rcx
  jmp insert_loop
insert_done:
  movq %rcx, %rax
  ret
