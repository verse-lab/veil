# uint64_t paxos_allowed(const Query *q)
# q is read-only. r8 and r9 hold the maximum prior ballot overall and
# the maximum prior ballot with this value, respectively.
paxos_allowed:
  movq 16(%rdi), %rsi
  movq 24(%rdi), %rax
  movq $0, %r8
  movq $0, %r9
member_loop:
  cmpq $0, %rax
  jz tally
  movq 16(%rsi), %rcx
  movq 8(%rsi), %r10
  cmpq $0, %r10
  jz member_done
  movq (%rdi), %rdx
reply_loop:
  movq 8(%rdi), %r10
  cmpq %r10, %rdx
  jz member_done
  movq (%rdx), %r10
  cmpq $3, %r10
  jnz reply_next
  movq 8(%rdx), %r10
  movq 32(%rdi), %r11
  cmpq %r11, %r10
  jnz reply_next
  movq 16(%rdx), %r10
  movq (%rsi), %r11
  cmpq %r11, %r10
  jnz reply_next
reply_accept:
  movq $0, %rcx
  movq 24(%rdx), %r10
  cmpq %r8, %r10
  js test_value
  movq %r10, %r8
test_value:
  movq 32(%rdx), %r10
  movq 40(%rdi), %r11
  cmpq %r11, %r10
  jnz reply_next
  movq 24(%rdx), %r10
  cmpq %r9, %r10
  js reply_next
  movq %r10, %r9
reply_next:
  addq $40, %rdx
  jmp reply_loop
member_done:
  cmpq $0, %rcx
  jnz deny
  addq $24, %rsi
  subq $1, %rax
  jmp member_loop
tally:
  cmpq $0, %r8
  jz allow
  cmpq %r9, %r8
  jnz deny
  movq 32(%rdi), %r10
  cmpq %r10, %r8
  js allow
deny:
  movq $0, %rax
  ret
allow:
  movq $1, %rax
  ret
