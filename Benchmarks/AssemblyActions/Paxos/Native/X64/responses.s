# Msg *paxos_responses(const Msg *in, size_t count, const Slot *slot, Msg *out, uint64_t phase)
paxos_responses:
response_loop:
  cmpq $0, %rsi
  jz response_done
  movq (%rdi), %r9
  cmpq %r8, %r9
  jnz response_next
  movq 8(%rdi), %r10
  movq 8(%rdx), %r11
  cmpq $1, %r8
  jnz response_vote
  cmpq %r10, %r11
  js response_promise
  jmp response_next
response_promise:
  movq 16(%rdx), %r11
  movq 24(%rdx), %rax
  jmp response_emit
response_vote:
  cmpq %r11, %r10
  js response_next
  movq $0, %r11
  movq 32(%rdi), %rax
response_emit:
  movq (%rdx), %r9
  addq $2, %r8
  movq %r8, (%rcx)
  subq $2, %r8
  movq %r10, 8(%rcx)
  movq %r9, 16(%rcx)
  movq %r11, 24(%rcx)
  movq %rax, 32(%rcx)
  addq $40, %rcx
response_next:
  addq $40, %rdi
  subq $1, %rsi
  jmp response_loop
response_done:
  movq %rcx, %rax
  ret
