# Msg *paxos_request(const Msg *in, size_t count, uint64_t tag,
#                    uint64_t ballot, uint64_t value, Msg *out)
paxos_request:
  cmpq $0, %rcx
  jz request_done
request_loop:
  cmpq $0, %rsi
  jz request_send
  movq (%rdi), %r10
  cmpq %rdx, %r10
  jnz request_next
  movq 8(%rdi), %r10
  cmpq %rcx, %r10
  jz request_done
request_next:
  addq $40, %rdi
  subq $1, %rsi
  jmp request_loop
request_send:
  movq $0, %r10
  movq %rdx, (%r9)
  movq %rcx, 8(%r9)
  movq %r10, 16(%r9)
  movq %r10, 24(%r9)
  movq %r8, 32(%r9)
  addq $40, %r9
request_done:
  movq %r9, %rax
  ret
