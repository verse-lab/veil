# Row *paxos_expand(const Model *model, Row *out)
# Callee-save registers keep the four domain cursors, model and output.
paxos_expand:
  subq $48, %rsp
  movq %rsp, %rax
  movq %rbx, (%rax)
  movq %r12, 8(%rax)
  movq %r13, 16(%rax)
  movq %r14, 24(%rax)
  movq %r15, 32(%rax)
  movq %rbp, 40(%rax)
  movq %rdi, %rbx
  movq %rsi, %r12
  movq 32(%rbx), %r13
labels:
  cmpq $0, %r13
  jz expand_done
  movq 16(%r13), %r8
  cmpq $2, %r8
  jz propose
  cmpq $1, %r8
  jz prepare
respond:
  subq $2, %r8
  movq (%rbx), %rdi
  movq 16(%rbx), %rsi
  movq 8(%r13), %rdx
  movq %r12, %rcx
  jmp response_loop
response_end:
  movq %rcx, %r12
  jmp label_next
prepare:
  movq $0, %r8
  movq $1, %rdx
  jmp attempt
propose:
  movq 40(%rbx), %r14
values:
  cmpq $0, %r14
  jz label_next
  movq 48(%rbx), %r15
quorums:
  cmpq $0, %r15
  jz value_next
  movq 56(%rbx), %rbp
selections:
  cmpq $0, %rbp
  jz quorum_next
  movq %rbx, %rdi
  jmp paxos_allowed
allow_expand:
  movq 8(%r14), %r8
  movq $2, %rdx
attempt:
  movq (%rbx), %rdi
  movq 16(%rbx), %rsi
  movq 8(%r13), %rcx
  movq %r12, %r9
  jmp paxos_request
request_end:
  movq %r9, %r12
  cmpq $1, %rdx
  jz label_next
selection_next:
  movq %rbp, %rax
  movq (%rax), %rbp
  jmp selections
quorum_next:
  movq (%r15), %r15
  jmp quorums
value_next:
  movq (%r14), %r14
  jmp values
label_next:
  movq %r13, %rax
  movq (%rax), %r13
  jmp labels
expand_done:
  movq %rsp, %rcx
  movq %r12, %rax
  movq (%rcx), %rbx
  movq 8(%rcx), %r12
  movq 16(%rcx), %r13
  movq 24(%rcx), %r14
  movq 32(%rcx), %r15
  movq 40(%rcx), %rbp
  addq $48, %rsp
  ret
