# Word paxos_consistent(const Model *model)
# rdx = candidate vote, rcx = chosen value (0 denotes none)
# r8 = quorum, r9 = member entry, r10 = members left, r11 = vote scan
paxos_consistent:
  movq (%rdi), %rdx
  movq $0, %rcx
check_vote:
  movq 8(%rdi), %rax
  cmpq %rax, %rdx
  jz votes_good
  movq (%rdx), %rax
  cmpq $4, %rax
  jnz next_vote
  movq 32(%rdx), %rax
  cmpq %rcx, %rax
  jz next_vote
  movq 48(%rdi), %r8
check_quorum:
  cmpq $0, %r8
  jz next_vote
  movq 8(%r8), %r9
  movq 24(%rdi), %r10
check_entry:
  cmpq $0, %r10
  jz quorum_found
  movq 8(%r9), %rax
  cmpq $0, %rax
  jz next_entry
  movq (%rdi), %r11
find_vote:
  movq 8(%rdi), %rax
  cmpq %rax, %r11
  jz next_quorum
  movq (%r11), %rax
  cmpq $4, %rax
  jnz find_next
  movq 16(%r11), %rax
  movq (%r9), %rsi
  cmpq %rsi, %rax
  jnz find_next
  movq 8(%r11), %rax
  movq 8(%rdx), %rsi
  cmpq %rsi, %rax
  jnz find_next
  movq 32(%r11), %rax
  movq 32(%rdx), %rsi
  cmpq %rsi, %rax
  jz next_entry
find_next:
  addq $40, %r11
  jmp find_vote
next_entry:
  addq $16, %r9
  subq $1, %r10
  jmp check_entry
next_quorum:
  movq (%r8), %r8
  jmp check_quorum
quorum_found:
  cmpq $0, %rcx
  jnz votes_bad
  movq 32(%rdx), %rcx
next_vote:
  addq $40, %rdx
  jmp check_vote
votes_bad:
  movq $0, %rax
  ret
votes_good:
  movq $1, %rax
  ret
