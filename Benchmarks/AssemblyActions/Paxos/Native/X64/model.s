# rdi = context, rsi = parent snapshot, rdx = index, rcx = candidate
# r15 = private runtime. Index and parent are also saved by the wrapper.
model_next:
  movq 88(%rdi), %rax
  cmpq %rsi, %rax
  jz paxos_cached
  movq 24(%rsi), %rdx
  movq %rdx, 16(%rdi)
  movq (%rsi), %r8
  addq %rsi, %r8
  addq $24, %r8
  movq %r8, 8(%rdi)
  addq $32, %rsi
  movq 96(%rdi), %r8
  addq %rsi, %r8
  movq %r8, (%rdi)
  movq 104(%rdi), %rdx
  movq 64(%rdi), %rcx
  movq 24(%rdi), %r8
  movq %rsi, %rdi
  movq %r8, %rsi
  call maps_entry
  cmpq $0, %rax
  jz model_bad
  movq 96(%r15), %rdi
  call consistent_entry
  cmpq $0, %rax
  jz model_bad
  movq 96(%r15), %rdi
  movq 72(%rdi), %rsi
  call expand_entry
  movq 96(%r15), %rdi
  movq %rax, 80(%rdi)
  movq 112(%r15), %rsi
  movq %rsi, 88(%rdi)
paxos_cached:
  movq 48(%r15), %rdx
  movq %rdx, %rax
  shlq $5, %rax
  shlq $3, %rdx
  addq %rax, %rdx
  movq 72(%rdi), %rax
  addq %rax, %rdx
  movq 80(%rdi), %rax
  cmpq %rdx, %rax
  jz model_done
  js model_done
  movq %rdx, 112(%rdi)
  movq (%rsi), %rax
  addq $64, %rax
  movq 88(%r15), %r8
  cmpq %rax, %r8
  js model_overflow
  movq 80(%r15), %rcx
  addq $32, %rcx
  movq 24(%rdi), %r8
  movq %rsi, %rdi
  addq $32, %rdi
  movq %r8, %rsi
  call maps_entry
  movq 96(%r15), %rdi
  movq 80(%r15), %rcx
  addq $32, %rcx
  movq 96(%rdi), %rax
  addq %rax, %rcx
  movq 112(%rdi), %rdx
  movq 16(%rdi), %rsi
  movq (%rdi), %rdi
  call insert_entry
  movq 80(%r15), %rcx
  subq %rcx, %rax
  subq $24, %rax
  movq %rax, (%rcx)
  movq 112(%r15), %rdi
  movq 24(%rdi), %rsi
  movq (%rdi), %rdx
  cmpq %rdx, %rax
  jz paxos_record
  addq $1, %rsi
paxos_record:
  movq %rsi, 24(%rcx)
  jmp model_emit
