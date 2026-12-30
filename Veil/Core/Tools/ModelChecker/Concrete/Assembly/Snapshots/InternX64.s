# rdi = table, rsi = candidate, rdx = byte length
# rcx = hash, then bucket address, r8 = chain cursor, r9 = byte index
lace_intern:
  movq (%rsi), %rdx
  movq %rdx, %rcx
  movq $0, %r9
intern_hash:
  cmpq %rdx, %r9
  jz intern_bucket
  movq 24(%rsi,%r9), %rax
  movq %rcx, %r10
  shlq $5, %r10
  addq %r10, %rcx
  xorq %rax, %rcx
  movq %rcx, %r10
  shrq $7, %r10
  xorq %r10, %rcx
  addq $8, %r9
  jmp intern_hash
intern_bucket:
  movq 8(%rdi), %r10
  andq %r10, %rcx
  movq (%rdi), %r10
  addq %r10, %rcx
  movq (%rcx), %r8
intern_probe:
  cmpq $0, %r8
  jz intern_absent
  movq (%r8), %rax
  cmpq %rdx, %rax
  jnz intern_next
  movq $0, %r9
intern_compare:
  cmpq %rdx, %r9
  jz intern_known
  movq 24(%rsi,%r9), %r10
  movq 24(%r8,%r9), %r11
  cmpq %r11, %r10
  jnz intern_next
  addq $8, %r9
  jmp intern_compare
intern_next:
  movq 8(%r8), %r8
  jmp intern_probe
intern_known:
  movq 16(%r8), %rax
  ret
intern_absent:
  movq 24(%rdi), %rax
  movq 32(%rdi), %r10
  cmpq %r10, %rax
  jz intern_full
  movq (%rcx), %r8
  movq 16(%rdi), %r9
  movq %r8, 8(%rsi)
  movq %rax, 16(%rsi)
  movq %rsi, (%rcx)
  movq %rsi, (%r9,%rax)
  movq %rax, %r10
  addq $8, %r10
  movq %r10, 24(%rdi)
  ret
intern_full:
  movq $0, %rax
  ret
