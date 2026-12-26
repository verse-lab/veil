vote_loop:
  cmpq $0, %r8
  jz vote_absent
  movq (%rsi), %r9
  movq (%rcx), %r10
  xorq %r10, %r9
  movq 8(%rsi), %r10
  movq 8(%rcx), %r11
  xorq %r11, %r10
  orq %r10, %r9
  movq 16(%rsi), %r10
  movq 16(%rcx), %r11
  xorq %r11, %r10
  orq %r10, %r9
  movq 24(%rsi), %r10
  movq 24(%rcx), %r11
  xorq %r11, %r10
  orq %r10, %r9
  movq 32(%rsi), %r10
  movq 32(%rcx), %r11
  xorq %r11, %r10
  orq %r10, %r9
  cmpq $0, %r9
  jz vote_present
  addq $40, %rcx
  subq $1, %r8
  jmp vote_loop
vote_present:
  movq $2, %rax
  ret
vote_absent:
  movq $1, %rax
  ret
vote_disabled:
  movq $0, %rax
  ret
