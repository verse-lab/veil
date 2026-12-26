raft_history:
  jmp history_scan
history_scan:
  cmpq $0, %rcx
  jz history_insert
  movq (%rdx), %r10
  movq 8(%rdx), %r9
  movq $0, %r8
history_compare:
  cmpq %rsi, %r8
  jz history_end
history_right:
  cmpq %r9, %r8
  jz history_next
history_word:
  movq %r8, %r11
  shlq $3, %r11
  addq %rdi, %r11
  movq (%r11), %r11
  movq %r8, %rax
  shlq $3, %rax
  addq %r10, %rax
  movq (%rax), %rax
  cmpq %rax, %r11
  js history_insert
  jnz history_next
  addq $1, %r8
  jmp history_compare
history_end:
  cmpq %r9, %r8
  jnz history_insert
  movq $0, %rax
  jmp history_finish
history_next:
  addq $16, %rdx
  subq $1, %rcx
  jmp history_scan
history_insert:
  movq $1, %rax
history_finish:
  movq %rcx, %rdx
  ret
