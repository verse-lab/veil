# uint64_t paxos_maps(const Slot *src, size_t count, const Msg *operation, Slot *dst)
paxos_maps:
  movq $1, %rax
maps_loop:
  cmpq $0, %rsi
  jz maps_done
  movq (%rdi), %r8
  movq (%rdx), %r9
  cmpq $0, %r9
  jz maps_reset
  movq 16(%rdx), %r10
  cmpq %r10, %r8
  jnz maps_copy
  cmpq $4, %r9
  jz maps_vote
  cmpq $3, %r9
  jnz maps_copy
maps_promise:
  movq 8(%rdx), %r9
  jmp maps_old
maps_copy:
  movq 8(%rdi), %r9
maps_old:
  movq 16(%rdi), %r10
  movq 24(%rdi), %r11
  jmp maps_check
maps_reset:
  movq $0, %r9
  movq $0, %r10
  jmp maps_value
maps_vote:
  movq 8(%rdx), %r9
  movq %r9, %r10
maps_value:
  movq 32(%rdx), %r11
maps_check:
  cmpq %r10, %r9
  js maps_bad
  jmp maps_store
maps_bad:
  movq $0, %rax
maps_store:
  movq %r8, (%rcx)
  movq %r9, 8(%rcx)
  movq %r10, 16(%rcx)
  movq %r11, 24(%rcx)
  addq $32, %rdi
  addq $32, %rcx
  subq $1, %rsi
  jmp maps_loop
maps_done:
  ret
