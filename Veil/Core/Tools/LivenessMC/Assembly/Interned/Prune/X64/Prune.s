# Insert one pending SCC before the older queue. Keep one node for
# all uncommitted options and return the new tail link.
lasso_offer:
  movq %rdi, %rax
  movq %rdx, %r8
  andq %rcx, %r8
  xorq %r8, %rcx
  jz offer_done
  movq (%rdi), %r9
  movq %r9, (%rsi)
  movq %rdx, 8(%rsi)
  movq %rcx, 16(%rsi)
  movq %rsi, (%rdi)
  movq %rsi, %rax
offer_done:
  ret

# Pop the lowest outstanding bit. The node stays at the head until
# its last option, so sibling candidates share the saved component.
lasso_next:
  movq (%rdi), %rax
  xorq %rdx, %rdx
  cmpq $0, %rax
  jz next_done
  movq 16(%rax), %rcx
  movq 8(%rax), %rsi
  subq %rcx, %rdx
  andq %rcx, %rdx
  xorq %rdx, %rcx
  movq %rcx, 16(%rax)
  jnz next_region
  movq (%rax), %r8
  movq %r8, (%rdi)
next_region:
  orq %rsi, %rdx
next_done:
  ret
