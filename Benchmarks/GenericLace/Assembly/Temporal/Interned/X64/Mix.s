  # OR the marks, then clear differing bits in the region mask.
  movq %rdi, %rax
  orq %rsi, %rax
  xorq %rsi, %rdi
  andq %rdx, %rdi
  xorq %rdi, %rax
  ret
