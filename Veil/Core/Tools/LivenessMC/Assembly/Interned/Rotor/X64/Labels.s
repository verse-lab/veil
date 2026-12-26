  # State queries are zero for high and two for readyHigh.
  cmpq $0, %rsi
  jz rotor_high
  cmpq $2, %rsi
  jz rotor_both
rotor_empty:
  movq $0, %rax
  ret
rotor_high:
  movq %rdi, %rax
  andq $1, %rax
  ret
rotor_both:
  movq %rdi, %rax
  andq $3, %rax
  cmpq $3, %rax
  jnz rotor_empty
  movq $1, %rax
  ret
