  cmpq $0, %rsi
  jz rotor_tick
  movq $0, %rax
  ret
rotor_tick:
  xorq $1, %rdi
  movq %rdi, %rax
  ret
