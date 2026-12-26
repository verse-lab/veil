  cmpq $0, %rsi
  jz pulse_toggle
  cmpq $1, %rsi
  jz pulse_idle
  movq $0, %rax
  ret
pulse_toggle:
  movq %rdi, %rax
  xorq $1, %rax
  ret
pulse_idle:
  movq %rdi, %rax
  addq $2, %rax
  ret
