  cmpq $800000000, %r9
  ja lace_invalid
  cmpq $0, %r10
  jz lace_toggle
  cmpq $1, %r10
  jz lace_rotate
lace_end:
  movq $0, %rax
  jmp lace_accept
lace_invalid:
  movq $1, %rax
  jmp lace_accept
lace_toggle:
  leaq -8(%r9), %rax
  xorq $8, %rax
  addq $8, %rax
  jmp lace_accept
lace_rotate:
  leaq -8(%r9), %rax
  movq %rax, %r11
  shlq $1, %rax
  andq $1073741808, %rax
  shrq $26, %r11
  andq $8, %r11
  orq %r11, %rax
  cmpq $800000000, %rax
  jae lace_end
  addq $8, %rax
  jmp lace_accept
