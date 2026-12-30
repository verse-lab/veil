# roots, n, stem, stem_end, loop, loop_end
lasso_shape:
  cmpq %rcx, %rdx
  je shape_bad
  cmpq %r9, %r8
  je shape_bad
  subq $8, %rcx
  movq (%rcx), %r10
  movq (%r8), %r11
  cmpq %r11, %r10
  jne shape_bad
  movq (%rdx), %rdx
shape_roots:
  cmpq $0, %rsi
  je shape_bad
  movq (%rdi), %r10
  cmpq %rdx, %r10
  je shape_yes
  addq $8, %rdi
  subq $1, %rsi
  jmp shape_roots
shape_yes:
  movq $1, %rsi
  jmp pick_done
shape_bad:
  movq $0, %rsi
  jmp pick_done
