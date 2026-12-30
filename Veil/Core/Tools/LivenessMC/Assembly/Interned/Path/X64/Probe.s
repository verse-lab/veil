# row, n, low, high, source, target -> {match, edge}
# Null source tests for any edge. Non-null target tests equality.
lasso_probe:
  cmpq $0, %r9
  jne probe_equal
  cmpq $0, %r8
  je pick_done
  jmp pick_loop
probe_equal:
  cmpq %r9, %r8
  jne probe_no
  movq $1, %rsi
  jmp pick_done
probe_no:
  movq $0, %rsi
  jmp pick_done
