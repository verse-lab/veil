// row, n, low, high, source, target -> {match, edge}
// Null source tests for any edge. Non-null target tests equality.
lasso_probe:
  cbnz x5, probe_equal
  cbz x4, pick_done
  b pick_loop
probe_equal:
  eor x6, x4, x5
  cbnz x6, probe_no
  mov x1, #1
  b pick_done
probe_no:
  mov x1, #0
  b pick_done
