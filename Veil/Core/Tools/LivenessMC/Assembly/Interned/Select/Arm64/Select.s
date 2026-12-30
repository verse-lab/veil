// (packed spec, option count, conjunct count, committed, alive, seen)
// Returns (option mask, remaining conjuncts). A nonzero count means failure.
lasso_select:
  mov x6, xzr
select_live:
  cbz x1, select_ready
  ldr x7, [x0]
  and x8, x7, x5
  eor x8, x8, x7
  cbnz x8, select_skip
  ldr x8, [x0, #8]
  orr x6, x6, x8
select_skip:
  add x0, x0, #16
  sub x1, x1, #1
  b select_live
select_ready:
  and x4, x4, x6
  mov x9, xzr
select_group:
  cbz x2, select_done
  ldr x7, [x0]
  and x5, x7, x4
  cbz x5, select_fail
  and x1, x5, x3
  cbz x1, select_choose
  mov x5, x1
select_choose:
  sub x1, xzr, x5
  and x1, x1, x5
  orr x9, x9, x1
  add x0, x0, #8
  sub x2, x2, #1
  b select_group
select_fail:
  mov x9, xzr
  and x3, x3, x7
  cbnz x3, select_done
  and x9, x7, x6
select_done:
  mov x0, x9
  mov x1, x2
  ret
