  // OR the marks, then clear differing bits in the region mask.
  eor x3, x0, x1
  orr x0, x0, x1
  and x3, x3, x2
  eor x0, x0, x3
  ret
