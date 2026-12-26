module

public import OuterBranches
import Std.Tactic.BVDecide

/-! Continuation ABI for branching. Codes 0–3 are terminal. Larger
codes request the next split in order. The count is unchanged if a
witness or fallback has been reported, or unsigned addition overflows. -/

@[expose] public section

namespace GenericLasso.Interned.Outer.Branch
open GenericLace.Native Lasso Lasso.InternNat

def advance (verdict total delta cursor stop : W) : W × W :=
  if verdict ≠ 0 then (verdict, total)
  else if total.uaddOverflow delta then (3, total)
  else (if cursor = stop then 0 else cursor + 1, delta + total)

theorem carry (x y : W) :
    ((((y ^^^ x) &&& (y ^^^ (y+x))) ^^^ x) >>> 63 ≠ 0) ↔ x.uaddOverflow y := by
  bv_decide

theorem carry_msb (x y : W) :
    (((y ^^^ x) &&& (y ^^^ (y+x))) ^^^ x).msb ↔ x.uaddOverflow y := by
  bv_decide

theorem equal (x y : W) : x - y = 0 ↔ x = y := by bv_decide

end GenericLasso.Interned.Outer.Branch
