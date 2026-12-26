module

public import ScanFrame

@[expose] public section

namespace GenericLasso.Interned.Scan
open GenericLace.Native Std.ExtHashMap

/-- Header fields used at pass_scan. Successor rows survive nested calls.
The end address is the pass's next free edge, giving the length without
adding up the lengths of individual rows. -/
def Region (ctx frame base : W) (lo n : Nat) (es : List Edge) (m : Mem 64) : Prop :=
  Cell (frame + 32) base m ∧
  Cell (ctx + 72) (base + .ofNat 64 (es.length * 16)) m ∧
  Cell (frame + 64) (.ofNat 64 lo) m ∧
  Cell (ctx + 144) (.ofNat 64 ((1 <<< n) - 1)) m ∧
  Cell (ctx + 120) (.ofNat 64 n) m ∧
  Readable m base es

theorem count (base : W) (n : Nat) (small : n < 2 ^ 60) :
    (base + BitVec.ofNat 64 (n * 16) - base) >>> 4 = BitVec.ofNat 64 n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]
  omega

end GenericLasso.Interned.Scan
