module

@[expose] public section

namespace CachedMapShard

/-- The upper 16 bits of a 64-bit multiplicative hash. -/
def slot (h : BitVec 64) : BitVec 64 := (h * 0x9e3779b97f4a7c15) >>> 48

theorem slot_lt (h : BitVec 64) : (slot h).toNat < 65536 := by
  rw [slot, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]
  exact BitVec.isLt _

end CachedMapShard
