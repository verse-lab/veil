module

public import Spec
public import Veil.Util.CachedMapShard

public section

namespace CachedMapShard

/-- The slot computed by the generic Lean shard matches the native specification. -/
theorem index_eq (h : UInt64) : index h = (slot h.toBitVec).toNat := by
  rw [index, slot, UInt64.toNat_shiftRight, BitVec.toNat_ushiftRight]
  rfl

theorem index_lt (h : UInt64) : index h < 65536 :=
  (index_eq h).symm ▸ slot_lt h.toBitVec

end CachedMapShard
