module

@[expose] public section
namespace PaxosPrepare

/-- A new prepare is enabled exactly for an unused, non-sentinel ballot. -/
def prepare (present b : BitVec 64) : BitVec 64 :=
  if present = 0 ∧ b ≠ 0 then 1 else 0

end PaxosPrepare
