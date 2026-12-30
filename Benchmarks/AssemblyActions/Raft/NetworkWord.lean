module

@[expose] public section

namespace RaftTimeout

/-- Zero means disabled. A positive result is the updated multiplicity
plus one, so even dropping the last copy gives an explicit update. -/
def network (duplicate k : BitVec 64) : BitVec 64 :=
  if duplicate = 1 then (if k = 1 then 3 else 0) else k

end RaftTimeout
