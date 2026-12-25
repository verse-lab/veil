module

@[expose] public section

namespace ActionCodegen

/-- A packed guarded assignment. The reserved all-ones word denotes no successor. -/
def step (g v w b x : BitVec 64) : BitVec 64 :=
  if (x &&& g) = v then (x &&& w) ||| b else 0xffffffffffffffff

end ActionCodegen
