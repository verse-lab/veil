module

@[expose] public section

namespace RaftTimeout

/-- Return zero when Timeout is unavailable. Otherwise return the new term. -/
def timeout (role term : BitVec 64) : BitVec 64 :=
  if role = 2 ∨ term = 2 then 0 else term + 1

end RaftTimeout
