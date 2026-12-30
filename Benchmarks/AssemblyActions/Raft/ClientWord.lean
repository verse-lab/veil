module

@[expose] public section

namespace RaftTimeout

/-- The next client request number. Zero means no request is possible. -/
def client (role next limit : BitVec 64) : BitVec 64 :=
  if role = 2 ∧ next < limit then next + 1 else 0

end RaftTimeout
