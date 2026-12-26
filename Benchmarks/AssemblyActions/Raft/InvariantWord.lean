module

@[expose] public section

namespace RaftTimeout

/-- Check a pair of different servers, or supply zero for the second
role on the diagonal. The shared committed-log flag is checked in both cases. -/
def conflict (ri rj ti tj decrease : BitVec 64) : BitVec 64 :=
  if decrease = 1 ∨ (ri = 2 ∧ rj = 2 ∧ ti = tj) then 1 else 0

end RaftTimeout
