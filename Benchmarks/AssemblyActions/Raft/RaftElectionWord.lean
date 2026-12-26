module

@[expose] public section

namespace RaftTimeout

/-- Zero means no action. The message count saturates at two. -/
def requestVote (role count : BitVec 64) : BitVec 64 :=
  if role = 1 then (if count = 0 then 1 else 2) else 0

/-- Zero means no action. Two encodes the new role, Leader. -/
def becomeLeader (role granted servers : BitVec 64) : BitVec 64 :=
  if role = 1 ∧ servers >>> 1 < granted then 2 else 0

end RaftTimeout
