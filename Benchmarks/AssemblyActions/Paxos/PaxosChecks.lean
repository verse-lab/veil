module

@[expose] public section
namespace PaxosChecks

/-- Check distinct chosen values and the vote/promise order at one acceptor.
The right flag is zero for equal values. -/
def safe (leftChosen rightChosen voted promised : BitVec 64) : BitVec 64 :=
  if (leftChosen = 0 ∨ rightChosen = 0) ∧ voted ≤ promised then 1 else 0

end PaxosChecks
