module

@[expose] public section
namespace PaxosPropose

/-- Decide whether the given responses allow proposing a candidate value.
A quorum must be covered. If any response reports a prior vote, one of
the responses with the largest ballot must name the candidate value. -/
def accept (covered greatest matched b : BitVec 64) : BitVec 64 :=
  if covered ≠ 0 ∧ (greatest = 0 ∨ (greatest < b ∧ matched ≠ 0)) then 1 else 0

end PaxosPropose
