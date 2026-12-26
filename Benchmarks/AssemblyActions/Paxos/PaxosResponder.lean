module

@[expose] public section
namespace PaxosResponder

/-- The selected message triggers a promise or a vote.
The input tag is one for a 1a, two for a 2a, and zero otherwise. -/
def enabled (stage tag ballot maximum : BitVec 64) : BitVec 64 :=
  if stage = 1 ∧ tag = 1 ∧ maximum < ballot then 1
  else if stage = 2 ∧ tag = 2 ∧ maximum ≤ ballot then 1
  else 0

end PaxosResponder
