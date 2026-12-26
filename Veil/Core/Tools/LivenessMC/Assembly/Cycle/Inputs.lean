import Witness

/-! The host needs only the requested properties and their ordered initial keys.
It does not evaluate the transition relation or the search. -/

def main : IO Unit := do
  let maxOffset := (Submission.capacity - 1) / 8 * 8
  for p in LassoTarget.model.properties do
    let roots := (Submission.roots p.name).map (·.toNat)
    IO.println (Lean.toJson (p.name.toString, maxOffset, roots)).compress
