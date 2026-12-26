import Witness

open Lean LassoTarget

/-- Only the counterexample path crosses back into Lean. No model search
or successor enumeration is needed to read a witness. -/
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let (index, keys) ← IO.ofExcept (Json.parse input >>= fromJson? (α := Nat × List Nat))
  let some p := model.properties[index]? | throw (IO.userError "unknown property")
  let some (stem, loop) := Submission.witness p.name (keys.map (BitVec.ofNat 64))
    | throw (IO.userError "counterexample path did not decode")
  letI := model.stateJson
  IO.println (Json.mkObj [("stem", toJson stem), ("loop", toJson loop)]).compress
