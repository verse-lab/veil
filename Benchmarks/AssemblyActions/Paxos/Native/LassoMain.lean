import LassoModel

private def parameter (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw <| IO.userError s!"Invalid parameter {s}"
  unless n.toUInt64.toNat == n do throw <| IO.userError s!"Parameter exceeds UInt64 {s}"
  return n.toUInt64

def main (args : List String) : IO Unit := do
  let leanSearch := args.head? == some "--lean-search"
  let [a, v, n] := if leanSearch then args.drop 1 else args
    | throw <| IO.userError "Usage: LassoMain [--lean-search] acceptors values maxBallot"
  let start ← IO.monoNanosNow
  let result ← Paxos.LassoModel.check (← parameter a) (← parameter v) (← parameter n) leanSearch
  let elapsed := (← IO.monoNanosNow) - start
  match result with
  | .empty count =>
    IO.println <| Lean.Json.compress <| Lean.Json.mkObj [
      ("result", "no_violation_found"), ("explored_states", Lean.toJson count),
      ("timing", Lean.Json.mkObj [("search_ns", Lean.toJson elapsed)])]
  | .nonEmpty stem loop =>
    throw <| IO.userError s!"TypeOK violated with stem length {stem.length} and loop length {loop.length}"
