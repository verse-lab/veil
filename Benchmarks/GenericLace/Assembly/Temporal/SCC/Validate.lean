import Witness
import SccCertificate

open GenericLasso.SCC LassoTarget Lean

/-- Only print judgments accepted by the checked certificate reader. -/
def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let [i, v, rows, keys] ← IO.ofExcept (Json.parse input >>= fromJson? (α := List Json))
    | throw (IO.userError "malformed SCC output")
  let index ← IO.ofExcept (fromJson? (α := Nat) i)
  let anchor ← IO.ofExcept (fromJson? (α := Nat) v)
  let entries ← IO.ofExcept (fromJson? (α := List (List Nat)) rows)
  let path ← IO.ofExcept (fromJson? (α := List Nat) keys)
  let some p := model.properties[index]? | throw (IO.userError "unknown property")
  let mut table : Table := Array.replicate 4096 (0, 0)
  for row in entries do
    let [x, rank, missing] := row | throw (IO.userError "malformed rank row")
    if x == 0 || x >= table.size || rank == 0 || missing >= 16 || (table[x]?.getD (0, 0)).1 != 0 then
      throw (IO.userError "malformed rank certificate")
    table := table.set! x (rank, .ofNat 4 missing)
  let walk := path.map (BitVec.ofNat 64)
  let some ans := report Submission.view Submission.next (Submission.roots p.name)
      p.name (.ofNat 64 anchor) table walk
    | throw (IO.userError "SCC certificate rejected")
  letI := model.stateJson
  let fields := match ans with
    | .empty n => [("verdict", toJson "holds"), ("vertices", toJson n)]
    | .nonEmpty stem loop => [("verdict", toJson "fails"), ("stem", toJson stem), ("loop", toJson loop)]
  IO.println (Json.mkObj (("property", toJson p.name.toString) :: fields)).compress
