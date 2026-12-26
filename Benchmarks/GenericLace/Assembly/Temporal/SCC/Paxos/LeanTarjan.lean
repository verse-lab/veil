module

import Lasso.SCC.TarjanSCC
meta import Veil.Frontend.DSL.Module.Util.ForModelChecker

-- The native benchmark links the transitive runtime imports of this module.
run_meta do
  if let some path ← IO.getEnv "PAXOS_IMPORTS" then
    let imports ← Veil.ModelChecker.Compilation.executionImports (← Lean.getEnv)
    IO.FS.writeFile path (Lean.toJson imports).compress

-- The benchmark fixes the ballot count and property once per process.
@[extern "paxos_edge"] opaque edge (vertex cursor : UInt64) : UInt64

private abbrev Marks := Std.HashSet Nat
private abbrev Expansion := Array UInt64 × Array Marks × Array Nat

-- Traverse the same cursor stream as the two assembly engines, including
-- repeated targets. Bit 27 indicates that the single acceptance mark is absent.
private partial def expandFrom (v cursor : UInt64) (xs : Array UInt64)
    (marks : Array Marks) : Expansion :=
  let e := edge v cursor
  if e == 0 then (xs, marks, #[])
  else
    let m : Marks := if e &&& 0x8000000 == 0 then {0} else {}
    expandFrom v (cursor + 1) (xs.push (e &&& 0x7ffffff)) (marks.push m)

private def expand (v : UInt64) : Expansion := expandFrom v 0 #[] #[]

-- Parallel edges of this product agree on the mark. Lasso uses this
-- accessor to reconstruct the witness after finding an accepting SCC.
private def edgeMarks (s t : UInt64) : Marks :=
  let (xs, ms, _) := expand s
  ms[xs.idxOf t]?.getD {}

@[export lean_paxos_tarjan]
def checkPaxos (root : UInt64) : UInt64 :=
  match Lasso.tarjanCheck (fun s => (expand s).1) [root] edgeMarks expand 1 with
  | .empty n => n.toUInt64
  -- Preserve the witness computation even under whole-program optimization.
  | .nonEmpty stem loop => ((1 : UInt64) <<< 63) ||| (stem.length + loop.length - 1).toUInt64

@[extern "lean_paxos_bench"] opaque bench (ballots votes samples : UInt64) : IO Unit

public def main (args : List String) : IO Unit := do
  let [n, votes, samples] := args.map (·.toNat?.getD 0) | throw <| IO.userError "expected ballots votes samples"
  bench n.toUInt64 votes.toUInt64 samples.toUInt64
