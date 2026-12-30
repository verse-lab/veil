import Lasso.SCC.DijkstraSCC

/-! Compare the eager Dijkstra phase against the exact non-interned
DFS of the crossing route. Duplicate successor targets have equal marks. -/
open Lasso

private def draw (x : Nat) := (x * 1103515245 + 12345) % 2147483648

private def mask (vs : List Nat) := vs.foldl (fun m i => m ||| (1 <<< i)) 0

def trial (seed : Nat) : IO Unit := do
  let n := 1 + seed % 47
  let k := seed / 7 % 6
  let starts := if seed % 12 == 0 then [] else [0,n/2,0,n-1,draw seed % n]
  let succ := fun v =>
    let x := draw (seed * 131 + v)
    ((List.range (x / 8 % 7)).map fun i => Nat.repeat draw (i + 1) x / 256 % n).toArray
  let marks := fun u v =>
    let bits := draw (seed * 7 + u * 197 + v) / 16
    Std.HashSet.ofList ((List.range k).filter bits.testBit)
  let expand := fun q =>
    let row := succ q
    (row, row.map (marks q), #[])
  let some (found, a) := genericDFSGo (dijkstraOps k) succ marks expand starts dijkstraInitAux
    | throw <| IO.userError s!"unexpected divergence at {seed}"
  let mut trace := #[seed, a.live.size + a.dead.size, mask a.dead.toList]
  trace := (trace.push 100) ++ a.live
  for r in a.roots do trace := (((trace.push 101).push r.root).push r.acc).push r.entry
  if let some (anchor, stem) := found then
    trace := (((trace.push 102).push anchor ++ stem.toArray).push 103).push (mask (dijkstraSccHint a).toList)
  IO.println <| String.intercalate " " (trace.toList.map toString)

def main (args : List String) : IO Unit := do
  for seed in [:((args.head?.bind String.toNat?).getD 1024)] do trial seed
