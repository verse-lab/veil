import Lasso.SCC.WitnessExtraction

/-! The search harness receives the seed, root order and dimensions only.
It generates every requested edge row in the binary during reconstruction. -/
open Lasso

private def draw (x : Nat) := (x * 1103515245 + 12345) % 2147483648

private def row (seed n a : Nat) : Array Nat :=
  let v := draw (seed * 131 + a)
  ((List.range (v / 8 % 7)).map fun i => Nat.repeat draw (i + 1) v / 256 % n).toArray

private def labels (seed k a b : Nat) : Std.HashSet Nat :=
  let v := draw (seed * 47 + a * 211 + b)
  Std.HashSet.ofList <| (List.range k).filter (fun i => (draw (v+i*11) / 256 % 5) == 1)

def main (args : List String) : IO Unit := do
  for seed in [:((args.head?.bind String.toNat?).getD 1024)] do
    let n := 1 + seed % 23
    let k := #[0,1,2,7,0,63,64,65,127,128][seed / 3 % 10]!
    let anchor := draw seed / 64 % n
    let domain := Std.HashSet.ofList (List.range n)
    let cycle := stitchCycleAt domain (row seed n) (labels seed k) k anchor
    let params := [seed,n,k,anchor] ++ domain.toList
    IO.println <| String.intercalate " " (params.map toString) ++ "|" ++
      String.intercalate " " (cycle.map toString)
