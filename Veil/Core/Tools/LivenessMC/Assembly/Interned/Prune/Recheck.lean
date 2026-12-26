import Lasso.InternNat.Check

/-! Compare the stateful restricted passes with the shipped pruneLoopM.
Rows are generated only on a call to expand or kept expansion. -/
open Lasso Lasso.InternNat

private def draw (x : Nat) := (x * 1103515245 + 12345) % 2147483648

private def spec (n : Nat) : CompiledSpec Nat Nat :=
  let o (i : Nat) : StreettOption Nat := ⟨fun l => l.testBit i, #[fun _ => true]⟩
  CompiledSpec.of {
    numMarks := n
    regionSuccs := fun _ _ => #[]
    regionMarks := fun _ _ _ => ∅
    conjuncts := #[#[o 0,o 1],#[o 2,o 3]]
    regionExpand_coherent := fun _ => derivedExpand_coherent _ _
  }

private def generate (seed n k : Nat) (order : Array Nat) (keep : Nat → Bool) (v : Nat) :
    Expansion Nat × Array Nat :=
  let x := draw (seed * 131 + v)
  let xs := ((List.range (x / 8 % 6)).map fun i => Nat.repeat draw (i + 1) x).toArray
  let ys := xs.filter fun y => keep (y / 16384 % 256)
  let succ := ys.map fun y => y / 256 % n
  let marks := ys.map fun y => Std.HashSet.ofList ((List.range k).filter (y / 16).testBit)
  let opts := ys.map fun y => y / 16384 % 256
  let region := (List.range 4).foldl (fun r i => if keep (15 - 2^i) then r else r ||| (1 <<< i)) 0
  (⟨(succ, marks, opts), by simp [succ, marks]⟩, (order.push region).push v)

private def mask (vs : List Nat) := vs.foldl (fun m i => m ||| (1 <<< i)) 0

def trial (seed : Nat) : IO Unit := do
  let n := 1 + seed % 47
  let k := seed / 7 % 4
  let roots := if seed % 12 == 0 then [] else [0,n/2,0,n-1,draw seed % n]
  let cs := spec k
  let gen := generate seed n k
  let some (found, aux, order) := streettRunM cs 0 (fun m => gen m (fun _ => true)) roots #[]
    | throw <| IO.userError s!"unexpected divergence at {seed}"
  let count := aux.live.size + aux.dead.size
  let (result,total,trace) ← match found with
    | some (anchor, _) =>
      pure (some (anchor,aux.witness,aux.witnessSuccs,aux.witnessOpts,0),count,order)
    | none => do
      let some (res,total,trace) := pruneLoopM cs (fun m keep p =>
          let (row, m') := gen m keep p
          (row.val, m')) count aux.pending.toList order
        | throw <| IO.userError s!"pruning diverged at {seed}"
      pure (res.map (fun (a,w,s,o,c) => (a,w,s,o,c.regions)),total,trace)
  let mut output := #[seed,count,total] ++ trace
  if let some (anchor,wit,rows,opts,commit) := result then
    output := output ++ #[103,anchor,commit,mask opts.toList]
    for q in wit, row in rows do output := (output.push 105).push q ++ row
  IO.println <| String.intercalate " " (output.toList.map toString)

def main (args : List String) : IO Unit := do
  for seed in [:((args.head?.bind String.toNat?).getD 1024)] do trial seed
