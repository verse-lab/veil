import Lasso.InternNat.Check

/-! Timed boundary: compiled streettRunM plus all required pruneLoopM
passes, stopping at the accepting component or exhaustion. -/
open Lasso Lasso.InternNat

private def spec : CompiledSpec Nat Nat :=
  let o (i : Nat) : StreettOption Nat := ⟨fun l => l.testBit i, #[fun _ => true]⟩
  CompiledSpec.of {
    numMarks := 0
    regionSuccs := fun _ _ => #[]
    regionMarks := fun _ _ _ => ∅
    conjuncts := #[#[o 0,o 1],#[o 2,o 3]]
    regionExpand_coherent := fun _ => derivedExpand_coherent _ _
  }

@[inline] private def generate (mode n : Nat) (digest : UInt64) (keep : Nat → Bool) (q : Nat) :
    Expansion Nat × UInt64 :=
  let next := if q+1 == n then 0 else q+1
  let a := (q * 12347 + 17) % n
  let b := (q * 6271 + 1) % n
  let r : Array (Nat × Nat) :=
    match mode with
    | 0 => #[(q+1, 15), (q+7, 15), (q+97, 15)] |>.filter fun x => x.1 < n
    | 1 => #[(next, 15), (a, 15), (b, 15)]
    | 2 => #[(next, 15), (a, 12), (b, 3)]
    | _ => #[(next, if q % 2 == 0 then 5 else 10)]
  let xs := r.filter fun x => keep x.2
  let targets := xs.map Prod.fst
  let labels : Array (Std.HashSet Nat) := Array.replicate xs.size ∅
  let options := xs.map fun x => x.2 * 17
  (⟨(targets, labels, options), by simp [labels, targets]⟩,
    digest * 1000003 + q.toUInt64 * 8 + xs.size.toUInt64)

structure Result where
  first : Nat
  explored : Nat
  digest : UInt64
  anchor : Nat := 0
  members : Nat := 0
  committed : Nat := 0
  options : Nat := 0

private def bits (is : Array Nat) := is.foldl (fun m i => m ||| (1 <<< i)) 0

@[noinline] private def run (mode n : Nat) : Option Result := do
  let gen := generate mode n
  let (found, aux, digest) ← streettRunM spec 0 (fun m => gen m (fun _ => true)) [0] 0
  let count := aux.live.size + aux.dead.size
  if let some (q, _) := found then
    return ⟨count,count,digest,q+1,aux.witness.size,0,bits aux.witnessOpts⟩
  let (ans,total,digest) ← pruneLoopM spec (fun m keep p =>
      let (row, m') := gen m keep p
      (row.val, m')) count aux.pending.toList digest
  if let some (q,w,_,o,c) := ans then
    return ⟨count,total,digest,q+1,w.size,c.regions,bits o⟩
  return {first := count, explored := total, digest}

def main (args : List String) : IO Unit := do
  let [mode,n] := args.map String.toNat! | throw <| IO.userError "expected mode and size"
  if n == 0 || mode > 3 then throw <| IO.userError "invalid graph"
  let start ← IO.monoNanosNow
  let some r := run mode n | throw <| IO.userError "search diverged"
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{elapsed} {r.first} {r.explored} {r.digest} {r.anchor} {r.members} {r.committed} {r.options}"
