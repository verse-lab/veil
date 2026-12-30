import Lasso.InternNat.Check

/-! A differential test of the complete Streett pass against the actual interned driver.
The rows are generated on demand, independently on the two sides. -/
open Lasso Lasso.InternNat

private def draw (x : Nat) := (x * 1103515245 + 12345) % 2147483648

private def spec (n : Nat) (fair : Bool) : CompiledSpec Nat Unit :=
  let o : StreettOption Unit := ⟨fun _ => true, #[fun _ => true]⟩
  CompiledSpec.of {
    numMarks := n
    regionSuccs := fun _ _ => #[]
    regionMarks := fun _ _ _ => ∅
    conjuncts := if fair then #[#[o,o],#[o,o]] else #[]
    regionExpand_coherent := fun _ => derivedExpand_coherent _ _
  }

private def generate (seed n k : Nat) (fair : Bool) (order : Array Nat) (v : Nat) :
    Expansion Nat × Array Nat :=
  let x := draw (seed * 131 + v)
  let xs := ((List.range (x / 8 % 6)).map fun i => Nat.repeat draw (i + 1) x).toArray
  let succ := xs.map fun y => y / 256 % n
  let marks := xs.map fun y => Std.HashSet.ofList ((List.range k).filter (y / 16).testBit)
  let opts := if fair then xs.map fun y => y / 16384 % 256 else #[]
  (⟨(succ, marks, opts), by simp [succ, marks]⟩, order.push v)

private def mask (vs : List Nat) := vs.foldl (fun m i => m ||| (1 <<< i)) 0

def trial (seed : Nat) : IO Unit := do
  let n := 1 + seed % 47
  let k := seed / 7 % 4
  let fair := seed % 3 != 0
  let committed := if fair then seed / 29 % 16 else 0
  let roots := if seed % 12 == 0 then [] else [0,n/2,0,n-1,draw seed % n]
  let some (found, aux, order) := streettRunM (spec k fair) committed (generate seed n k fair) roots #[]
    | throw <| IO.userError s!"unexpected divergence at {seed}"
  let mut trace := #[seed]
  -- Pending candidates are emitted at component closure, between expansions.
  -- Compare their order separately from expansion order.
  for v in order do trace := (trace.push 100).push v
  for c in aux.pending do trace := ((trace.push 101).push (mask c.states.toList)).push c.regions
  trace := ((trace.push 102).push (aux.live.size + aux.dead.size)).push (mask aux.dead.toList)
  if let some (anchor, stem) := found then
    trace := (((trace.push 103).push anchor ++ stem.toArray).push 104).push (mask aux.witnessOpts.toList)
    for v in aux.witness, row in aux.witnessSuccs do trace := (trace.push 105).push v ++ row
  IO.println <| String.intercalate " " (trace.toList.map toString)

def main (args : List String) : IO Unit := do
  for seed in [:((args.head?.bind String.toNat?).getD 1024)] do trial seed
