import Veil.Core.Tools.LivenessMC.Assembly.Rows

/-!
Run against the shared library built from emit.py. Compare the complete
product witness before the command projects it onto Veil states.
-/

open Lasso Veil.LivenessMC.Assembly
@[extern "veil_lasso_interned"] opaque native : Invoke

private def draw (x : Nat) := (x * 1103515245 + 12345) % 2147483648

-- The first three atoms label edges. The other four label states.
private def step (seed n q : Nat) : Array (LStep Nat Nat) × Std.HashSet Nat :=
  let v := draw (seed * 131 + q)
  let r := ((List.range (v / 8 % 6)).map fun i => Nat.repeat draw (i + 1) v).toArray
  (r.map (fun k => (Std.HashSet.ofList ((List.range 3).filter (k/16).testBit), k/256%n)),
   Std.HashSet.ofList (((List.range 4).filter (v/32).testBit).map (·+3)))

private def formulas : Array (Formula Nat) :=
  let f (i : Nat) := Formula.eventually (.always (.atom i))
  let g (i : Nat) := Formula.always (.eventually (.atom i))
  #[.tt, .ff, .atom 0, .atom 5, .always (.atom 0), .eventually (.atom 0),
    f 0, g 0, f 3, g 3, .implies (g 0) (g 2), .implies (f 0) (g 2),
    .implies (f 3) (g 0), .implies (f 4) (g 6), .implies (f 1) (g 1),
    .implies (.or (f 0) (g 1)) (g 2), .implies (.or (f 3) (g 4)) (g 5),
    .implies (.or (f 4) (g 1)) (g 5), .implies (.and (f 3) (g 0)) (g 1),
    .and (f 3) (g 2), .or (g 0) (f 2), .until (.atom 4) (f 5), .next (.atom 1),
    .always (.implies (.atom 3) (.eventually (.atom 0))),
    .implies (.and (g 1) (f 0)) (.eventually (.atom 2)),
    .implies (.or (f 4) (g 3)) (g 5), .implies (.or (f 4) (g 2)) (g 6),
    .implies (.or (f 4) (f 5)) (g 6)]

private def same : EmptinessResult (Nat × Nat) → EmptinessResult (Nat × Nat) → Bool
  | .empty n, .empty m => n == m
  | .nonEmpty s l, .nonEmpty t r => s == t && l == r
  | _, _ => false

-- Exercise arbitrary bit patterns and verify that the bridge refuses a
-- partial word before interpreting it as an empty successor row.
private def checkPacking (invoke : Invoke) : IO Unit := do
  let hash : UInt64 := 0x7ff0000000000001
  let property : UInt64 := 0xffffffffffffffff
  let config := #[4, 1, 2, 0, 0, 0, 0, 0, property, hash]
  let row := #[0, property, hash, 0, 0].foldl Rows.pushWord (ByteArray.emptyWithCapacity 40)
  unless row.size == 40 && row.extract 16 24 == ⟨#[1,0,0,0,0,0,240,127]⟩ do
    throw <| IO.userError "Lasso changed a 64-bit successor field"
  let extended := Rows.pushWord row 0xffffffffffffffff
  unless extended.size == 48 && extended.extract 0 40 == row &&
      (extended.extract 40 48).toUInt64LE! == 0xffffffffffffffff do
    throw <| IO.userError "Growing a shared Lasso row changed its contents"
  let answer ← invoke config fun request => do
    unless request.size == 32 && Rows.readWord request 0 == 0 &&
        Rows.readWord request 1 == 0 && Rows.readWord request 2 == property &&
        Rows.readWord request 3 == 0 && Rows.readWord request 4 == 0 &&
        Rows.readWord request (2^64) == 0 do
      throw <| IO.userError "Lasso changed a packed expansion request"
    return row
  unless answer == #[0, 1] do throw <| IO.userError "Lasso lost a packed successor"
  if let .ok _ ← (invoke config fun _ => pure (row.push 0)).toBaseIO then
    throw <| IO.userError "Lasso accepted a partial successor word"

-- Each root stutters. State 0 gets system ID 256, on the second page.
-- It violates X p and appears at three different automaton states in the stem.
private def checkPairs : IO Unit := do
  let roots := (List.range 257).reverse
  let φ : Formula Nat := .next (.atom 0)
  let stutter : LSys.StepFn Nat Nat := fun s => (#[(∅, s)], if s == 0 then ∅ else {0})
  let isEdge := fun _ : Nat => false
  let expanded ← IO.mkRef (#[] : Array UInt64)
  let invoke : Invoke := fun config cb => native config fun request => do
    unless config[0]! == 4 do throw <| IO.userError "Expected direct pair queries"
    if Rows.readWord request 0 == 0 && Rows.readWord request 1 == 256 then
      expanded.modify (·.push (Rows.readWord request 2))
    cb request
  let expected := InternNat.checkFair φ roots stutter isEdge
  let actual ← Veil.LivenessMC.Assembly.checkFair invoke φ roots stutter isEdge
  unless same expected actual && (← expanded.get) == #[0, 1, 2] do
    throw <| IO.userError "Lasso lost a product state or changed the stuttering witness"

def main : IO Unit := do
  checkPacking native
  checkPairs
  let mut crossing := 0
  let rechecked ← IO.mkRef 0
  let invoke : Invoke := fun config cb => native config fun request => do
    -- A component snapshot with a nonzero restriction comes from a recheck.
    if Rows.readWord request 0 == 1 && Rows.readWord request 1 != 0 then rechecked.modify (· + 1)
    cb request
  let seeds := 160
  for seed in [:seeds] do
    let n := seed % 50 + 1
    let roots := if seed%8 == 3 then [] else if seed%3 == 0 then [0,n/2,0,n-1] else [0]
    for φ in formulas do
      let edge := fun i => decide (i < 3)
      if !InternNat.pruneApplicableNat edge φ then crossing := crossing + 1
      let expected := InternNat.checkFair φ roots (step seed n) edge
      let actual ← Veil.LivenessMC.Assembly.checkFair invoke φ roots (step seed n) edge
      unless same expected actual do
        throw <| IO.userError s!"Lasso result mismatch on seed {seed}, formula {φ}"
  let count := seeds * formulas.size
  unless crossing > 0 && crossing < count && (← rechecked.get) > 0 do
    throw <| IO.userError "Expected both fairness routes and at least one successful recheck"
  IO.println s!"{count} exact matches, {crossing} crossing cases, {← rechecked.get} recheck hits"
