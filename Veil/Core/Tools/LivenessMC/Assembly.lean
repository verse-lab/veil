module

public import Veil.Core.Tools.LivenessMC.Runtime

/-!
Run the linear-space SCC search over the compiled Veil system and the TGBA
for the negated temporal property. Only visited product vertices are interned.
The native code can ask for a row again after returning from a child.
-/

public section

namespace Veil.LivenessMC.Assembly
open Lean ModelChecker Lasso

/-- The caller links this hook only into assembly-mode executables.
Inputs are root keys and a callback producing one array of packed edges.
Outputs are empty on success, or stem and loop arrays of vertex keys. -/
abbrev Bridge := Array UInt64 → (UInt64 → IO (Array UInt64)) → IO (Array UInt64 × Array UInt64)

private def key (id : Nat) : UInt64 := (id + 1).toUInt64 <<< 3

private def overflow := "Lasso assembly exhausted the 24-bit product vertex space (16,777,215 vertices). Use #temporal_check without assembly for larger products."

/-- Native edges have four bits for missing marks. For larger acceptance
conditions the product tracks one pending mark and completes a round
only after all marks have been seen in order. Infinitely many completed
rounds are equivalent to visiting each acceptance set infinitely often. -/
@[inline] private def advance (required pending : Nat) (marks : Std.HashSet Nat) : Nat × UInt64 := Id.run do
  if required ≤ 4 then
    let mut missing : UInt64 := 0
    for i in [:required] do
      if !marks.contains i then missing := missing ||| (1 <<< (27 + i).toUInt64)
    return (0, missing)
  if !marks.contains pending then return (pending, 0x08000000)
  if pending + 1 = required then return (0, 0)
  return (pending + 1, 0x08000000)

variable {σ : Type} [BEq σ] [Hashable σ]

private abbrev Table (σ : Type) [BEq σ] [Hashable σ] := InternNat.IdTable ((σ × Nat) × Nat)

/-- A single call to the generated transition system supplies both steps
and state atoms. Lasso totalizes dead ends and unions acceptance marks
across parallel transitions with the same product endpoints. -/
private def expand (tgba : TGBA Nat) (step : LSys.StepFn Nat σ)
    (source : UInt64) (table : Table σ) : Except String (Array UInt64) × Table σ := Id.run do
  let some (v, pending) := table.states[(source >>> 3).toNat - 1]?
    | return (.error "Lasso assembly requested an unknown product vertex", table)
  let (succ, marks, _) := TGBAProduct.expandOfStep tgba step v
  let mut table := table
  let mut row := Array.emptyWithCapacity succ.size
  for dst in succ, ms in marks do
    let (stage, mask) := advance tgba.numAcceptSets pending ms
    let (id, updated) := table.intern (dst, stage)
    table := updated
    row := row.push (key id ||| mask)
  -- Check before exposing the row to native code. Returning from inside
  -- the loop keeps a reference to the pre-insertion table in the loop
  -- state, so each new vertex would copy both the map and the state array.
  if table.states.size > 0xffffff then return (.error overflow, table)
  return (.ok row, table)

private def decode (t : Table σ) (keys : Array UInt64) : IO (List σ) := do
  let path ← keys.mapM fun (k : UInt64) => do
    let some ((s, _), _) := t.states[(k >>> 3).toNat - 1]?
      | throw (IO.userError "Lasso assembly returned an unknown trace vertex")
    return s
  return path.toList

/-- Convert a closed walk to the loop field of Lasso's counterexample.
The native walk includes the closing target. Lasso repeats the sources
of the cycle edges and stores an extra copy of the anchor at the front. -/
@[expose] def reportedLoop {α : Type} (closed : List α) : List α :=
  match closed.dropLast with
  | [] => []
  | a :: xs => a :: a :: xs

/-- Projecting the native walk and reporting it preserves every state of
the infinite run, including the join between the stem and the first lap. -/
theorem reportedLoop_correct {α β : Type} (project : α → β)
    (pre : List α) (anchor : α) (rest : List α) (n : Nat) :
    lassoAt ((pre ++ [anchor]).map project)
      (reportedLoop (((anchor :: rest) ++ [anchor]).map project)).tail n =
    (lassoAt (pre ++ [anchor]) (anchor :: rest) n).map project := by
  rw [← lassoAt_map]
  simp only [List.map_append, List.map_singleton, reportedLoop, List.dropLast_concat]
  rfl

/-- All roots of this property share the intern table and native SCC arena. -/
def checkProduct (bridge : Bridge) (tgba : TGBA Nat) (initial : List σ)
    (step : LSys.StepFn Nat σ) : IO (EmptinessResult σ) := do
  let mut table : Table σ := .empty
  let mut roots := #[]
  for v in TGBAProduct.initialStates tgba initial do
    let (id, updated) := table.intern (v, 0)
    if id ≥ 0xffffff then throw (IO.userError overflow)
    table := updated
    roots := roots.push (key id)
  if roots.isEmpty then return .empty 0
  let data ← IO.mkRef table
  let (stem, loop) ← bridge roots fun source => do
    IO.ofExcept (← data.modifyGet (expand tgba step source))
  let final ← data.get
  if stem.isEmpty && loop.isEmpty then return .empty final.states.size
  if stem.isEmpty || loop.size < 2 || stem.back? != loop[0]? || loop.back? != loop[0]? then
    throw (IO.userError "Lasso assembly returned an invalid trace")
  return .nonEmpty (← decode final stem) (reportedLoop (← decode final loop))

variable {ρ l : Type} [BEq l] [Hashable l] {th : ρ}

/-- Use the same properties, state constraints, assumptions and progress
protocol as the other temporal routes. The model executes as compiled Lean. -/
def checkAllWithProgress [ToJson ρ] [ToJson σ] (bridge : Bridge)
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int l (Transitions l Int σ) th)
    (params : SearchParameters ρ σ) (properties : List (LivenessProperty ρ σ l))
    (instanceId : Nat) (cancelToken : IO.CancelToken) : IO Json :=
  let rsys := restrictSystemByStateConstraints sys params th
  checkPropertiesWithProgress th params properties instanceId cancelToken "assembly" fun p => do
    let some tgba := ltl3baFormula p.φ
      | throw (IO.userError s!"Lasso could not translate temporal property {p.name}")
    checkProduct bridge tgba rsys.initStates (sysStepOf rsys p th)

end Veil.LivenessMC.Assembly
