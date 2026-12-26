import Common
import LassoBridge
import DfsBridge
import Predicates
import Labels
import FairScan

/-! All three measurements run inside one native process. The two exact
checks consume the same Rotor model with its original property list. -/

open LassoTarget GenericLasso GenericLasso.Interned

abbrev RotorModel := LassoSpec.Model Rotor.Theory model.State model.Label

@[noinline] def original (m : RotorModel) : model.Result := m.check

@[noinline] def hybrid (m : RotorModel) : model.Result :=
  let qs : Labels m.State m.Label :=
    ⟨Submission.pack, Submission.packEdge, Submission.query,
      fun k i => (nativeLabel (.ofBitVec k) (.ofBitVec i)).toBitVec⟩
  let actions := decodeActions Submission.pack Submission.unpack
    (fun k i => (lassoNext (.ofBitVec k) (.ofBitVec i)).toBitVec)
  solve m (fairDfsWith (@nativeDfs) nativeMix) qs actions

/-- Compare every explored count and both ordered parts of the witness. -/
def agrees (expected actual : model.Result) : Bool :=
  letI := model.stateBEq
  match expected, actual with
  | .ok [(`high, .empty n), (`readyHigh, .nonEmpty stem loop)],
    .ok [(`high, .empty m), (`readyHigh, .nonEmpty s l)] =>
      n == m && stem == s && loop == l
  | _, _ => false

/-- A fresh read each iteration prevents the compiler from sharing the
search result across iterations. Check the answer before discarding it. -/
@[noinline] def exactBatch (input : IO.Ref RotorModel) (run : RotorModel → model.Result)
    (expected : model.Result) (n : Nat) : IO Unit := do
  for _ in [:n] do
    unless agrees expected (run (← input.get)) do
      throw <| IO.userError "Rotor count or witness mismatch"

/-- Both FIFO searches, returning the reconstructed key path in forward order. -/
@[extern "rotor_cycle_path"] opaque cyclePath : IO (List Nat)

abbrev Witness := Lean.Name → List Word → Option (List model.State × List model.State)

/-- In Rotor all three implementations produce exactly the same state lists.
This is a check on this example, stronger than the cycle result contract. -/
@[noinline] def cycleBatch (witness : Witness) (stem loop : List model.State) (n : Nat) :
    IO Unit := do
  letI := model.stateBEq
  for _ in [:n] do
    let path ← cyclePath
    let some (s, l) := witness `readyHigh (path.map (BitVec.ofNat 64))
      | throw <| IO.userError "Rotor cycle path did not decode"
    unless stem == s && loop == l do
      throw <| IO.userError "Rotor cycle stem or loop mismatch"

def benchMain (witness : Witness) (args : List String) : IO Unit := do
  let [rounds, checks, cycles] := args.map String.toNat!
    | throw <| IO.userError "expected ROUNDS CHECKS CYCLES"
  let input ← IO.mkRef model
  let expected := original (← input.get)
  let .ok [(`high, .empty count), (`readyHigh, .nonEmpty stem loop)] := expected
    | throw <| IO.userError "expected high to hold and readyHigh to fail"
  letI := model.stateJson
  IO.println (Lean.toJson (count, stem, loop)).compress
  let jobs : Array (String × Nat × (Nat → IO Unit)) := #[
    ("lean", checks, exactBatch input original expected),
    ("hybrid", checks, exactBatch input hybrid expected),
    ("cycle", cycles, cycleBatch witness stem loop)]
  -- Warm each implementation before timing, then rotate the starting point.
  for (_, n, job) in jobs do
    job (max 1 (n / 4))
  for round in [:rounds] do
    for i in [:jobs.size] do
      let (name, n, job) := jobs[(round + i) % jobs.size]!
      let start ← IO.monoNanosNow
      job n
      let elapsed := (← IO.monoNanosNow) - start
      IO.println (Lean.toJson (name, n, elapsed)).compress
