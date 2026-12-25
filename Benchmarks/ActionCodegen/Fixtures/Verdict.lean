import Fixtures.Owner

open LaceSpec ActionCodegen
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete

namespace ExampleOwner

local instance : StateFingerprint model.State Nat := model.fingerprint
local instance : LabelTable Live.Label model.table := model.labels
private abbrev Ctx := SequentialSearchContext model.State Live.Label Nat model.table
private def z := restrictSystemByStateConstraints model.system model.params model.theoryValue
private def atStep (n : Nat) : Ctx :=
  Search.run z model.params (z.tr model.theoryValue) n

-- Describe the two distinct states explicitly, avoiding evaluation of hash table internals.
private def c0 : Ctx :=
  ⟨⟨[], none, 0, 1⟩, LabelTable.replicate (κ := Live.Label) default,
    (∅ : @Std.HashMap Nat (LogEntry Nat Live.Label) model.fingerprint.toBEq
      model.fingerprint.toHashable).insert 0 (.init 0),
    fQueue.ofList [⟨0, {chosen := 0}, 0⟩]⟩

private theorem init : atStep 0 = c0 := by
  change SequentialSearchContext.initial z = c0
  simp only [SequentialSearchContext.initial, fQueue.ofListWithKnownLength_eq_ofList,
    initialLogAndRepresentativesSequential, show z.initStates = [{chosen := 0}] by rfl,
    Veil.List.foldlIdxWithLengthReturned, initialLogAndRepresentativesCoreSequential,
    Std.HashMap.contains_empty, Bool.false_eq_true, ↓reduceIte]
  rfl

private def pending : Ctx := ⟨⟨[], none, 0, 2⟩, c0.actionStats, c0.log, fQueue.empty⟩
private def c1 : Ctx :=
  ⟨pending.base, LabelTable.modify Live.Label.choose (ActionStat.increment true) pending.actionStats,
    pending.log.insert 1 (.step 0 .choose 0), fQueue.empty.enqueue ⟨1, {chosen := 1}, 1⟩⟩

private theorem after_one : atStep 1 = c1 := by
  change Search.advance model.params model.theoryValue (z.tr model.theoryValue) (atStep 0) = _
  rw [init]
  change pending.tryExploreNeighbor 0 1 0 .choose {chosen := 1} = _
  unfold SequentialSearchContext.tryExploreNeighbor
  dsimp only
  split
  next h =>
    simp [pending, c0, Std.HashMap.contains_insert] at h
    exact (Nat.zero_ne_one h).elim
  next => rfl

private def pending2 : Ctx := ⟨⟨[], none, 1, 3⟩, c1.actionStats, c1.log, fQueue.empty⟩
private def c2 : Ctx :=
  ⟨pending2.base, LabelTable.modify Live.Label.choose (ActionStat.increment false) pending2.actionStats,
    pending2.log, fQueue.empty⟩

private theorem after_two : atStep 2 = c2 := by
  change Search.advance model.params model.theoryValue (z.tr model.theoryValue) (atStep 1) = _
  rw [after_one]
  change pending2.tryExploreNeighbor 1 2 0 .choose {chosen := 1} = _
  unfold SequentialSearchContext.tryExploreNeighbor
  dsimp only
  split
  next => rfl
  next h =>
    apply False.elim
    apply h
    change pending2.log.contains 1 = true
    simp [pending2, c1]

private def c3 : Ctx := { c2 with base := { c2.base with finished := some .exploredAllReachableStates } }
private theorem after_three : atStep 3 = c3 := by
  change Search.advance model.params model.theoryValue (z.tr model.theoryValue) (atStep 2) = _
  rw [after_two]
  rfl

private theorem completed :
    model.check 3 = some (.noViolationFound 2 .exploredAllReachableStates) := by
  have h := after_three
  unfold atStep z at h
  simp only [Model.check, Search.boundedResult, h]
  change (some (.noViolationFound c3.log.size .exploredAllReachableStates) : model.Result) = _
  have count : c3.log.size = 2 := by
    simp [c3, c2, pending2, c1, pending, c0, Std.HashMap.size_insert]
  rw [count]

/-- The first step reaches state 1, the second finds its self-loop, and the third
observes the empty queue. Larger fuel bounds preserve the completed search. -/
theorem result_eq (x : Word) :
    model.check x.toNat =
      (if (3 : Word) ≤ x then some (.noViolationFound 2 .exploredAllReachableStates) else none) := by
  split
  next h =>
    have h3 : 3 ≤ x.toNat := by simpa [BitVec.le_def] using h
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h3
    have done : (model.check 3).isSome := by rw [completed]; rfl
    rw [hn]
    have stable : model.check (3 + n) = model.check 3 :=
      Search.boundedResult_stable (fp := model.fingerprint) (T := model.table)
        model.system model.params model.picks 3 done n
    exact stable.trans completed
  next h =>
    have small : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 := by
      simp [BitVec.le_def] at h
      omega
    rcases small with he|he|he
    · rw [he]; rfl
    · rw [he]
      have h := after_one
      unfold atStep z at h
      simp only [Model.check, Search.boundedResult, h]
      rfl
    · rw [he]
      have h := after_two
      unfold atStep z at h
      simp only [Model.check, Search.boundedResult, h]
      rfl

theorem verdict_eq (x : Word) :
    Search.verdict (model.check x.toNat) = (if (3 : Word) ≤ x then 1 else 0) := by
  rw [result_eq]
  split <;> rfl

end ExampleOwner
