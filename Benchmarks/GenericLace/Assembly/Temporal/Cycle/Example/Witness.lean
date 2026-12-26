import Common
import Path
import TemporalResult

open LassoTarget GenericLasso.Fast GenericLace.Native Veil.LivenessMC

namespace Submission

/-- For readyHigh the gate bit is precisely readiness. -/
private def unpackKey (k : W) : model.State := ⟨k.getLsbD 4, k.getLsbD 5⟩

/-- Rotor's closing edge visits both phases of the cycle. Rotate the two
    decoded states to begin at the low phase, which is an initial state.
    Lasso puts an extra copy of the loop entry before the repeating part. -/
def witness (name : Lean.Name) (xs : List W) : Option (List model.State × List model.State) :=
  if name == `readyHigh then
    match xs.reverse with
    | last :: prev :: _ =>
      let endState := unpackKey last
      let parent := unpackKey prev
      let (low, high) := if endState.phase then (parent, endState) else (endState, parent)
      some ([low], [low, low, high])
    | _ => none
  else none

private abbrev PropSpec := LivenessProperty Rotor.Theory model.State model.Label
private abbrev readySpec := model.properties[1]!

/-- A gated state can start tracking only on the low phase. Its next
    phase is high, so it cannot close a cycle. -/
private def guarded (k : W) : Prop :=
  k.getLsbD 5 = true → k.getLsbD 7 = false ∧
    (k.getLsbD 6 = true → k.getLsbD 4 = true)

private def invariantAt (p : PropSpec) (k : W) : Prop :=
  (k.getLsbD 5 = false → p = readySpec) ∧ guarded k

private theorem initial {p : PropSpec} (hp : p ∈ model.properties) {k : W}
    (mem : k ∈ roots p.name) : invariantAt p k ∧ rows k ≠ none := by
  change p ∈ [model.properties[0]!, readySpec] at hp
  obtain ⟨⟨phase, ready⟩, _, rfl⟩ := List.mem_map.mp mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> cases phase <;> cases ready <;>
    refine ⟨⟨?_, ?_⟩, by decide⟩
  all_goals first | exact fun _ => rfl | intro h; contradiction | unfold guarded; decide

/-- Check each local bit transition on the legal keys. In particular,
    taking a step preserves the gate and toggles the phase. -/
private theorem next_key {k y : W} {ys : List W}
    (hk : k ∈ keys) (inv : guarded k) (row : rows k = some ys) (mem : y ∈ ys) :
    guarded y ∧ y.getLsbD 5 = k.getLsbD 5 ∧ y.getLsbD 4 = !k.getLsbD 4 ∧
    (rows y = none → y.getLsbD 7 = true) := by
  letI (x : W) : Decidable (guarded x) := by unfold guarded; infer_instance
  have check : keys.all (fun k => ((rows k).getD []).all (fun y =>
      decide (guarded k → guarded y ∧ y.getLsbD 5 = k.getLsbD 5 ∧ y.getLsbD 4 = !k.getLsbD 4 ∧
        (rows y = none → y.getLsbD 7 = true)))) = true := by decide
  have step := List.all_eq_true.mp check k hk
  rw [row] at step
  exact of_decide_eq_true (List.all_eq_true.mp step y mem) inv

private theorem path_inv {p : PropSpec} (hp : p ∈ model.properties) {xs : List W} {k : W}
    (path : Path rows (roots p.name) xs k) :
    k ∈ keys ∧ invariantAt p k ∧ ∃ rest, xs.reverse = k :: rest := by
  induction path with
  | root mem => exact ⟨task.member p hp mem, (initial hp mem).1, [], rfl⟩
  | step prev row mem ih =>
    obtain ⟨hk, inv, _⟩ := ih
    obtain ⟨guard, same, _⟩ := next_key hk inv.2 row mem
    refine ⟨(task.valid.closed _ hk _ row).1 mem, ⟨fun h => inv.1 (same.symm.trans h), guard⟩, ?_⟩
    rw [List.reverse_append]
    exact ⟨_, rfl⟩

open Lasso

private def alternating (i : Nat) : model.State := ⟨i % 2 == 1, false⟩

private theorem failure :
    model.Counterexample readySpec [alternating 0] [alternating 0, alternating 0, alternating 1] := by
  refine ⟨LSys.ofRun alternating, ?_, ?_, ?_⟩
  · rw [LSys.toSpec_isRun_iff]
    refine ⟨.tail _ (.head _), fun i => ⟨LSys.mem_totalize_of_mem ?_, rfl⟩⟩
    change (∅, alternating (i + 1)) ∈ model.steps readySpec (alternating i)
    unfold alternating
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
    · rw [h, show (i+1) % 2 = 1 by omega]
      exact Array.mem_singleton.mpr rfl
    · rw [h, show (i+1) % 2 = 0 by omega]
      exact Array.mem_singleton.mpr rfl
  · rw [LSys.valuation_ofRun]
    change ¬ Formula.directSatisfies _ (.eventually (.atom 0))
    simp only [Formula.directSatisfies, Lentil.exec.drop, Nat.zero_add, not_exists]
    intro i
    have empty : model.labels readySpec (alternating i) = ∅ := by
      unfold alternating
      cases (i % 2 == 1) <;> rfl
    change 0 ∉ model.labels readySpec (alternating i)
    rw [empty]
    simp
  · intro i
    change lassoAt [alternating 0] [alternating 0, alternating 1] i = some (alternating i)
    simp only [lassoAt, List.length_cons, List.length_nil, Nat.add_lt_add_iff_right,
      Nat.not_lt_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;> unfold alternating <;> rw [h] <;> rfl

theorem witness_correct : WitnessCorrect model roots rows witness := by
  intro p hp xs k path bad
  cases path with
  | root mem =>
    exact False.elim ((initial hp mem).2 bad)
  | @step xs prev ys k path row mem =>
    obtain ⟨hk, inv, rest, rev⟩ := path_inv hp path
    obtain ⟨guard, gate, flip, closed⟩ := next_key hk inv.2 row mem
    have off : k.getLsbD 5 = false := by
      cases h : k.getLsbD 5 with
      | false => rfl
      | true => exact (closed bad).symm.trans (guard h).1
    have prevOff := gate.symm.trans off
    obtain rfl := inv.1 prevOff
    refine ⟨_, _, ?_, failure⟩
    unfold witness
    rw [List.reverse_append, rev]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, unpackKey,
      flip, off, prevOff]
    cases prev.getLsbD 4 <;> rfl

end Submission
