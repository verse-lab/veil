module

public import Recovery
public import Correspondence
import all Veil.Core.Tools.ModelChecker.Concrete.Checker

@[expose] public section

namespace GenericLace.Native
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec

variable {ρ σ κ : Type}

private theorem sameResult (m : Model ρ σ κ) (pack : σ → W) (count : Nat)
    (out : Output) (s : σ) (bad : out.bad = pack s)
    (look : LogLookup Nat κ) (path : History m pack count look out.marks s)
    (base : @BaseSearchContext σ κ Nat m.fingerprint) (size : Nat)
    (stopped : letI := m.fingerprint; Discovery.Stopped (m.fingerprint.view s) (issue ((reference m).expand s)) base.finished)
    (sound : letI := m.fingerprint
      ∃ rep dep, LogInvariants (system m) look rep dep ∧
        base.ViolationTerminationSound (system m) m.params rep)
    (done : letI := m.fingerprint; base.finished.isSome) :
    letI := m.fingerprint
    recover m count out.marks out.bad =
      some (searchResult (system m)
        (fun _ => (m.picks ()).restrictByStateConstraints m.params m.theoryValue)
        m.params base look size sound done) := by
  letI := m.fingerprint
  rw [bad]
  unfold searchResult
  generalize why : issue ((reference m).expand s) = kind at stopped
  split <;> rename_i eq <;> rw [eq] at stopped <;> cases stopped
  all_goals exact recover_eq path _ why _

theorem decode_logged {m : Model ρ σ κ} {pack : σ → W} {rows : Rows}
    {roots : List σ} {keys : List W} (valid : Valid keys rows) (member : roots.map pack ⊆ keys)
    (small : (roots.map pack).length < 2^24) (impl : ImplementsRows m pack rows roots)
    (fuel : Nat) :
    decode m (roots.map pack).length (logged rows fuel (roots.map pack)) = m.check fuel := by
  letI := m.fingerprint
  letI := m.labels
  let p : Discovery.Setup ρ σ κ := ⟨m, pack, keys, rows, roots, valid, member, small, impl⟩
  let out := logged rows fuel (roots.map pack)
  by_cases bad : out.code = 1
  · have failed := Discovery.failure p fuel bad
    obtain ⟨s, key, path, stopped⟩ := failed
    have ok : Correct m (reference m) := ⟨rfl, fun _ _ => rfl⟩
    change decode m _ out = _
    rw [decode, ite_eq_right (by omega : out.code ≠ 0), ite_eq_left bad, List.length_map,
        ← check_eq m (reference m) ok fuel]
    unfold check
    simp only [impl.initial, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · exact sameResult m pack _ out s key _ path _ _ stopped _ _
    · rename_i h
      have empty := Option.not_isSome_iff_eq_none.mp h
      simp only [p] at stopped
      rw [empty] at stopped
      generalize issue _ = kind at stopped
      cases stopped
  · have tag : some out.code = checkedTag (m.check fuel) :=
      (congrArg some (logged_code rows fuel (roots.map pack))).trans
        (search_tag m pack rows roots impl fuel)
    change decode m _ out = _
    generalize m.check fuel = result at tag ⊢
    cases result with
    | none => simp [checkedTag] at tag; simp [decode, tag]
    | some result =>
      cases result with
      | noViolationFound n reason =>
        cases reason <;> simp [checkedTag] at tag
        simp [decode, tag]
      | foundViolation k reason trace picks =>
        cases trace <;> simp [checkedTag] at tag
        contradiction
      | cancelled => simp [checkedTag] at tag

end GenericLace.Native

#print axioms GenericLace.Native.decode_logged
