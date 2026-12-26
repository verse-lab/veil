module

public import Examples.TLA.Paxos

@[expose] public section

namespace PaxosPropose
open Veil Paxos

private theorem skip_log {ρ σ : Type} (w : Choice) (k : Unit → VeilMultiExecM Choice Int ρ σ PUnit) :
    letI : LogSwitch := ⟨false⟩
    ((MonadPersistentLog.log w : VeilMultiExecM Choice Int ρ σ Unit) >>= k) = k () := rfl

variable {A V Q : Type} {n : Nat} {L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]

local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "R" => Theory A V Q n L C
local notation "S" => State (FieldConcreteType A V Q n L C)
variable [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

variable [Display V] [Enumeration V] [Display Q] [Enumeration Q]
  [Display L] [Display C] [Enumeration C]
  [∀ (a : A) (q : Q), Decidable (a ∈ q)]

def run2a (b : B) (s : S) :=
  letI : LogSwitch := ⟨false⟩
  Phase2a.ext.extracted R S A V Q n L C b {} s

def send (b : B) (v : V) (s : S) : S :=
  {s with msgs := TSet.insert (Msg.phase2a b v : M) (s.msgs : L)}

def replies (b : B) (c : C) (s : S) : L :=
  TSet.filter (TSet.filter (s.msgs : L) fun m =>
    match m with | .phase1b _ bal .. => bal == b | _ => false) fun m =>
    match m with | .phase1b a .. => TSet.contains a c | _ => false

def canPropose (b : B) (s : S) : Prop :=
  b ≠ 0 ∧ ¬ ∃ v, TSet.contains (Msg.phase2a b v : M) (s.msgs : L) = true

noncomputable def candidates (b : B) (s : S) : TsilT (PeDivM (List Choice)) (Except Int PUnit × S) := by
  classical
  exact (Enumeration.allValues : List V).flatMap fun v =>
    (Enumeration.allValues : List Q).flatMap fun q =>
      (Enumeration.allValues : List C).flatMap fun c =>
        let l := replies b c s
        if quorumCovered q l ({} : R) s ∧
            (allNoBallot l ({} : R) s ∨ validBallotExists l b v ({} : R) s)
        then [([], DivM.res (.ok PUnit.unit,send b v s))]
        else []

set_option maxHeartbeats 3000000 in
open Classical in
theorem propose_correct (b : B) (s : S) :
    run2a b s = if canPropose b s then candidates b s else [] := by
  simp only [run2a, Phase2a.ext.extracted]
  split
  · rename_i h
    change b ≠ 0 at h
    simp only [Extract.VeilMultiExecM.pure_bind, Extract.VeilMultiExecM.getThen]
    split
    · rename_i h'
      rw [ite_eq_left (show canPropose b s from ⟨h, by
        rintro ⟨v,m⟩
        exact h' ⟨⟨Msg.phase2a b v,m⟩, by simp⟩⟩)]
      change List.flatMap _ [_] = _
      rw [List.flatMap_singleton]
      change List.flatMap _ (Enumeration.allValues : List V) = _
      unfold candidates
      congr 1
      funext v
      change List.flatMap _ (Enumeration.allValues : List Q) = _
      congr 1
      funext q
      change List.flatMap _ (Enumeration.allValues : List C) = _
      congr 1
      funext c
      change List.flatMap _ [_] = _
      rw [List.flatMap_singleton]
      simp only [skip_log, Extract.VeilMultiExecM.getThen]
      split
      · rename_i hq
        simp only [Extract.VeilMultiExecM.pure_bind, Extract.VeilMultiExecM.getThen]
        split
        · rename_i hv
          rw [ite_eq_left ⟨hq,hv⟩]
          rfl
        · rename_i hv
          rw [ite_eq_right (fun h => hv h.2)]
          rfl
      · rename_i hq
        rw [ite_eq_right (fun h => hq h.1)]
        rfl
    · rename_i h'
      rw [ite_eq_right]
      · rfl
      intro nh
      apply h'
      rintro ⟨⟨m, hm⟩, e⟩
      cases m <;> simp at e
      subst_vars
      exact nh.2 ⟨_, hm⟩
  · rename_i h
    change ¬ b ≠ 0 at h
    rw [ite_eq_right (fun h' => h h'.1)]
    rfl

end PaxosPropose
