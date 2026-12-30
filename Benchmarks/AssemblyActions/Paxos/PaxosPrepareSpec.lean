module

public import Examples.TLA.Paxos
public import PaxosPrepare

@[expose] public section

namespace PaxosPrepare
open Veil Paxos

variable {A V Q : Type} {n : Nat} {L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]

local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "R" => Theory A V Q n L C
local notation "S" => State (FieldConcreteType A V Q n L C)

def send (b : B) (s : S) : S :=
  {s with msgs := TSet.insert (Msg.phase1a b : M) (s.msgs : L)}

def present (b : B) (s : S) : BitVec 64 :=
  if TSet.contains (Msg.phase1a b : M) (s.msgs : L) then 1 else 0

theorem present_send (b c : B) (s : S) :
    present c (send b s) = if c = b then 1 else present c s := by
  by_cases h : c = b
  · subst c
    simp [present, send, TSet.contains_insert_self]
  · have ne : (Msg.phase1a c : M) ≠ Msg.phase1a b := by simp [h]
    simp [present, send, h, TSet.contains_insert_other _ _ _ ne]

/-- Sending a prepare leaves every other message, including prior votes, unchanged. -/
theorem other_messages (b : B) (s : S) (m : M) (h : m ≠ .phase1a b) :
    TSet.contains m ((send b s).msgs : L) = TSet.contains m (s.msgs : L) :=
  TSet.contains_insert_other _ _ _ h

variable [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

/-- The actual extracted Paxos action with the same logging mode as Lace. -/
def run (b : B) (s : S) :=
  letI : LogSwitch := ⟨false⟩
  Phase1a.ext.extracted R S A V Q n L C b {} s

theorem run_spec (b : B) (s : S) :
    run b s = if b ≠ 0 ∧ ¬ TSet.contains (Msg.phase1a b : M) (s.msgs : L) = true then
                 [([], DivM.res (.ok PUnit.unit,send b s))]
              else [] := by
  simp only [run, Phase1a.ext.extracted]
  split
  · rename_i h
    change b ≠ 0 at h
    simp only [Extract.VeilMultiExecM.pure_bind, Extract.VeilMultiExecM.getThen]
    split
    · rename_i h'
      rw [ite_eq_left ⟨h, fun m => h' ⟨⟨Msg.phase1a b, m⟩, by simp⟩⟩]
      rfl
    · rename_i h'
      rw [ite_eq_right]
      · rfl
      intro nh
      apply h'
      rintro ⟨⟨m, hm⟩, e⟩
      cases m <;> simp at e
      subst_vars
      exact nh.2 hm
  · rename_i h
    change ¬ b ≠ 0 at h
    rw [ite_eq_right (fun h' => h h'.1)]
    rfl

/-- The word computed by the machine determines the complete ordered result
of Phase1a. This applies to all parameter choices and input states. -/
theorem prepare_correct (b : B) (s : S) (fits : b.val < 2^64) :
    run b s = if prepare (present b s) (.ofNat 64 b.val) = 1 then
      [([], DivM.res (.ok PUnit.unit,send b s))] else [] := by
  have zero : BitVec.ofNat 64 b.val = 0#64 ↔ b = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    rw [Fin.ext_iff]; rfl
  rw [run_spec]
  by_cases inSet : TSet.contains (Msg.phase1a b : M) (s.msgs : L) = true
  · simp [prepare, present, inSet]
  · by_cases z : b = 0 <;> simp [prepare, present, inSet, zero, z]

/-- If the action is enabled, the only changed cell contains the new bit.
The three acceptor maps are definitionally unchanged in the post-state. -/
theorem execute (b : B) (s : S) (fits : b.val < 2^64) :
    let flag := prepare (present b s) (.ofNat 64 b.val)
    (flag = 0 ∧ run b s = []) ∨
    (flag = 1 ∧ run b s = [([], DivM.res (.ok PUnit.unit,send b s))] ∧
      (∀ c, present c (send b s) = if c = b then 1 else present c s) ∧
      (∀ m : M, m ≠ .phase1a b →
        TSet.contains m ((send b s).msgs : L) = TSet.contains m (s.msgs : L)) ∧
      (send b s).maxBal = s.maxBal ∧ (send b s).maxVBal = s.maxVBal ∧
      (send b s).maxVal = s.maxVal) := by
  dsimp only
  rw [prepare_correct b s fits]
  unfold prepare
  split
  · exact .inr ⟨rfl, rfl, fun c => present_send b c s, other_messages b s, rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

end PaxosPrepare
