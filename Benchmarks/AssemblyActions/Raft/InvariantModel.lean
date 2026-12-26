module

public import TimeoutModel
public import InvariantWord

@[expose] public section

namespace RaftTimeout
open Veil Raft

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def oneLeader (th : Config n) (s : Snapshot n) : Prop :=
  Raft.NotMoreThanOneLeader (χ := Fields n) (server := Server n) (serverSet := Members n)
    (serverStates := serverStates_IndT) (MessageMap := Messages n) (VoterLogMap := Voters n)
    (ElectionSet := Elections n) (LogSet := Logs) th s

def noDecrease (th : Config n) (s : Snapshot n) : Prop :=
  Raft.NotCommittedLogDecrease (χ := Fields n) (server := Server n) (serverSet := Members n)
    (serverStates := serverStates_IndT) (MessageMap := Messages n) (VoterLogMap := Voters n)
    (ElectionSet := Elections n) (LogSet := Logs) th s

abbrev decrease (s : Snapshot n) : Bool := s.committedLogDecrease

def checkPair (s : Snapshot n) (i j : Server n) :=
  conflict (encode (role s i)) (if i = j then 0 else encode (role s j))
    (.ofNat 64 (term s i)) (.ofNat 64 (term s j)) (if decrease s then 1 else 0)

private theorem enc_leader (r : serverStates_IndT) :
    encode r = 2 ↔ r = .Leader := by cases r <;> decide

private theorem eq_word (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem checkPair_eq_zero (th : Config n) (s : Snapshot n) (i j : Server n)
    (limits : ∀ i, term s i < 2^64) :
    checkPair s i j = 0 ↔
      (noDecrease th s ∧ ¬ (i ≠ j ∧ term s i = term s j ∧
        role s i = .Leader ∧ role s j = .Leader)) := by
  have nd : noDecrease th s ↔ decrease s ≠ true := Iff.rfl
  have right : (if i = j then 0 else encode (role s j)) = 2 ↔
      i ≠ j ∧ role s j = .Leader := by
    split
    · rename_i eq
      simp [eq]
    · rename_i ne
      exact (enc_leader _).trans ⟨fun h => ⟨ne, h⟩, And.right⟩
  have dec : ((if decrease s then 1 else 0) : BitVec 64) = 1 ↔ decrease s = true := by
    cases decrease s <;> decide
  have zero (p : Prop) [Decidable p] : ((if p then 1 else 0) : BitVec 64) = 0 ↔ ¬p := by
    split <;> rename_i eq <;> simp [eq]
  unfold checkPair conflict
  rw [zero, enc_leader, right, eq_word _ _ (limits i) (limits j), dec, nd]
  grind

/-- All pair checks succeed exactly when both original invariants hold,
including for a single server where there is only one diagonal check. -/
theorem conflict_correct_of_fits (th : Config n) (s : Snapshot n) (h : ∀ i, term s i < 2^64) :
    (∀ i j, checkPair s i j = 0) ↔ oneLeader th s ∧ noDecrease th s := by
  constructor
  · intro pass
    refine ⟨?_, ((checkPair_eq_zero th s 0 0 h).mp (pass 0 0)).1⟩
    rintro ⟨i, j, bad⟩
    exact ((checkPair_eq_zero th s i j h).mp (pass i j)).2 bad
  · rintro ⟨unique, valid⟩ i j
    exact (checkPair_eq_zero th s i j h).mpr ⟨valid, fun bad => unique ⟨i, j, bad⟩⟩

theorem conflict_correct (th : Config n) (s : Snapshot n) (h : inBounds th s) :
    (∀ i j, checkPair s i j = 0) ↔ oneLeader th s ∧ noDecrease th s :=
  conflict_correct_of_fits th s fun i => Nat.lt_trans ((bound_iff th s).mp h i) (by decide)

end RaftTimeout
