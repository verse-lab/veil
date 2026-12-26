module

public import Examples.TLA.Raft
public import TimeoutWord

/-! Concrete Raft states and the extracted `Timeout` action. The bounds on
terms come from Raft's own state constraint. The theory supplies the server
set and client request limit. -/

@[expose] public section

namespace RaftTimeout
open Veil Raft

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Server (n : Nat) := Fin n
abbrev Members (n : Nat) := OrdList (Server n)
abbrev Messages (n : Nat) := Std.ExtTreeMap (Message (Server n)) Nat
abbrev Voters (n : Nat) := Std.ExtTreeMap (Server n) (List logEntry)
abbrev Elections (n : Nat) := OrdList (Election (Server n) (Members n) (Voters n))
abbrev Logs := OrdList (List logEntry)
abbrev Fields (n : Nat) := FieldConcreteType (Server n) (Members n) serverStates_IndT
  (Messages n) (Voters n) (Elections n) Logs
abbrev Snapshot (n : Nat) := Raft.State (Fields n)
abbrev Config (n : Nat) := Raft.Theory (Server n) (Members n) serverStates_IndT
  (Messages n) (Voters n) (Elections n) Logs

variable {n : Nat} [NeZero n]

def inBounds (th : Config n) (s : Snapshot n) : Prop :=
  Raft.TermBound (χ := Fields n) (server := Server n) (serverSet := Members n)
    (serverStates := serverStates_IndT) (MessageMap := Messages n) (VoterLogMap := Voters n)
    (ElectionSet := Elections n) (LogSet := Logs) th s

abbrev role (s : Snapshot n) (i : Server n) : serverStates_IndT := FinmapLike.get s.state i
abbrev term (s : Snapshot n) (i : Server n) : Nat := FinmapLike.get s.currentTerm i

def encode : serverStates_IndT → BitVec 64
  | .Follower => 0
  | .Candidate => 1
  | .Leader => 2

def extracted (th : Config n) (s : Snapshot n) (i : Server n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.Timeout.ext.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs i th s

def update (th : Config n) (s : Snapshot n) (i : Server n) (newTerm : Nat) : Snapshot n :=
  { s with
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
    state := FinmapLike.insert i serverStates_IndT.Candidate s.state
    currentTerm := FinmapLike.insert i newTerm s.currentTerm
    votedFor := FinmapLike.insert i (none : Option (Server n)) s.votedFor
    votesSent := FinmapLike.insert i false s.votesSent
    votesGranted := FinmapLike.insert i (TSet.empty : Members n) s.votesGranted
    voterLog := FinmapLike.insert i (TMap.empty (Server n) (List logEntry) : Voters n) s.voterLog }

theorem bound_iff (th : Config n) (s : Snapshot n) :
    inBounds th s ↔ ∀ i, term s i < 3 := by rfl

theorem update_bound (th : Config n) (s : Snapshot n) (i : Server n) (t : Nat)
    (h : inBounds th s) : inBounds th (update th s i t) ↔ t < 3 := by
  rw [bound_iff] at h ⊢
  constructor
  · intro h'
    specialize h' i
    simpa only [term, update, LawfulFinmapLike.insert_get, ite_true] using h'
  · intro limited j
    simp only [term, update, LawfulFinmapLike.insert_get]
    split
    · exact limited
    · exact h j

theorem extracted_eq (th : Config n) (s : Snapshot n) (i : Server n) :
    extracted th s i = if role s i = .Follower ∨ role s i = .Candidate then
      [([], DivM.res (.ok (), update th s i (term s i + 1)))] else [] := by
  split <;> rename_i h <;> (conv => lhs; whnf)
  · erw [ite_eq_left h]
    rfl
  · erw [ite_eq_right h]
    rfl

/-- All outcomes of the extracted action that survive the original state constraint.
Errors and divergence are retained, so equality also rules out either of them. -/
noncomputable def constrained (th : Config n) (s : Snapshot n) (i : Server n) :
    TsilT (PeDivM (List Choice)) (Except Int PUnit × Snapshot n) := by
  classical
  exact (extracted th s i).filter fun r => match r.2 with
    | .res (.ok _, s') => decide (inBounds th s')
    | _ => true

def decode (th : Config n) (s : Snapshot n) (i : Server n) (word : BitVec 64) :
    TsilT (PeDivM (List Choice)) (Except Int PUnit × Snapshot n) :=
  if word = 0 then []
  else [([], DivM.res (.ok (), update th s i word.toNat))]

theorem constrained_eq (th : Config n) (s : Snapshot n) (i : Server n) (h : inBounds th s) :
    constrained th s i = if (role s i = .Follower ∨ role s i = .Candidate) ∧ term s i + 1 < 3 then
      [([], DivM.res (.ok (), update th s i (term s i + 1)))] else [] := by
  classical
  unfold constrained
  rw [extracted_eq]
  by_cases p : role s i = .Follower ∨ role s i = .Candidate
  · simp only [p, ite_true, true_and, List.filter_cons, List.filter_nil, decide_eq_true_eq,
      update_bound th s i _ h]
  · simp only [p, ite_false, false_and, List.filter_nil]

theorem timeout_correct (th : Config n) (s : Snapshot n) (i : Server n) (h : inBounds th s) :
    decode th s i (timeout (encode (role s i)) (.ofNat 64 (term s i))) =
      constrained th s i := by
  rw [constrained_eq th s i h]
  have lt := (bound_iff th s).mp h i
  generalize term s i = t at *
  generalize role s i = r
  have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> cases r <;> rfl

end RaftTimeout
