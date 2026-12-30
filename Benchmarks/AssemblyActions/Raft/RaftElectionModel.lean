module

public import TimeoutModel
public import RaftElectionWord

/-! The two election actions preserve the term bound. The word kernels implement
the guard and the new message count or role. The decoders construct Veil's
state, including the original map and history updates, from the returned word. -/

@[expose] public section

namespace RaftTimeout
open Veil Raft

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

abbrev Outcomes (n : Nat) [NeZero n] :=
  TsilT (PeDivM (List Choice)) (Except Int PUnit × Snapshot n)

def request (s : Snapshot n) (i j : Server n) : Message (Server n) :=
  let entries : List logEntry := FinmapLike.get s.log i
  { mtype := .RequestVoteRequest, mterm := term s i, msource := i, mdest := j
    mlastLogTerm := LastTerm entries, mlastLogIndex := entries.length }

def prior (s : Snapshot n) (i j : Server n) : Option Nat :=
  TMap.lookup (request s i j) (s.messages : Messages n)

def voteState (th : Config n) (s : Snapshot n) (i j : Server n) (k : Nat) : Snapshot n :=
  { s with
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun a => FinmapLike.get s.log a))
    messages := TMap.insert (request s i j) k (s.messages : Messages n) }

def runRequestVote (th : Config n) (s : Snapshot n) (i j : Server n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.RequestVote.ext.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs i j th s

def decodeRequestVote (th : Config n) (s : Snapshot n) (i j : Server n) (word : BitVec 64) :
    Outcomes n :=
  if word = 0 then []
  else [([], DivM.res (.ok (), voteState th s i j word.toNat))]

def raised : Option Nat → Nat
  | none => 1
  | some k => if k < 2 then k + 1 else 2

theorem runRequestVote_eq (th : Config n) (s : Snapshot n) (i j : Server n) :
    runRequestVote th s i j =
      if role s i = .Candidate then
        [([], DivM.res (.ok (), voteState th s i j (raised (prior s i j))))]
      else [] := by
  split <;> rename_i h <;> (conv => lhs; whnf)
  · erw [ite_eq_left h]
    let m := request s i j
    have eq : WithMessage (server := Server n) (serverSet := Members n)
        (serverStates := serverStates_IndT) (MessageMap := Messages n) (VoterLogMap := Voters n)
        (ElectionSet := Elections n) (LogSet := Logs) m s.messages th =
        TMap.insert m (raised (prior s i j)) (s.messages : Messages n) := by
      change (match prior s i j with
        | some k => TMap.insert m (if k < 2 then k+1 else 2) (s.messages : Messages n)
        | none => TMap.insert m 1 (s.messages : Messages n)) = _
      cases prior s i j <;> rfl
    unfold voteState
    erw [← eq]
    rfl
  · erw [ite_eq_right h]
    rfl

theorem requestVote_correct (th : Config n) (s : Snapshot n) (i j : Server n)
    (bound : (prior s i j).getD 0 < 2^63) :
    decodeRequestVote th s i j
      (requestVote (encode (role s i)) (.ofNat 64 ((prior s i j).getD 0))) =
      runRequestVote th s i j := by
  rw [runRequestVote_eq]
  generalize prior s i j = c at *
  generalize role s i = r
  cases r
  · rfl
  · cases c with
    | none => rfl
    | some k =>
      change k < 2^63 at bound
      by_cases hz : k = 0
      · subst k; rfl
      have ne : BitVec.ofNat 64 k ≠ 0 := by
        intro he
        apply hz
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)] using
          congrArg BitVec.toNat he
      have eq : raised (some k) = 2 := by
        simp only [raised]
        split <;> omega
      simp only [encode, requestVote, Option.getD_some, ite_true, ne, ite_false, eq]
      rfl
  · rfl

def granted (s : Snapshot n) (i : Server n) : Nat :=
  TSet.count (FinmapLike.get s.votesGranted i : Members n)

def servers (th : Config n) : Nat := TSet.count (th.Server : Members n)

omit [NeZero n] in
/-- All quorum counts fit whenever the server identifiers do. -/
theorem count_bound (members : Members n) (size : n < 2^63) :
    TSet.count members < 2^63 := by
  have sub : members.val ⊆ List.finRange n := by
    intro i _
    exact List.mem_finRange i
  have le := (List.subperm_of_subset (OrdList.sorted_nodup members.property) sub).length_le
  rw [List.length_finRange] at le
  exact Nat.lt_of_le_of_lt le size

def leaderState (th : Config n) (s : Snapshot n) (i : Server n) : Snapshot n :=
  let entries : List logEntry := FinmapLike.get s.log i
  let election : Election (Server n) (Members n) (Voters n) :=
    { eterm := term s i, eleader := i, elog := entries, evotes := FinmapLike.get s.votesGranted i
      evoterLog := FinmapLike.get s.voterLog i }
  { s with
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun a => FinmapLike.get s.log a))
    state := FinmapLike.insert i serverStates_IndT.Leader s.state
    nextIndex := List.foldl (fun a j => FinmapLike.insert (i, j) (entries.length + 1) a)
      s.nextIndex (Enumeration.allValues (α := Server n))
    matchIndex := List.foldl (fun a j => FinmapLike.insert (i, j) 0 a)
      s.matchIndex (Enumeration.allValues (α := Server n))
    elections := TSet.insert election s.elections }

def runBecomeLeader (th : Config n) (s : Snapshot n) (i : Server n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.BecomeLeader.ext.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs i th s

def decodeBecomeLeader (th : Config n) (s : Snapshot n) (i : Server n) (word : BitVec 64) :
    Outcomes n :=
  if word = 2 then [([], DivM.res (.ok (), leaderState th s i))]
  else []

theorem runBecomeLeader_eq (th : Config n) (s : Snapshot n) (i : Server n) :
    runBecomeLeader th s i =
      if role s i = .Candidate ∧ granted s i * 2 > servers th then
        [([], DivM.res (.ok (), leaderState th s i))]
      else [] := by
  by_cases hc : role s i = .Candidate
  · simp only [hc, true_and]
    conv => lhs; whnf
    erw [ite_eq_left hc]
    conv => lhs; whnf
    by_cases h : granted s i * 2 > servers th
    · rw [ite_eq_left h]
      erw [ite_eq_left h]
      rfl
    · rw [ite_eq_right h]
      erw [ite_eq_right h]
      rfl
  · simp only [hc, false_and, ite_false]
    conv => lhs; whnf
    erw [ite_eq_right hc]
    rfl

theorem becomeLeader_correct (th : Config n) (s : Snapshot n) (i : Server n)
    (voteBound : granted s i < 2^63) (sizeBound : servers th < 2^63) :
    decodeBecomeLeader th s i
      (becomeLeader (encode (role s i)) (.ofNat 64 (granted s i)) (.ofNat 64 (servers th))) =
      runBecomeLeader th s i := by
  rw [runBecomeLeader_eq]
  have quorum : BitVec.ofNat 64 (servers th) >>> 1 < BitVec.ofNat 64 (granted s i) ↔
      granted s i * 2 > servers th := by
    rw [BitVec.lt_def, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : servers th < 2^64),
        Nat.mod_eq_of_lt (by omega : granted s i < 2^64), Nat.shiftRight_eq_div_pow]
    omega
  have candidate : encode (role s i) = 1 ↔ role s i = .Candidate := by
    cases role s i <;> decide
  simp only [becomeLeader, candidate, quorum]
  split <;> rfl

/-- Both actions preserve the model's constraint, so the state constraint
filter keeps every successful post-state when it keeps the source state. -/
theorem voteState_inBounds (th : Config n) (s : Snapshot n) (i j : Server n) (k : Nat) :
    inBounds th (voteState th s i j k) ↔ inBounds th s := Iff.rfl

theorem leaderState_inBounds (th : Config n) (s : Snapshot n) (i : Server n) :
    inBounds th (leaderState th s i) ↔ inBounds th s := Iff.rfl

end RaftTimeout
