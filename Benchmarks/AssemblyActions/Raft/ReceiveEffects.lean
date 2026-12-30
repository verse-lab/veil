module

public import ReceiveModel

/-! Exact deltas for the four Raft message handlers. Replies preserve
the message bag semantics, including zero-count keys. -/

@[expose] public section

namespace RaftReceive
open Veil Raft RaftTimeout

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

abbrev logAt (s : Snapshot n) (m : Packet n) : List logEntry := FinmapLike.get s.log m.mdest
abbrev voted (s : Snapshot n) (m : Packet n) : Option (Server n) := FinmapLike.get s.votedFor m.mdest
abbrev termAt (s : Snapshot n) (m : Packet n) := term s m.mdest
abbrev voter (s : Snapshot n) (m : Packet n) : Voters n := FinmapLike.get s.voterLog m.mdest
abbrev present (s : Snapshot n) (m : Packet n) : Bool :=
  TMap.contains (List logEntry) m.msource (voter s m)
abbrev committed (s : Snapshot n) (m : Packet n) : Nat := FinmapLike.get s.commitIndex m.mdest
abbrev next (s : Snapshot n) (m : Packet n) : Nat := FinmapLike.get s.nextIndex (m.mdest,m.msource)

def reply (s : Snapshot n) (m r : Packet n) : Messages n :=
  discardMap {s with messages := sendMap s r} m

def approve (s : Snapshot n) (m : Packet n) : Bool :=
  let upToDate := decide (m.mlastLogTerm > LastTerm (logAt s m) ∨
    (m.mlastLogTerm = LastTerm (logAt s m) ∧ m.mlastLogIndex ≥ (logAt s m).length))
  decide (m.mterm = termAt s m ∧ upToDate ∧ (voted s m = none ∨ voted s m = some m.msource))

def answerVote (th : Config n) (s : Snapshot n) (m : Packet n) (yes : Bool) : Outcomes n :=
  let r : Packet n :=
    { mtype := .RequestVoteResponse, mterm := termAt s m, mvoteGranted := yes,
      mlog := logAt s m, msource := m.mdest, mdest := m.msource }
  success { source th s with
    messages := reply s m r
    votedFor := if yes then FinmapLike.insert m.mdest (some m.msource) s.votedFor else s.votedFor }

def noteVote (th : Config n) (s : Snapshot n) (m : Packet n) (recordLog : Bool) : Outcomes n :=
  let grants : Members n := FinmapLike.get s.votesGranted m.mdest
  success { source th s with
    messages := discardMap s m
    votesGranted := FinmapLike.insert m.mdest (TSet.insert m.msource grants) s.votesGranted
    voterLog := if recordLog then FinmapLike.insert m.mdest
      (TMap.insert m.msource m.mlog (voter s m)) s.voterLog else s.voterLog }

def updatePeer (th : Config n) (s : Snapshot n) (m : Packet n) (yes : Bool) (k : Nat) : Outcomes n :=
  success { source th s with
    messages := discardMap s m
    nextIndex := FinmapLike.insert (m.mdest, m.msource) k s.nextIndex
    matchIndex := if yes then FinmapLike.insert (m.mdest,m.msource) m.mmatchIndex s.matchIndex
      else s.matchIndex }

def answerAppend (th : Config n) (s : Snapshot n) (m : Packet n) (yes : Bool)
    (matchIndex : Nat) : Outcomes n :=
  let r : Packet n :=
    { mtype := .AppendEntriesResponse, mterm := termAt s m, msuccess := yes,
      mmatchIndex := matchIndex, msource := m.mdest, mdest := m.msource }
  success { source th s with
    commitIndex := if yes then FinmapLike.insert m.mdest m.mcommitIndex s.commitIndex else s.commitIndex
    messages := reply s m r }

def follow (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  success { source th s with state := FinmapLike.insert m.mdest serverStates_IndT.Follower s.state }

def trim (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  success { source th s with
    log := FinmapLike.insert m.mdest ((logAt s m).take ((logAt s m).length - 1)) s.log }

def extend (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  success { source th s with
    log := FinmapLike.insert m.mdest (logAt s m ++ m.mentries.take 1) s.log }

theorem voteReq_eq (th : Config n) (s : Snapshot n) (m : Packet n) (h : m.mterm ≤ termAt s m) :
    voteReq th s m = answerVote th s m (approve s m) := by
  conv => lhs; whnf
  erw [ite_eq_left h]
  change ((if approve s m then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit)
    th (source th s)) = _
  unfold answerVote
  split <;> rfl

theorem voteResp_eq (th : Config n) (s : Snapshot n) (m : Packet n) (h : m.mterm = termAt s m) :
    voteResp th s m =
      if m.mvoteGranted then noteVote th s m (!present s m) else discard th s m := by
  conv => lhs; whnf
  erw [ite_eq_left h]
  change ((if m.mvoteGranted then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit)
    th (source th s)) = _
  split
  ·
    let grants : Members n := FinmapLike.get s.votesGranted m.mdest
    let after : Snapshot n := {source th s with
      votesGranted := FinmapLike.insert m.mdest (TSet.insert m.msource grants) s.votesGranted}
    change ((if ¬present s m then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit)
      th after) = _
    cases present s m <;> rfl
  · rfl

theorem appendResp_eq (th : Config n) (s : Snapshot n) (m : Packet n)
    (h : m.mterm = termAt s m) :
    appendResp th s m =
      if m.msuccess then updatePeer th s m true (m.mmatchIndex+1)
      else updatePeer th s m false (max (next s m - 1) 1) := by
  conv => lhs; whnf
  erw [ite_eq_left h]
  change ((if m.msuccess then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit)
    th (source th s)) = _
  split <;> rfl


def logOk (s : Snapshot n) (m : Packet n) : Bool :=
  decide (m.mprevLogIndex = 0 ∨
    (m.mprevLogIndex > 0 ∧ m.mprevLogIndex ≤ (logAt s m).length ∧
     (logAt s m)[m.mprevLogIndex - 1]?.map logEntry.term = some m.mprevLogTerm))

def applied (s : Snapshot n) (m : Packet n) : Prop :=
  m.mentries = [] ∨ (m.mentries ≠ [] ∧ (logAt s m).length ≥ m.mprevLogIndex+1 ∧
    (logAt s m)[m.mprevLogIndex+1-1]?.map logEntry.term = m.mentries.head?.map logEntry.term)

def differs (s : Snapshot n) (m : Packet n) : Prop :=
  m.mentries ≠ [] ∧ (logAt s m).length ≥ m.mprevLogIndex+1 ∧
    (logAt s m)[m.mprevLogIndex+1-1]?.map logEntry.term ≠ m.mentries.head?.map logEntry.term

instance (s : Snapshot n) (m : Packet n) : Decidable (applied s m) := by
  unfold applied; infer_instance

instance (s : Snapshot n) (m : Packet n) : Decidable (differs s m) := by
  unfold differs; infer_instance

def accepted (th : Config n) (s : Snapshot n) (m : Packet n) :=
  if applied s m then
    if m.mcommitIndex = committed s m then answerAppend th s m true (m.mprevLogIndex + m.mentries.length)
    else []
  else if differs s m then trim th s m
  else if m.mentries ≠ [] ∧ (logAt s m).length = m.mprevLogIndex then extend th s m
  else []

def handleAppend (th : Config n) (s : Snapshot n) (m : Packet n) :=
  if m.mterm < termAt s m ∨
      (m.mterm = termAt s m ∧ role s m.mdest = .Follower ∧ ¬logOk s m) then
    answerAppend th s m false 0
  else if m.mterm = termAt s m ∧ role s m.mdest = .Candidate then follow th s m
  else if m.mterm = termAt s m ∧ role s m.mdest = .Follower ∧ logOk s m then
    accepted th s m
  else []

theorem appendReq_eq (th : Config n) (s : Snapshot n) (m : Packet n)
    (h : m.mterm ≤ termAt s m) : appendReq th s m = handleAppend th s m := by
  conv => lhs; whnf
  erw [ite_eq_left h]
  unfold handleAppend
  change ((if m.mterm < termAt s m ∨
          (m.mterm = termAt s m ∧ role s m.mdest = .Follower ∧ ¬logOk s m) then _ else _ :
      VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit) th (source th s)) = _
  split
  · rfl
  change ((if m.mterm = termAt s m ∧ role s m.mdest = .Candidate then _ else _ :
      VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit) th (source th s)) = _
  split
  · rfl
  change ((if m.mterm = termAt s m ∧ role s m.mdest = .Follower ∧ logOk s m then _ else _ :
      VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit) th (source th s)) = _
  split
  case isFalse => rfl
  unfold accepted
  change ((if applied s m then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit)
    th (source th s)) = _
  split
  · conv => lhs; whnf
    by_cases same : m.mcommitIndex = committed s m
    · erw [ite_eq_left same, ite_eq_left same]
      rfl
    · erw [ite_eq_right same, ite_eq_right same]
      rfl
  change ((if differs s m then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit)
    th (source th s)) = _
  split
  · rfl
  change ((if _h : m.mentries ≠ [] ∧ (logAt s m).length = m.mprevLogIndex then _ else _ :
      VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit) th (source th s)) = _
  split
  · rename_i h
    have piece : m.mentries.take 1 = [m.mentries.head h.1] := by
      generalize m.mentries = xs at *
      cases xs
      · exact absurd rfl h.1
      · rfl
    unfold extend
    rw [piece]
    rfl
  · rfl

end RaftReceive
