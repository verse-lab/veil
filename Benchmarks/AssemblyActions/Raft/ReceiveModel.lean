module

public import ReplicateModel

/-! The message choice in Raft.Receive is the same positive-count
enumeration as DropMessage. Each handler consumes the immutable source
snapshot independently, including the UpdateAllLogs history change. -/

@[expose] public section

namespace RaftReceive
open Veil Raft RaftTimeout

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def run (th : Config n) (s : Snapshot n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.Receive.ext.extracted (Config n) (Snapshot n) (Server n) (Members n)
    serverStates_IndT (Messages n) (Voters n) (Elections n) Logs th s

abbrev source (th : Config n) (s : Snapshot n) := bagState th s s.messages

def success (s : Snapshot n) : Outcomes n := [([], DivM.res (.ok (), s))]

def upgrade (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  success { source th s with
    currentTerm := FinmapLike.insert m.mdest m.mterm s.currentTerm
    state := FinmapLike.insert m.mdest serverStates_IndT.Follower s.state
    votedFor := FinmapLike.insert m.mdest (none : Option (Server n)) s.votedFor }

def discard (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  bagSuccess th s (discardMap s m)

def voteReq (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  letI : LogSwitch := ⟨false⟩
  (Raft.HandleRequestVoteRequest.extracted (Config n) (Snapshot n) (Server n) (Members n)
    serverStates_IndT (Messages n) (Voters n) (Elections n) Logs m.mdest m.msource m).val
      th (source th s)

def voteResp (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  letI : LogSwitch := ⟨false⟩
  (Raft.HandleRequestVoteResponse.extracted (Config n) (Snapshot n) (Server n) (Members n)
    serverStates_IndT (Messages n) (Voters n) (Elections n) Logs m.mdest m.msource m).val
      th (source th s)

def appendReq (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  letI : LogSwitch := ⟨false⟩
  (Raft.HandleAppendEntriesRequest.extracted (Config n) (Snapshot n) (Server n) (Members n)
    serverStates_IndT (Messages n) (Voters n) (Elections n) Logs m.mdest m.msource m).val
      th (source th s)

def appendResp (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  letI : LogSwitch := ⟨false⟩
  (Raft.HandleAppendEntriesResponse.extracted (Config n) (Snapshot n) (Server n) (Members n)
    serverStates_IndT (Messages n) (Voters n) (Elections n) Logs m.mdest m.msource m).val
      th (source th s)

def dispatch (th : Config n) (s : Snapshot n) (m : Packet n) : Outcomes n :=
  if m.mterm > term s m.mdest then upgrade th s m
  else if m.mtype = .RequestVoteRequest then voteReq th s m
  else if m.mtype = .RequestVoteResponse then
    if m.mterm < term s m.mdest then discard th s m else voteResp th s m
  else if m.mtype = .AppendEntriesRequest then appendReq th s m
  else if m.mterm < term s m.mdest then discard th s m else appendResp th s m

private theorem filtered {α : Type} (xs : List α) (p : α → Prop) [DecidablePred p] :
    (xs.filterMap fun x => if h : p x then some (⟨x, h⟩ : Subtype p) else none).unattach =
      xs.filter (fun x => decide (p x)) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    by_cases v : p h <;> simp [v, ih]

theorem extracted (th : Config n) (s : Snapshot n) :
    run th s = ((packets s).attach.filter fun m => decide ((lookup s m.val).getD 0 > 0)).flatMap
        fun m => dispatch th s m.val := by
  conv => lhs; whnf
  conv => rhs; whnf
  congr 2
  rotate_left
  · exact filtered (packets s).attach (fun m => (lookup s m.val).getD 0 > 0)
  funext x
  let m := x.val
  change ((if m.mterm > term s m.mdest then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit) th (source th s)) = _
  unfold dispatch
  by_cases newer : m.mterm > term s m.mdest
  · erw [ite_eq_left newer, ite_eq_left newer]
    conv => lhs; whnf
    erw [ite_eq_left newer]
    rfl
  erw [ite_eq_right newer, ite_eq_right newer]
  split
  · rfl
  split
  · change ((if m.mterm < term s m.mdest then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit) th (source th s)) = _
    split <;> rename_i h
    · conv => lhs; whnf
      erw [ite_eq_left h]
      rfl
    · rfl
  split
  · rfl
  change ((if m.mterm < term s m.mdest then _ else _ : VeilMultiExecM Choice Int (Config n) (Snapshot n) PUnit) th (source th s)) = _
  split <;> rename_i h
  · conv => lhs; whnf
    erw [ite_eq_left h]
    rfl
  · rfl

end RaftReceive
