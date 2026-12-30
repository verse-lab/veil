module

public import RowsModel
public import PacketsModel
public import AppendModel
public import ElectionModel
public import VoteModel
public import ReplicateModel
public import CommitModel
public import ReceiveDecode

/-! Composition of the eight machine routines. All label cases use
the word outputs and decoders, including the term-3 candidate produced
by Timeout. The state constraint is applied by the checker later. -/

@[expose] public section

namespace RaftActions
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

abbrev Action (n : Nat) := Raft.Label (Server n) (Members n) serverStates_IndT
  (Messages n) (Voters n) (Elections n) Logs

structure Fits (th : Config n) (s : Snapshot n) : Prop where
  size : n < 2 ^ 63
  counts : fitsCounts s
  packets : (RaftTimeout.packets s).length < 2 ^ 64
  append : ∀ i, RaftAppend.Fits th s i
  vote : ∀ i, RaftVote.Fits s i
  replicate : ∀ i j, RaftReplicate.Fits s i j
  advance : ∀ i, RaftCommit.Fits (RaftCommit.input th s i)
  previous : RaftCommit.encodable (RaftCommit.old s)
  incoming : ∀ m ∈ RaftTimeout.packets s, RaftReceive.Fits (RaftReceive.input s m)

omit [NeZero n] in
theorem Fits.logSize {th : Config n} {s : Snapshot n} (h : Fits th s) (i : Server n) :
    (RaftElection.logAt s i).length+1 < 2 ^ 64 := by
  have small : (RaftElection.logAt s i).length < 2^63 := (h.replicate i i).entries
  omega

def execute (l : Action n) (th : Config n) (s : Snapshot n) : Outcomes n :=
  match l with
  | .Restart i => RaftRows.outcomes th s (RaftRows.step .restart (RaftRows.pack s) i)
  | .Timeout i => RaftRows.outcomes th s (RaftRows.step .timeout (RaftRows.pack s) i)
  | .RequestVote i j =>
    RaftVote.outcomes th s (RaftVote.send (encode (role s i)) (RaftVote.header s i 0)
      (.ofNat 64 j.val) (RaftVote.dictionary s))
  | .BecomeLeader i =>
    RaftElection.outcomes th s i (RaftElection.elect (RaftElection.input s i) (.ofNat 64 (servers th)))
  | .ClientRequest i => RaftAppend.decode th s i (RaftAppend.result th s i)
  | .AppendEntries i j => RaftReplicate.outcomes th s (RaftReplicate.result s i j 0)
  | .AdvanceCommitIndex i => RaftCommit.outcomes th s i (RaftCommit.result (RaftCommit.input th s i))
  | .DuplicateMessage => RaftPackets.outputs th s (RaftPackets.enumerate true (RaftPackets.entries s))
  | .DropMessage => RaftPackets.outputs th s (RaftPackets.enumerate false (RaftPackets.entries s))
  | .Receive =>
    RaftReceive.outcomes th s (fun m => RaftReceive.words (RaftReceive.Policy.run (RaftReceive.input s m)))

theorem exact_action (th : Config n) (s : Snapshot n) (bounds : inBounds th s)
    (h : Fits th s) (l : Action n) :
    letI : LogSwitch := ⟨false⟩
    execute l th s =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs l th s := by
  cases l with
  | Restart i => exact RaftRows.successors th s i .restart bounds
  | Timeout i => exact RaftRows.successors th s i .timeout bounds
  | RequestVote i j => exact RaftVote.successors th s i j 0 bounds (h.vote i)
  | BecomeLeader i => exact RaftElection.successors th s i bounds h.size (h.logSize i)
  | ClientRequest i => exact RaftAppend.successors th s i bounds (h.append i)
  | AppendEntries i j => exact RaftReplicate.successors th s i j 0 bounds (h.replicate i j)
  | AdvanceCommitIndex i =>
    exact RaftCommit.successors th s i bounds (h.advance i) (h.append i).entries h.previous
  | DuplicateMessage => exact RaftPackets.successors th s true h.packets h.counts
  | DropMessage => exact RaftPackets.successors th s false h.packets h.counts
  | Receive => exact RaftReceive.successors th s h.incoming

def transitions (th : Config n) (s : Snapshot n) :=
  Extract.transitionsOfLabelsRev execute (fun l _ => l) th s
    (Enumeration.allValues : List (Action n)).reverse ⟨[], []⟩

private theorem transitions_congr {ρ σ κ : Type}
    {f g : κ → VeilMultiExecM Choice Int ρ σ Unit} (th : ρ) (s : σ)
    (eq : ∀ l, f l th s = g l th s) (ls : List κ) (acc : Transitions κ Int σ) :
    Extract.transitionsOfLabelsRev f (fun l _ => l) th s ls acc =
      Extract.transitionsOfLabelsRev g (fun l _ => l) th s ls acc := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    rw [Extract.transitionsOfLabelsRev, Extract.transitionsOfLabelsRev, eq]
    split <;> apply ih

theorem exact_transitions (th : Config n) (s : Snapshot n) (bounds : inBounds th s) (h : Fits th s) :
    letI : LogSwitch := ⟨false⟩
    transitions th s =
      (Raft.enumerableTransitionSystem (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs th).tr th s := by
  letI : LogSwitch := ⟨false⟩
  exact transitions_congr th s (exact_action th s bounds h) _ _

end RaftActions
