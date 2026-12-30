module

public import RaftElectionModel
public import NetworkModel
public import ClientModel
public import InvariantModel

/-! Composition for the actual extracted Raft transition system. The model
parameters and current state are inputs. State reconstruction, candidate
enumeration and four actions still use Lean. -/

@[expose] public section

namespace RaftExecution
open Veil Raft RaftTimeout

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

abbrev Action (n : Nat) := Raft.Label (Server n) (Members n) serverStates_IndT
  (Messages n) (Voters n) (Elections n) Logs

/-- Raw transitions include timeouts that the TermBound filter will later
discard. Use the original action for these terms. The direct machine theorem
for constrained timeouts applies to every source satisfying TermBound. -/
def rawTimeout (th : Config n) (s : Snapshot n) (i : Server n) : Outcomes n :=
  if term s i < 2 then
    decode th s i (timeout (encode (role s i)) (.ofNat 64 (term s i)))
  else extracted th s i

theorem rawTimeout_correct (th : Config n) (s : Snapshot n) (i : Server n) :
    rawTimeout th s i = extracted th s i := by
  unfold rawTimeout
  split
  · rename_i small
    rw [extracted_eq]
    generalize term s i = k at *
    generalize role s i = r
    have choices : k = 0 ∨ k = 1 := by omega
    rcases choices with rfl | rfl <;> cases r <;> rfl
  · rfl

def execute (label : Action n) (th : Config n) (s : Snapshot n) : Outcomes n :=
  letI : LogSwitch := ⟨false⟩
  match label with
  | .Timeout i => rawTimeout th s i
  | .RequestVote i j =>
    decodeRequestVote th s i j
      (requestVote (encode (role s i)) (.ofNat 64 ((prior s i j).getD 0)))
  | .BecomeLeader i =>
    decodeBecomeLeader th s i
      (becomeLeader (encode (role s i)) (.ofNat 64 (granted s i)) (.ofNat 64 (servers th)))
  | .ClientRequest i =>
    clientDecode th s i (client (encode (role s i)) (countWord (requests s))
      (.ofNat 64 th.MaxClientRequests))
  | .DuplicateMessage => netRows th s 1
  | .DropMessage => netRows th s 0
  | .Restart i => Raft.Restart.ext.extracted (Config n) (Snapshot n) (Server n) (Members n)
      serverStates_IndT (Messages n) (Voters n) (Elections n) Logs i th s
  | .AppendEntries i j => Raft.AppendEntries.ext.extracted (Config n) (Snapshot n) (Server n)
      (Members n) serverStates_IndT (Messages n) (Voters n) (Elections n) Logs i j th s
  | .AdvanceCommitIndex i => Raft.AdvanceCommitIndex.ext.extracted (Config n) (Snapshot n)
      (Server n) (Members n) serverStates_IndT (Messages n) (Voters n) (Elections n) Logs i th s
  | .Receive => Raft.Receive.ext.extracted (Config n) (Snapshot n) (Server n) (Members n)
      serverStates_IndT (Messages n) (Voters n) (Elections n) Logs th s

/-- Representation conditions at the ABI of the word functions. -/
structure Fits (th : Config n) (s : Snapshot n) : Prop where
  size : n < 2^63
  limit : th.MaxClientRequests < 2^63
  current : requests s < 2^63
  counts : fitsCounts s
  voteCounts : ∀ i j, (prior s i j).getD 0 < 2^63

theorem actions_correct (th : Config n) (s : Snapshot n) (h : Fits th s) (l : Action n) :
    letI : LogSwitch := ⟨false⟩
    Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
      (Messages n) (Voters n) (Elections n) Logs l th s = execute l th s := by
  letI : LogSwitch := ⟨false⟩
  cases l with
  | Timeout i => exact (rawTimeout_correct th s i).symm
  | RequestVote i j => exact (requestVote_correct th s i j (h.voteCounts i j)).symm
  | BecomeLeader i =>
    exact (becomeLeader_correct th s i
      (count_bound (FinmapLike.get s.votesGranted i) h.size) (count_bound th.Server h.size)).symm
  | ClientRequest i => exact (client_correct th s i (Nat.lt_trans h.limit (by decide))).symm
  | DuplicateMessage => exact (duplicate_correct th s h.counts).symm
  | DropMessage => exact (drop_correct th s h.counts).symm
  | _ => rfl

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

/-- Exact raw successors and failures, in the original order, before Veil
filters by the unchanged state constraint. -/
theorem transitions_correct (th : Config n) (s : Snapshot n) (h : Fits th s) :
    letI : LogSwitch := ⟨false⟩
    (Raft.enumerableTransitionSystem (Server n) (Members n) serverStates_IndT
      (Messages n) (Voters n) (Elections n) Logs th).tr th s =
      Extract.transitionsOfLabelsRev execute (fun l _ => l) th s
        (Enumeration.allValues : List (Action n)).reverse ⟨[], []⟩ := by
  letI : LogSwitch := ⟨false⟩
  exact transitions_congr th s (actions_correct th s h) _ _

end RaftExecution
