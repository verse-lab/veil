module

public import Election
public import RowsModel
public import RaftElectionModel

@[expose] public section

namespace RaftElection
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

abbrev logAt (s : Snapshot n) (i : Server n) : List logEntry := FinmapLike.get s.log i

def input (s : Snapshot n) (i : Server n) : Data :=
  ⟨encode (role s i), .ofNat 64 (term s i), .ofNat 64 (granted s i),
    .ofNat 64 (logAt s i).length⟩

/-- All peers share the initial next and match values. The immutable log,
vote set and voter log can be referenced directly in the election history. -/
def snapshot (th : Config n) (s : Snapshot n) (i : Server n) (x : Data) : Snapshot n :=
  let event : Election (Server n) (Members n) (Voters n) :=
    { eterm := x.term.toNat, eleader := i, elog := logAt s i,
      evotes := FinmapLike.get s.votesGranted i, evoterLog := FinmapLike.get s.voterLog i }
  { s with
    state := FinmapLike.insert i (RaftRows.asRole x.role) s.state
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
    nextIndex := RaftRows.field fun (j, k) =>
      if i = j then x.first.toNat else FinmapLike.get s.nextIndex (j,k)
    matchIndex := RaftRows.field fun (j, k) =>
      if i = j then x.second.toNat else FinmapLike.get s.matchIndex (j,k)
    elections := TSet.insert event s.elections }

def outcomes (th : Config n) (s : Snapshot n) (i : Server n) (result : W × Data) :
    Outcomes n :=
  if result.1 = 0 then [] else [([], DivM.res (.ok (), snapshot th s i result.2))]

theorem snapshot_correct (th : Config n) (s : Snapshot n) (i : Server n)
    (bounds : inBounds th s) (logSize : (logAt s i).length+1 < 2 ^ 64) :
    snapshot th s i (elected (input s i)) = leaderState th s i := by
  have t := (bound_iff th s).mp bounds i
  have short : term s i < 2^64 := by omega
  simp only [snapshot, leaderState, elected, input, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt short, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt logSize),
    show (1 : W).toNat = 1 by rfl, show (0 : W).toNat = 0 by rfl, Nat.mod_eq_of_lt logSize]
  congr 1
  all_goals first | rfl | apply RaftRows.field_ext
  all_goals intro j; change Server n × Server n at j; rcases j with ⟨j, k⟩
  all_goals rw [RaftRows.get_field, RaftRows.get_fill]

theorem successors (th : Config n) (s : Snapshot n) (i : Server n) (bounds : inBounds th s)
    (size : n < 2 ^ 63) (logSize : (logAt s i).length+1 < 2 ^ 64) :
    letI : LogSwitch := ⟨false⟩
    outcomes th s i (elect (input s i) (.ofNat 64 (servers th))) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs (.BecomeLeader i) th s := by
  change _ = runBecomeLeader th s i
  rw [← becomeLeader_correct th s i (count_bound (FinmapLike.get s.votesGranted i) size)
    (count_bound th.Server size)]
  change outcomes th s i (elect (input s i) _) =
    decodeBecomeLeader th s i (becomeLeader (input s i).role (input s i).first _)
  unfold elect becomeLeader
  split
  · simp only [outcomes, decodeBecomeLeader, show (1 : W) ≠ 0 by decide, ite_false, ite_true,
      snapshot_correct th s i bounds logSize]
  · rfl

end RaftElection
