module

public import Examples.Refinement.Paxos.Models.Consensus
public import Examples.Refinement.Paxos.Models.Voting
public import Examples.Refinement.Paxos.Models.Paxos
meta import Examples.Refinement.Paxos.Models.Consensus
meta import Examples.Refinement.Paxos.Models.Voting
meta import Examples.Refinement.Paxos.Models.Paxos

open PaxosRefinement
set_option synthInstance.maxSize 4096

veil module LectureConsensus

-- Matches `MCConsensus.tla` with `MCConsensus.cfg`.
-- From the project root, run `lake build Examples.Refinement.Paxos.Refinement.ModelCheck`.
-- Veil and TLC both complete with 4 distinct states and agree on Inv.
--
-- `Fin 3` represents Value = {a, b, c}. The `Inv` safety clause checks
-- Cardinality(chosen) ≤ 1 and the type enforces chosen ⊆ Value. The finite
-- instance makes chosen finite. Veil’s default permits stopping, as in CHECK_DEADLOCK FALSE.
#model_check compiled { value := Fin 3 } {}

end LectureConsensus

veil module LectureVoting

-- Matches `MCVoting.tla` with `MCVoting.cfg`.
-- Veil and TLC both complete with 6,752 distinct states and agree on Inv.
-- The refinement check below checks the cfg property C!Spec on the reachable graph.
--
-- The acceptors are Fin 3, the values Fin 2, and the ballots Fin 3 (0..2).
-- MinQuorum (Fin 3) enumerates the three pairs of acceptors. Fin.val sends a
-- ballot to its TLA+ number, and none stands for −1 in maxBal.
-- The two invariants check Inv, with TypeOK provided by the field types.
-- The checker validates quorum intersection and the injective ballot numbering
-- before exploring. Veil’s default permits stopping, as in CHECK_DEADLOCK FALSE.
#model_check compiled
  { acceptor := Fin 3, ballot := Fin 3, value := Fin 2, quorum := MinQuorum (Fin 3),
    ballotNumber := Fin.val } {}

end LectureVoting

veil module LecturePaxos

-- Matches `MCPaxos.tla` with `MCPaxosTiny.cfg`.
-- Veil and TLC both complete with 3,921 distinct states and agree on Inv.
-- The refinement check below checks the cfg property V!Spec on the reachable graph.
--
-- The acceptors are Fin 3, the values Fin 2, and the ballots Fin 2 (0..MaxBallot
-- where MaxBallot = 1). MinQuorum (Fin 3) enumerates the three pairs of acceptors.
-- Fin.val sends a ballot to its TLA+ number. The two uses of none represent
-- −1 and the model value None. The invariants check Inv, with TypeOK provided
-- by the field types. The checker validates both assumptions before exploring.
-- `termination false` matches TLC's default deadlock checking.
#model_check compiled
  { acceptor := Fin 3, ballot := Fin 2, value := Fin 2, quorum := MinQuorum (Fin 3),
    ballotNumber := Fin.val } {}

end LecturePaxos

namespace PaxosRefinement

open Veil Refinement
open scoped LectureConsensus LectureVoting LecturePaxos

abbrev Acceptor (nodes : Nat) := Fin nodes
abbrev Value := Fin 2
abbrev Quorum (nodes : Nat) := MinQuorum (Acceptor nodes)
abbrev Ballot (maxBallot : Nat) := Fin (maxBallot + 1)

abbrev VotingState (nodes maxBallot : Nat) [NeZero nodes] :=
  LectureVoting.State (LectureVoting.FieldConcreteType (Acceptor nodes) (Ballot maxBallot)
    Value (Quorum nodes) Fin.val)

abbrev PaxosState (nodes maxBallot : Nat) [NeZero nodes] :=
  LecturePaxos.State (LecturePaxos.FieldConcreteType (Acceptor nodes) (Ballot maxBallot)
    Value (Quorum nodes) Fin.val)

/-- Voting's quorum definition of the Consensus variable `chosen`. -/
def votingToConsensus {nodes maxBallot : Nat} [NeZero nodes] (s : VotingState nodes maxBallot) :
    LectureConsensus.State (LectureConsensus.FieldConcreteType Value) :=
  let votes := (LectureVoting.instFieldRepresentation (Acceptor nodes) (Ballot maxBallot)
    Value (Quorum nodes) Fin.val .votes).get s.votes
  let chosen (v : Value) := decide
    (∃ (b : Ballot maxBallot) (Q : Quorum nodes), ∀ a ∈ Q, votes a b v)
  let rep := LectureConsensus.instFieldRepresentation Value .chosen
  { chosen := rep.setSingle (none, ()) chosen default }

/-- Interpret every sent 2b as a vote and retain the promise of each acceptor. -/
def paxosToVoting {nodes maxBallot : Nat} [NeZero nodes] (s : PaxosState nodes maxBallot) :
    VotingState nodes maxBallot :=
  let paxosRep := LecturePaxos.instFieldRepresentation (Acceptor nodes) (Ballot maxBallot)
    Value (Quorum nodes) Fin.val
  let votingRep := LectureVoting.instFieldRepresentation (Acceptor nodes) (Ballot maxBallot)
    Value (Quorum nodes) Fin.val
  let seen := (paxosRep .msgs).get s.msgs
  { maxBal := (votingRep .maxBal).setSingle (none, ()) ((paxosRep .maxBal).get s.maxBal) default
    votes := (votingRep .votes).setSingle (none, none, none, ())
      (fun a b v => seen (.phase2b a b v)) default }

def finiteConsensus := LectureConsensus.enumerableTransitionSystem Value {}

local macro "finiteVoting" nodes:num maxBallot:num : term =>
  `(veil_dsimp_field_reads% LectureVoting.enumerableTransitionSystem (Acceptor $nodes)
    (Ballot $maxBallot) Value (Quorum $nodes) Fin.val {})

def finitePaxos (nodes maxBallot : Nat) [NeZero nodes] :=
  letI : LogSwitch := ⟨false⟩
  veil_dsimp_field_reads% LecturePaxos.enumerableTransitionSystem (Acceptor nodes)
    (Ballot maxBallot) Value (Quorum nodes) Fin.val {}

-- The expected counts independently match TLC's complete reachable graphs.
/-- info: ✅ No violation (explored 599 states) -/
#guard_msgs in
#check_refinement compiled (finiteVoting 3 1) refines finiteConsensus via
  { states := fun s => [votingToConsensus s], actions := .stuttering }

/-- info: ✅ No violation (explored 6752 states) -/
#guard_msgs in
#check_refinement compiled (finiteVoting 3 2) refines finiteConsensus via
  { states := fun s => [votingToConsensus s], actions := .stuttering }

/-- info: ✅ No violation (explored 3921 states) -/
#guard_msgs in
#check_refinement compiled (finitePaxos 3 1) refines (finiteVoting 3 1) via
  { states := fun s => [paxosToVoting s], actions := .stuttering }

-- Four acceptors, two ballots and two values. MinQuorum now selects three of four acceptors.
/-- info: ✅ No violation (explored 3009 states) -/
#guard_msgs in
#check_refinement compiled (finiteVoting 4 1) refines finiteConsensus via
  { states := fun s => [votingToConsensus s], actions := .stuttering }

/-- info: ✅ No violation (explored 20609 states) -/
#guard_msgs in
#check_refinement compiled (finitePaxos 4 1) refines (finiteVoting 4 1) via
  { states := fun s => [paxosToVoting s], actions := .stuttering }

end PaxosRefinement
