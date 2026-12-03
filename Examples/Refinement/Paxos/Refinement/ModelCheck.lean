module

public import Examples.Refinement.Paxos.Models.Consensus
public import Examples.Refinement.Paxos.Models.Voting
public import Examples.Refinement.Paxos.Models.Paxos
public import Veil.Refinement.ModelCheck
meta import Examples.Refinement.Paxos.Models.Consensus
meta import Examples.Refinement.Paxos.Models.Voting
meta import Examples.Refinement.Paxos.Models.Paxos
meta import Veil.Refinement.ModelCheck

open PaxosRefinement
set_option synthInstance.maxSize 4096

veil module LectureConsensus

-- Matches `MCConsensus.tla` with `MCConsensus.cfg`.
-- From the project root, run `lake build Examples.Refinement.Paxos.Refinement.ModelCheck`.
-- Veil and TLC both complete with 4 distinct states and agree on Inv.
--
-- `Fin 3` represents Value = {a, b, c}. The `Inv` safety clause checks
-- Cardinality(chosen) ≤ 1 and the type enforces chosen ⊆ Value. The finite
-- instance makes chosen finite. `termination true` matches CHECK_DEADLOCK FALSE.
#model_check interpreted { value := Fin 3 } {} (sequential := true)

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
-- before exploring. `termination true` matches CHECK_DEADLOCK FALSE.
#model_check interpreted
  { acceptor := Fin 3, ballot := Fin 3, value := Fin 2, quorum := MinQuorum (Fin 3),
    ballotNumber := Fin.val } {} (sequential := true)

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
#model_check interpreted
  { acceptor := Fin 3, ballot := Fin 2, value := Fin 2, quorum := MinQuorum (Fin 3),
    ballotNumber := Fin.val } {} (sequential := true)

end LecturePaxos

namespace PaxosRefinement

open Veil Refinement
open scoped LectureConsensus LectureVoting LecturePaxos

abbrev Acceptor := Fin 3
abbrev Value := Fin 2
abbrev Quorum := MinQuorum Acceptor
abbrev Ballot (maxBallot : Nat) := Fin (maxBallot + 1)

abbrev VotingState (maxBallot : Nat) :=
  LectureVoting.State (LectureVoting.FieldConcreteType Acceptor (Ballot maxBallot)
    Value Quorum Fin.val)

abbrev PaxosState (maxBallot : Nat) :=
  LecturePaxos.State (LecturePaxos.FieldConcreteType Acceptor (Ballot maxBallot)
    Value Quorum Fin.val)

/-- Voting's quorum definition of the Consensus variable `chosen`. -/
def votingToConsensus {maxBallot : Nat} (s : VotingState maxBallot) :
    LectureConsensus.State (LectureConsensus.FieldConcreteType Value) :=
  let votes := (LectureVoting.instFieldRepresentation Acceptor (Ballot maxBallot)
    Value Quorum Fin.val .votes).get s.votes
  let chosen (v : Value) := decide
    (∃ (b : Ballot maxBallot) (Q : Quorum), ∀ a ∈ Q, votes a b v)
  let rep := LectureConsensus.instFieldRepresentation Value .chosen
  { chosen := rep.setSingle (none, ()) chosen default }

/-- Interpret every sent 2b as a vote and retain the promise of each acceptor. -/
def paxosToVoting {maxBallot : Nat} (s : PaxosState maxBallot) : VotingState maxBallot :=
  let paxosRep := LecturePaxos.instFieldRepresentation Acceptor (Ballot maxBallot)
    Value Quorum Fin.val
  let votingRep := LectureVoting.instFieldRepresentation Acceptor (Ballot maxBallot)
    Value Quorum Fin.val
  let seen := (paxosRep .msgs).get s.msgs
  { maxBal := (votingRep .maxBal).setSingle (none, ()) ((paxosRep .maxBal).get s.maxBal) default
    votes := (votingRep .votes).setSingle (none, none, none, ())
      (fun a b v => seen (.phase2b a b v)) default }

def finiteConsensus := LectureConsensus.enumerableTransitionSystem Value {}

local macro "finiteVoting" n:num : term =>
  `(veil_dsimp_field_reads% LectureVoting.enumerableTransitionSystem Acceptor
    (Ballot $n) Value Quorum Fin.val {})

def finitePaxos (maxBallot : Nat) :=
  letI : LogSwitch := ⟨false⟩
  veil_dsimp_field_reads% LecturePaxos.enumerableTransitionSystem Acceptor
    (Ballot maxBallot) Value Quorum Fin.val {}

-- The expected counts independently match TLC's complete reachable graphs.
#eval do
  let ⟨small, _⟩ ← checkRefinement (finiteVoting 1) finiteConsensus (votingToConsensus (maxBallot := 1))
  let ⟨large, _⟩ ← checkRefinement (finiteVoting 2) finiteConsensus (votingToConsensus (maxBallot := 2))
  let ⟨paxos, _⟩ ← checkRefinement (finitePaxos 1) (finiteVoting 1) (paxosToVoting (maxBallot := 1))
  let check {σ l : Type} (r : CheckResult σ l) (expected : Nat) : IO Unit := do
    unless r.refines && r.explored == expected do
      throw (IO.userError s!"Refinement check returned {r.refines} after exploring {r.explored} states (expected {expected})")
  check small 599
  check large 6752
  check paxos 3921
  IO.println s!"Voting → Consensus checked on {small.explored} and {large.explored} states"
  IO.println s!"Paxos → Voting checked on {paxos.explored} states"

end PaxosRefinement
