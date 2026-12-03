module

import all Examples.TLA.PaxosRefinement
meta import Examples.TLA.PaxosRefinement

namespace PaxosRefinement

open Veil
set_option synthInstance.maxSize 4096
open scoped LectureConsensus LectureVoting LecturePaxos

/-- Check the two refinement obligations on the complete reachable graph.
Use the generated executable transition systems for both levels. The state
representations provide equality and hashing for the visited set. -/
def checkRefinement [BEq σ] [Hashable σ] [BEq τ] [Display τ] [Display l]
    (concreteInit : List σ) (concreteNext : σ → Transitions l Int σ)
    (abstractInit : List τ) (abstractNext : τ → Transitions k Int τ)
    (project : σ → τ) : IO Nat := do
  if concreteInit.isEmpty then
    throw (IO.userError "Concrete specification has no initial states")
  for s in concreteInit do
    unless abstractInit.contains (project s) do
      throw (IO.userError "The projected initial state is not an abstract initial state")
  let mut seen := Std.HashSet.ofList concreteInit
  let mut states := seen.toArray
  let mut index := 0
  while inBounds : index < states.size do
    let s := states[index]
    let projectedPre := project s
    let outgoing := concreteNext s
    unless outgoing.failures.isEmpty do
      throw (IO.userError s!"Assertion failure while exploring concrete state {index}")
    let abstractSteps := (abstractNext projectedPre).successes
    for (label, s') in outgoing.successes do
      let projectedPost := project s'
      unless projectedPre == projectedPost || abstractSteps.any (fun (_, t') => t' == projectedPost) do
        throw (IO.userError s!"No abstract match for {Display.display label} at state {index}.
Projected before: {Display.display projectedPre}
Projected after: {Display.display projectedPost}")
      unless seen.contains s' do
        seen := seen.insert s'
        states := states.push s'
    index := index + 1
  return seen.size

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

#eval do
  let smallVoting := finiteVoting 1
  let largeVoting := finiteVoting 2
  let small ← checkRefinement smallVoting.initStates (smallVoting.tr {}) finiteConsensus.initStates
    (finiteConsensus.tr {}) (votingToConsensus (maxBallot := 1))
  let large ← checkRefinement largeVoting.initStates (largeVoting.tr {}) finiteConsensus.initStates
    (finiteConsensus.tr {}) (votingToConsensus (maxBallot := 2))
  IO.println s!"Voting → Consensus checked on {[small, large]} states for maxBallot = 1, 2"
  let paxos := finitePaxos 1
  let voting := finiteVoting 1
  let count ← checkRefinement paxos.initStates (paxos.tr {}) voting.initStates (voting.tr {})
    paxosToVoting
  IO.println s!"Paxos → Voting checked on {count} states for maxBallot = 1"

end PaxosRefinement
