# Paxos refines Voting, and Voting refines Consensus

These are the three specifications from Lamport’s *Paxos: How to Win a Turing Award*.
The map from Paxos to Voting keeps each acceptor’s highest promise and reads its
votes from sent phase 2b messages. The map from Voting to Consensus marks a value
as chosen when every acceptor in some quorum voted for it in the same ballot.
[Original TLA+ specifications and TLC models](https://github.com/tlaplus/Examples/tree/47b0e2cc0268836b89f5ce451f38e5df5f1cf773/specifications/PaxosHowToWinATuringAward)

## Specifications

| File | What it contains |
| --- | --- |
| [Consensus.lean](Consensus.lean) | The abstract `LectureConsensus` module. Its only action, `Choose`, selects a value when none has been chosen. Its safety property says that at most one value is chosen. |
| [Voting.lean](Voting.lean) | The intermediate `LectureVoting` module. Acceptors can raise their promised ballot or cast a vote. Quorum votes determine the chosen values. |
| [Paxos.lean](Paxos.lean) | The message type and the `LecturePaxos` module. Its four actions send phase 1a, 1b, 2a, and 2b messages and update acceptor state. |
| [Definitions.lean](Definitions.lean) | The ballot ordering and the predicates `DidNotVoteAt` and `ShowsSafeAt` shared by Voting and Paxos. |

## Verification

| File | What it contains |
| --- | --- |
| [ModelCheck.lean](ModelCheck.lean) | Runs the finite invariant checks for all three modules, defines executable versions of both refinement maps, and checks them against the reachable states of the Voting and Paxos instances. |
| [Refinement.lean](Refinement.lean) | Proves that both maps preserve initialization, exports the two simulations, and composes them. Its final theorem, `paxosBehaviorRefinesConsensus`, maps every initialized infinite Paxos execution to a Consensus execution under the quorum and ballot assumptions. |
| [Proof/Steps.lean](Proof/Steps.lean) | Characterizes the generated initial states and transitions as explicit guards and state updates. These lemmas connect the proofs to the Veil modules. |
| [Proof/Voting.lean](Proof/Voting.lean) | Defines `toConsensus`, proves voting agreement, and shows that each Voting step either leaves the chosen values unchanged or matches `Choose`. |
| [Proof/Paxos.lean](Proof/Paxos.lean) | Defines `toVoting` and proves that each Paxos message action preserves the supporting invariants and either stutters or matches a Voting action. |

From the repository root, run the target for the parametric proof or the finite model checks.

```sh
lake build Examples.Refinement.Paxos.Refinement
lake build Examples.Refinement.Paxos.ModelCheck
```

The finite refinement checks cover 599 and 6,752 reachable states for Voting
with two and three ballots, respectively, and 3,921 for the two-ballot Paxos model.
