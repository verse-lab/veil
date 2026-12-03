# Paxos refines Voting, and Voting refines Consensus

These are the three specifications from Lamport’s *Paxos: How to Win a Turing Award*.
The map from Paxos to Voting keeps each acceptor’s highest promise and reads its
votes from sent phase 2b messages. The map from Voting to Consensus marks a value
as chosen when every acceptor in some quorum voted for it in the same ballot.
[Original TLA+ specifications and TLC models](https://github.com/tlaplus/Examples/tree/47b0e2cc0268836b89f5ce451f38e5df5f1cf773/specifications/PaxosHowToWinATuringAward)

## Models

| File | What it contains |
| --- | --- |
| [Models/Consensus.lean](Models/Consensus.lean) | The abstract `LectureConsensus` module. Its only action, `Choose`, selects a value when none has been chosen. Its safety property says that at most one value is chosen. |
| [Models/Voting.lean](Models/Voting.lean) | The intermediate `LectureVoting` module. Acceptors can raise their promised ballot or cast a vote. Quorum votes determine the chosen values. |
| [Models/Paxos.lean](Models/Paxos.lean) | The message type and the `LecturePaxos` module. Its four actions send phase 1a, 1b, 2a, and 2b messages and update acceptor state. |
| [Models/Definitions.lean](Models/Definitions.lean) | The ballot ordering and the predicates `DidNotVoteAt` and `ShowsSafeAt` shared by Voting and Paxos. |

## Refinement

| File | What it contains |
| --- | --- |
| [Refinement/ModelCheck.lean](Refinement/ModelCheck.lean) | Runs finite invariant checks for all three models and uses `#check_refinement compiled` to check the two maps on reachable states. |
| [Refinement/PaxosToVoting.lean](Refinement/PaxosToVoting.lean) | Defines `toVoting` and proves `paxosInitial` and `paxosRefinesVoting`. Each message action preserves the proof invariant and either stutters or matches a Voting action. |
| [Refinement/VotingToConsensus.lean](Refinement/VotingToConsensus.lean) | Defines `toConsensus` and proves `votingInitial` and `votingRefinesConsensus`. Voting agreement ensures each step either preserves the chosen values or matches `Choose`. |
| [Refinement/PaxosToConsensus.lean](Refinement/PaxosToConsensus.lean) | Composes the two simulations. Its final theorem, `paxosBehaviorRefinesConsensus`, maps every initialized infinite Paxos execution to a Consensus execution under the quorum and ballot assumptions. |
| [Refinement/Transitions.lean](Refinement/Transitions.lean) | Supplies both proofs with characterizations of the generated initial states and transitions, and lemmas about how votes and promises evolve. |

From the repository root, build both refinement steps and their composition with the first command. The second runs the finite checks.

```sh
lake build Examples.Refinement.Paxos.Refinement.PaxosToConsensus
lake build Examples.Refinement.Paxos.Refinement.ModelCheck
```

All finite refinement checks use two values and minimal majority quorums. The
four-acceptor instance uses each of the four possible three-acceptor quorums.
TLC checks the same maps with the same bounds and reaches the same distinct-state counts.

| Refinement | Acceptors | Ballots | Reachable states |
| --- | ---: | ---: | ---: |
| Voting → Consensus | 3 | 2 | 599 |
| Voting → Consensus | 3 | 3 | 6,752 |
| Paxos → Voting | 3 | 2 | 3,921 |
| Voting → Consensus | 4 | 2 | 3,009 |
| Paxos → Voting | 4 | 2 | 20,609 |
