module

public import Veil

/-!
This example follows Lamport's lecture specifications Consensus, Voting, and Paxos.

https://github.com/tlaplus/Examples/tree/47b0e2cc0268836b89f5ce451f38e5df5f1cf773/specifications/PaxosHowToWinATuringAward

Booleans represent set membership. `none` represents ballot −1 or the
missing initial value. `ballotNumber` embeds the ballot type in the natural
numbers, so the same definitions work for Nat and for bounded TLC instances.
The refinement check accounts for TLA+'s stuttering closure by allowing
equal projected states.
-/

@[expose] public section

namespace PaxosRefinement

@[reducible] def ballotRank (ballotNumber : ballot → Nat) (b : Option ballot) : Nat :=
  match b with
  | none => 0
  | some n => ballotNumber n + 1

abbrev DidNotVoteAt (votes : acceptor → ballot → value → Bool)
    (a : acceptor) (b : ballot) : Prop :=
  ∀ v, ¬ votes a b v

abbrev ShowsSafeAt [Membership acceptor quorum] (ballotNumber : ballot → Nat)
    (votes : acceptor → ballot → value → Bool) (maxBal : acceptor → Option ballot)
    (Q : quorum) (b : ballot) (v : value) : Prop :=
  (∀ a ∈ Q, ballotRank ballotNumber (some b) ≤ ballotRank ballotNumber (maxBal a)) ∧
  ∃ c : Option ballot,
    ballotRank ballotNumber c < ballotRank ballotNumber (some b) ∧
    (∀ n, c = some n → ∃ a ∈ Q, votes a n v) ∧
    (∀ d, ballotRank ballotNumber c < ballotRank ballotNumber (some d) →
      ballotNumber d < ballotNumber b → ∀ a ∈ Q, DidNotVoteAt votes a d)

end PaxosRefinement

end

open PaxosRefinement

veil module LectureConsensus

type value
relation chosen : value → Bool

#gen_state

after_init { chosen V := false }

ghost relation isEmpty := ∀ v, ¬ chosen v

action Choose (v : value) {
  require isEmpty
  chosen V := V = v
}

safety [Inv] ∀ v w, chosen v → chosen w → v = w

termination true

#gen_spec

-- Veil's generated verification conditions establish agreement parametrically.
prove_veil_invariant_goal initializer Inv using wp by
  done

prove_veil_invariant_goal Choose Inv using wp by
  done

-- Matches `MCConsensus.tla` with `MCConsensus.cfg`.
-- From the project root, run `lake env lean Examples/TLA/PaxosRefinement.lean`.
-- Veil and TLC both complete with 4 distinct states and agree on Inv.
--
-- `Fin 3` represents Value = {a, b, c}. The `Inv` safety clause checks
-- Cardinality(chosen) ≤ 1 and the type enforces chosen ⊆ Value. The finite
-- instance makes chosen finite. `termination true` matches CHECK_DEADLOCK FALSE.
#model_check interpreted { value := Fin 3 } {} (sequential := true)

end LectureConsensus

veil module LectureVoting

type acceptor
type ballot
type value
type quorum
param ballotNumber : ballot → Nat
instantiate mem : Membership acceptor quorum

relation votes : acceptor → ballot → value → Bool
function maxBal : acceptor → Option ballot

#gen_state

assumption [quorumIntersection] ∀ q r : quorum, ∃ a : acceptor, a ∈ q ∧ a ∈ r
assumption [ballotNumbersUnique] ∀ b c, ballotNumber b = ballotNumber c → b = c

after_init {
  votes A B V := false
  maxBal A := none
}

ghost relation ChosenAt (b : ballot) (v : value) :=
  ∃ Q : quorum, ∀ a ∈ Q, votes a b v

ghost relation chosen (v : value) := ∃ b, ChosenAt b v

ghost relation CannotVoteAt (a : acceptor) (b : ballot) :=
  ballotRank ballotNumber (some b) < ballotRank ballotNumber (maxBal a) ∧
  DidNotVoteAt votes a b

ghost relation NoneOtherChoosableAt (b : ballot) (v : value) :=
  ∃ Q : quorum, ∀ a ∈ Q, votes a b v ∨ CannotVoteAt a b

ghost relation SafeAt (b : ballot) (v : value) :=
  ∀ c, ballotNumber c < ballotNumber b → NoneOtherChoosableAt c v

action IncreaseMaxBal (a : acceptor) (b : ballot) {
  require ballotRank ballotNumber (maxBal a) < ballotRank ballotNumber (some b)
  maxBal a := some b
}

action VoteFor (a : acceptor) (b : ballot) (v : value) {
  require ballotRank ballotNumber (maxBal a) ≤ ballotRank ballotNumber (some b)
  require DidNotVoteAt votes a b
  require ∀ c w, c ≠ a → votes c b w → w = v
  require ∃ Q : quorum, ShowsSafeAt ballotNumber votes maxBal Q b v
  votes a b v := true
  maxBal a := some b
}

invariant [VotesSafe] ∀ a b v, votes a b v → SafeAt b v
invariant [OneValuePerBallot] ∀ a c b v w, votes a b v → votes c b w → v = w

termination true

#gen_spec

-- Matches `MCVoting.tla` with `MCVoting.cfg`.
-- Veil and TLC both complete with 6,752 distinct states and agree on Inv.
-- PaxosRefinementChecks.lean checks the cfg property C!Spec on the reachable graph.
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

@[expose] public section

namespace PaxosRefinement

@[veil_decl]
inductive Message (acceptor ballot value : Type) where
  | phase1a (bal : ballot)
  | phase1b (acc : acceptor) (bal : ballot) (mbal : Option ballot) (mval : Option value)
  | phase2a (bal : ballot) (val : value)
  | phase2b (acc : acceptor) (bal : ballot) (val : value)
deriving Veil.Enumeration

end PaxosRefinement

end

veil module LecturePaxos

type acceptor
type ballot
type value
type quorum
param ballotNumber : ballot → Nat
instantiate mem : Membership acceptor quorum

function maxBal : acceptor → Option ballot
function maxVBal : acceptor → Option ballot
function maxVal : acceptor → Option value
relation msgs : Message acceptor ballot value → Bool

#gen_state

assumption [quorumIntersection] ∀ q r : quorum, ∃ a : acceptor, a ∈ q ∧ a ∈ r
assumption [ballotNumbersUnique] ∀ b c, ballotNumber b = ballotNumber c → b = c

after_init {
  maxBal A := none
  maxVBal A := none
  maxVal A := none
  msgs M := false
}

ghost relation votes (a : acceptor) (b : ballot) (v : value) := msgs (.phase2b a b v)

procedure Send (m : Message acceptor ballot value) {
  msgs m := true
}

action Phase1a (b : ballot) {
  Send (.phase1a b)
}

action Phase1b (a : acceptor) {
  let b ← pick ballot
  assume msgs (.phase1a b) ∧
    ballotRank ballotNumber (maxBal a) < ballotRank ballotNumber (some b)
  Send (.phase1b a b (maxVBal a) (maxVal a))
  maxBal a := some b
}

-- Membership in the two sets of 1b messages used by Phase2a.
ghost relation Q1b (Q : quorum) (b : ballot) (a : acceptor)
    (c : Option ballot) (w : Option value) :=
  a ∈ Q ∧ msgs (.phase1b a b c w)

ghost relation Q1bv (Q : quorum) (b : ballot) (a : acceptor)
    (c : ballot) (w : Option value) :=
  Q1b Q b a (some c) w

action Phase2a (b : ballot) (v : value) {
  require ¬ ∃ w, msgs (.phase2a b w)
  let Q ← pick quorum
  assume ∀ a ∈ Q, ∃ c w, Q1b Q b a c w
  require (¬ ∃ a c w, Q1bv Q b a c w) ∨
    (∃ a c, Q1bv Q b a c (some v) ∧
      ∀ a' c' w, Q1bv Q b a' c' w → ballotNumber c' ≤ ballotNumber c)
  Send (.phase2a b v)
}

action Phase2b (a : acceptor) {
  let b ← pick ballot
  let v ← pick value
  assume msgs (.phase2a b v) ∧
    ballotRank ballotNumber (maxBal a) ≤ ballotRank ballotNumber (some b)
  maxBal a := some b
  maxVBal a := some b
  maxVal a := some v
  Send (.phase2b a b v)
}

invariant [maxBalGeMaxVBal]
  ∀ a, ballotRank ballotNumber (maxVBal a) ≤ ballotRank ballotNumber (maxBal a)
invariant [maxValMatchesVote]
  ∀ a, (maxVBal a = none → maxVal a = none) ∧
    ∀ b, maxVBal a = some b → ∃ v, maxVal a = some v ∧ votes a b v
invariant [phase1bSound]
  ∀ a b c w, msgs (.phase1b a b c w) →
    ballotRank ballotNumber (some b) ≤ ballotRank ballotNumber (maxBal a) ∧
    ∀ n, c = some n → ∃ v, w = some v ∧ votes a n v
invariant [phase2aSafe]
  ∀ b v, msgs (.phase2a b v) → ∃ Q : quorum,
    ShowsSafeAt ballotNumber (fun a c w => msgs (.phase2b a c w)) maxBal Q b v
invariant [phase2aUnique]
  ∀ b v w, msgs (.phase2a b v) → msgs (.phase2a b w) → v = w
invariant [phase2bSound]
  ∀ a b v, votes a b v →
    ballotRank ballotNumber (some b) ≤ ballotRank ballotNumber (maxVBal a) ∧
    msgs (.phase2a b v)

termination false

#gen_spec

-- Matches `MCPaxos.tla` with `MCPaxosTiny.cfg`.
-- Veil and TLC both complete with 3,921 distinct states and agree on Inv.
-- PaxosRefinementChecks.lean checks the cfg property V!Spec on the reachable graph.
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
