module

public import Examples.Refinement.Paxos.Models.Consensus
public import Examples.Refinement.Paxos.Models.Voting
public import Examples.Refinement.Paxos.Models.Paxos

/-!
Characterizations of the three Veil models’ initial states and transitions,
and the monotonicity of votes and promises used by both simulations.
-/

@[expose] public section

namespace PaxosRefinement.Proof

open Veil
open scoped LecturePaxos LectureVoting LectureConsensus
open Classical
noncomputable section

variable {A B V Q : Type} [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
  [Membership A Q] {num : B → Nat}

abbrev Voting (A B V Q : Type) (num : B → Nat) :=
  LectureVoting.State (LectureVoting.FieldAbstractType A B V Q num)
abbrev Paxos (A B V Q : Type) (num : B → Nat) :=
  LecturePaxos.State (LecturePaxos.FieldAbstractType A B V Q num)
abbrev Consensus (V : Type) := LectureConsensus.State (LectureConsensus.FieldAbstractType V)

abbrev votingSystem (A B V Q : Type) [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
    [Membership A Q] (num : B → Nat) := LectureVoting.relationalTransitionSystem A B V Q num
abbrev paxosSystem (A B V Q : Type) [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
    [Membership A Q] (num : B → Nat) := LecturePaxos.relationalTransitionSystem A B V Q num
abbrev consensusSystem (V : Type) [Inhabited V] := LectureConsensus.relationalTransitionSystem V

abbrev setAt {α β : Type} (f : α → β) (i : α) (v : β) :=
  fun x => if i = x then v else f x

def promise (s : Voting A B V Q num) (a : A) (b : B) : Voting A B V Q num :=
  { s with maxBal := setAt s.maxBal a (some b) }

def castVote (s : Voting A B V Q num) (a : A) (b : B) (v : V) : Voting A B V Q num :=
  { votes := fun x y z => if a = x ∧ b = y ∧ v = z then true else s.votes x y z
    maxBal := setAt s.maxBal a (some b) }

def send (s : Paxos A B V Q num) (m : Message A B V) : Paxos A B V Q num :=
  { s with msgs := setAt s.msgs m true }

def reply (s : Paxos A B V Q num) (a : A) (b : B) : Paxos A B V Q num :=
  { send s (.phase1b a b (s.maxVBal a) (s.maxVal a)) with maxBal := setAt s.maxBal a (some b) }

def accept (s : Paxos A B V Q num) (a : A) (b : B) (v : V) : Paxos A B V Q num :=
  { send s (.phase2b a b v) with maxBal := setAt s.maxBal a (some b)
                                 maxVBal := setAt s.maxVBal a (some b)
                                 maxVal := setAt s.maxVal a (some v) }

abbrev VoteGuard (s : Voting A B V Q num) (a : A) (b : B) (v : V) : Prop :=
  ballotRank num (s.maxBal a) ≤ ballotRank num (some b) ∧ DidNotVoteAt s.votes a b ∧
  (∀ c w, c ≠ a → s.votes c b w → w = v) ∧ ∃ q : Q, ShowsSafeAt num s.votes s.maxBal q b v

abbrev Covered (s : Paxos A B V Q num) (q : Q) (b : B) : Prop :=
  ∀ a ∈ q, ∃ c w, a ∈ q ∧ s.msgs (.phase1b a b c w)

abbrev Highest (s : Paxos A B V Q num) (q : Q) (b : B) (v : V) : Prop :=
  (∀ a c w, a ∈ q → ¬s.msgs (.phase1b a b (some c) w)) ∨
    ∃ a c, (a ∈ q ∧ s.msgs (.phase1b a b (some c) (some v))) ∧
      ∀ a' c' w, a' ∈ q → s.msgs (.phase1b a' b (some c') w) → num c' ≤ num c

-- Expose the derived transition before simplifying its decidability instances.
local macro "unfold_transition" : tactic =>
  `(tactic|
    (simp only [votingSystem, paxosSystem, consensusSystem,
       LectureVoting.relationalTransitionSystem, LecturePaxos.relationalTransitionSystem,
       LectureConsensus.relationalTransitionSystem, nextSimp,
       LectureVoting.NextAct, LecturePaxos.NextAct, LectureConsensus.NextAct,
       IsSubStateOf.getFrom, IsSubStateOf.setIn, instIsSubStateOfRefl,
       IsSubReaderOf.readFrom, instIsSubReaderOfRefl]
     <;> simp +instances only [nextSimp, CanonicalField.set,
       LectureVoting.State.Label.toCodomain, LecturePaxos.State.Label.toCodomain,
       LectureConsensus.State.Label.toCodomain, Veil.Util.neutralizeDecidableInst,
       promise, castVote, send, reply, accept, VoteGuard, Covered, Highest, and_assoc]))

theorem votingInit (s : Voting A B V Q num) :
    (votingSystem A B V Q num).init {} s ↔ ⟨fun _ _ _ => false, fun _ => none⟩ = s := Iff.rfl

theorem paxosInit (s : Paxos A B V Q num) :
    (paxosSystem A B V Q num).init {} s ↔
      ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => false⟩ = s := Iff.rfl

theorem consensusInit (s : Consensus V) :
    (consensusSystem V).init {} s ↔ ⟨fun _ => false⟩ = s := Iff.rfl

theorem increaseStep (s t : Voting A B V Q num) (a : A) (b : B) :
    (votingSystem A B V Q num).tr {} s (.IncreaseMaxBal a b) t ↔
      ballotRank num (s.maxBal a) < ballotRank num (some b) ∧ promise s a b = t := by
  unfold_transition

theorem voteStep (s t : Voting A B V Q num) (a : A) (b : B) (v : V) :
    (votingSystem A B V Q num).tr {} s (.VoteFor a b v) t ↔
      VoteGuard s a b v ∧ castVote s a b v = t := by
  unfold_transition

theorem phase1aStep (s t : Paxos A B V Q num) (b : B) :
    (paxosSystem A B V Q num).tr {} s (.Phase1a b) t ↔ send s (.phase1a b) = t := by
  unfold_transition

theorem phase1bStep (s t : Paxos A B V Q num) (a : A) :
    (paxosSystem A B V Q num).tr {} s (.Phase1b a) t ↔
      ∃ b, (s.msgs (.phase1a b) ∧ ballotRank num (s.maxBal a) < ballotRank num (some b)) ∧
        reply s a b = t := by
  unfold_transition

theorem phase2aStep (s t : Paxos A B V Q num) (b : B) (v : V) :
    (paxosSystem A B V Q num).tr {} s (.Phase2a b v) t ↔
      (∀ w, ¬s.msgs (.phase2a b w)) ∧
        ∃ q, Covered s q b ∧ Highest s q b v ∧ send s (.phase2a b v) = t := by
  unfold_transition

theorem phase2bStep (s t : Paxos A B V Q num) (a : A) :
    (paxosSystem A B V Q num).tr {} s (.Phase2b a) t ↔
      ∃ b v, (s.msgs (.phase2a b v) ∧ ballotRank num (s.maxBal a) ≤ ballotRank num (some b)) ∧
        accept s a b v = t := by
  unfold_transition

theorem chooseStep (s t : Consensus V) (v : V) :
    (consensusSystem V).tr {} s (.Choose v) t ↔
      (∀ w, ¬s.chosen w) ∧ ⟨fun w => decide (w = v)⟩ = t := by
  unfold_transition

end

section
variable {A B V Q : Type} {num : B → Nat}

theorem setAt_rank_le {f : A → Option B} {a : A} {b : B}
    (h : ballotRank num (f a) ≤ num b + 1) (x : A) :
    ballotRank num (f x) ≤ ballotRank num (setAt f a (some b) x) := by
  by_cases e : a = x <;> simp_all [setAt, ballotRank]

theorem castVote_votes {s : Voting A B V Q num} {a b v x y z} :
    (castVote s a b v).votes x y z = true ↔ (a = x ∧ b = y ∧ v = z) ∨ s.votes x y z = true := by
  simp [castVote]

/-- Votes accumulate. Once an acceptor promises a higher ballot, its votes at
a lower ballot cannot change, even if it has never voted there. -/
structure Progress (s t : Voting A B V Q num) : Prop where
  vote : ∀ a b v, s.votes a b v = true → t.votes a b v = true
  bal : ∀ a, ballotRank num (s.maxBal a) ≤ ballotRank num (t.maxBal a)
  frozen : ∀ a b v, num b + 1 < ballotRank num (s.maxBal a) →
    t.votes a b v = true → s.votes a b v = true

theorem Progress.didNotVoteAt {s t : Voting A B V Q num} (p : Progress s t) {a b}
    (locked : num b + 1 < ballotRank num (s.maxBal a)) (h : DidNotVoteAt s.votes a b) :
    DidNotVoteAt t.votes a b :=
  fun v hv => h v (p.frozen _ _ _ locked hv)

theorem promiseProgress (s : Voting A B V Q num) (a : A) (b : B)
    (h : ballotRank num (s.maxBal a) ≤ num b + 1) : Progress s (promise s a b) :=
  ⟨fun _ _ _ h => h, setAt_rank_le h, fun _ _ _ _ h => h⟩

theorem castProgress (s : Voting A B V Q num) (a : A) (b : B) (v : V)
    (h : ballotRank num (s.maxBal a) ≤ num b + 1) : Progress s (castVote s a b v) := by
  refine ⟨fun _ _ _ old => castVote_votes.mpr (Or.inr old), setAt_rank_le h, ?_⟩
  intro x y z locked hv
  rcases castVote_votes.mp hv with ⟨rfl, rfl, rfl⟩ | old
  · exact (Nat.not_lt_of_ge h locked).elim
  · exact old

end
end PaxosRefinement.Proof
