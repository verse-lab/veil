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

local macro "unfold_voting" : tactic =>
  `(tactic| simp only [votingSystem, LectureVoting.relationalTransitionSystem,
    nextSimp, LectureVoting.NextAct, LectureVoting.IncreaseMaxBal.ext.derived_eq, LectureVoting.VoteFor.ext.derived_eq,
    LectureVoting.instAbstractFieldRepresentation, canonicalFieldRepresentation,
    LectureVoting.FieldAbstractType, LectureVoting.State.Label.toDomain, LectureVoting.State.Label.toCodomain,
    CanonicalField.set, IsSubStateOf.getFrom, IsSubStateOf.setIn, instIsSubStateOfRefl,
    IsSubReaderOf.readFrom, instIsSubReaderOfRefl])

local macro "unfold_paxos" : tactic =>
  `(tactic| simp only [paxosSystem, LecturePaxos.relationalTransitionSystem,
    nextSimp, LecturePaxos.NextAct, LecturePaxos.Phase1a.ext.derived_eq, LecturePaxos.Phase1b.ext.derived_eq, LecturePaxos.Phase2a.ext.derived_eq, LecturePaxos.Phase2b.ext.derived_eq,
    LecturePaxos.instAbstractFieldRepresentation, canonicalFieldRepresentation,
    LecturePaxos.FieldAbstractType, LecturePaxos.State.Label.toDomain, LecturePaxos.State.Label.toCodomain,
    CanonicalField.set, IsSubStateOf.getFrom, IsSubStateOf.setIn, instIsSubStateOfRefl,
    IsSubReaderOf.readFrom, instIsSubReaderOfRefl])

local macro "unfold_consensus" : tactic =>
  `(tactic| simp only [consensusSystem, LectureConsensus.relationalTransitionSystem,
    nextSimp, LectureConsensus.NextAct, LectureConsensus.Choose.ext.derived_eq,
    LectureConsensus.instAbstractFieldRepresentation, canonicalFieldRepresentation,
    LectureConsensus.FieldAbstractType, LectureConsensus.State.Label.toDomain, LectureConsensus.State.Label.toCodomain,
    CanonicalField.set, IsSubStateOf.getFrom, IsSubStateOf.setIn, instIsSubStateOfRefl,
    IsSubReaderOf.readFrom, instIsSubReaderOfRefl])


theorem votingInit (s : Voting A B V Q num) :
    (votingSystem A B V Q num).init {} s ↔ ⟨fun _ _ _ => false, fun _ => none⟩ = s := by
  unfold_voting

theorem paxosInit (s : Paxos A B V Q num) :
    (paxosSystem A B V Q num).init {} s ↔
      ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => false⟩ = s := by
  unfold_paxos

theorem consensusInit (s : Consensus V) :
    (consensusSystem V).init {} s ↔ ⟨fun _ => false⟩ = s := by
  unfold_consensus

theorem increaseStep (s t : Voting A B V Q num) (a : A) (b : B) :
    (votingSystem A B V Q num).tr {} s (.IncreaseMaxBal a b) t ↔
      ballotRank num (s.maxBal a) < ballotRank num (some b) ∧ promise s a b = t := by
  simp only [votingSystem, LectureVoting.relationalTransitionSystem, LectureVoting.Next, LectureVoting.NextAct]
  erw [LectureVoting.IncreaseMaxBal.ext.derived_eq _ _ A B V Q num _ a b]
  unfold_voting
  rfl

theorem voteStep (s t : Voting A B V Q num) (a : A) (b : B) (v : V) :
    (votingSystem A B V Q num).tr {} s (.VoteFor a b v) t ↔
      VoteGuard s a b v ∧ castVote s a b v = t := by
  simp only [votingSystem, LectureVoting.relationalTransitionSystem, LectureVoting.Next, LectureVoting.NextAct]
  erw [LectureVoting.VoteFor.ext.derived_eq _ _ A B V Q num _ a b v]
  unfold_voting
  simp only [VoteGuard, and_assoc, castVote]

theorem phase1aStep (s t : Paxos A B V Q num) (b : B) :
    (paxosSystem A B V Q num).tr {} s (.Phase1a b) t ↔ send s (.phase1a b) = t := by
  simp only [paxosSystem, LecturePaxos.relationalTransitionSystem, LecturePaxos.Next, LecturePaxos.NextAct]
  erw [LecturePaxos.Phase1a.ext.derived_eq _ _ A B V Q num _ b]
  unfold_paxos
  simp +instances only [send, Veil.Util.neutralizeDecidableInst]

theorem phase1bStep (s t : Paxos A B V Q num) (a : A) :
    (paxosSystem A B V Q num).tr {} s (.Phase1b a) t ↔
      ∃ b, (s.msgs (.phase1a b) ∧ ballotRank num (s.maxBal a) < ballotRank num (some b)) ∧
        reply s a b = t := by
  simp only [paxosSystem, LecturePaxos.relationalTransitionSystem, LecturePaxos.Next, LecturePaxos.NextAct]
  erw [LecturePaxos.Phase1b.ext.derived_eq _ _ A B V Q num _ a]
  unfold_paxos
  simp +instances only [reply, send, and_assoc, Veil.Util.neutralizeDecidableInst]

theorem phase2aStep (s t : Paxos A B V Q num) (b : B) (v : V) :
    (paxosSystem A B V Q num).tr {} s (.Phase2a b v) t ↔
      (∀ w, ¬s.msgs (.phase2a b w)) ∧
        ∃ q, Covered s q b ∧ Highest s q b v ∧ send s (.phase2a b v) = t := by
  simp only [paxosSystem, LecturePaxos.relationalTransitionSystem, LecturePaxos.Next, LecturePaxos.NextAct]
  erw [LecturePaxos.Phase2a.ext.derived_eq _ _ A B V Q num _ b v]
  unfold_paxos
  simp +instances only [send, Covered, Highest, Veil.Util.neutralizeDecidableInst]

theorem phase2bStep (s t : Paxos A B V Q num) (a : A) :
    (paxosSystem A B V Q num).tr {} s (.Phase2b a) t ↔
      ∃ b v, (s.msgs (.phase2a b v) ∧ ballotRank num (s.maxBal a) ≤ ballotRank num (some b)) ∧
        accept s a b v = t := by
  simp only [paxosSystem, LecturePaxos.relationalTransitionSystem, LecturePaxos.Next, LecturePaxos.NextAct]
  erw [LecturePaxos.Phase2b.ext.derived_eq _ _ A B V Q num _ a]
  unfold_paxos
  simp +instances only [accept, send, and_assoc, Veil.Util.neutralizeDecidableInst]

theorem chooseStep (s t : Consensus V) (v : V) :
    (consensusSystem V).tr {} s (.Choose v) t ↔
      (∀ w, ¬s.chosen w) ∧ ⟨fun w => decide (w = v)⟩ = t := by
  simp only [consensusSystem, LectureConsensus.relationalTransitionSystem, LectureConsensus.Next, LectureConsensus.NextAct]
  erw [LectureConsensus.Choose.ext.derived_eq _ _ V _ v]
  unfold_consensus

end

section
variable {A B V Q : Type} {num : B → Nat}

/-- Votes accumulate. Once an acceptor promises a higher ballot, its votes at
a lower ballot cannot change, even if it has never voted there. -/
structure Progress (s t : Voting A B V Q num) : Prop where
  vote : ∀ a b v, s.votes a b v = true → t.votes a b v = true
  bal : ∀ a, ballotRank num (s.maxBal a) ≤ ballotRank num (t.maxBal a)
  frozen : ∀ a b v, num b + 1 < ballotRank num (s.maxBal a) →
    t.votes a b v = true → s.votes a b v = true

theorem promiseProgress (s : Voting A B V Q num) (a : A) (b : B)
    (h : ballotRank num (s.maxBal a) ≤ num b + 1) : Progress s (promise s a b) := by
  constructor
  · exact fun _ _ _ h => h
  · intro x
    by_cases e : a = x
    · subst x; simpa [promise, setAt, ballotRank] using h
    · simp [promise, setAt, e]
  · exact fun _ _ _ _ h => h

theorem castProgress (s : Voting A B V Q num) (a : A) (b : B) (v : V)
    (h : ballotRank num (s.maxBal a) ≤ num b + 1) : Progress s (castVote s a b v) := by
  refine ⟨?_, (promiseProgress s a b h).bal, ?_⟩
  · intro x y z hold; simp [castVote, hold]
  · intro x y z hlt hv
    by_cases e : a = x ∧ b = y ∧ v = z
    · obtain ⟨rfl, rfl, rfl⟩ := e; omega
    · simpa [castVote, e] using hv

end
end PaxosRefinement.Proof
