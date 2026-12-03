module

public import Examples.Refinement.Paxos.Refinement.Transitions
public import Veil.Refinement.Stuttering

veil module LectureConsensus

-- Veil's generated verification conditions establish agreement parametrically.
prove_veil_invariant_goal initializer Inv using wp by
  done

prove_veil_invariant_goal Choose Inv using wp by
  done

end LectureConsensus

@[expose] public section
namespace PaxosRefinement.Proof

open Classical
noncomputable section

variable {A B V Q : Type} [Membership A Q] {num : B → Nat}

abbrev Chosen (s : Voting A B V Q num) (v : V) :=
  ∃ (b : B) (q : Q), ∀ a ∈ q, s.votes a b v = true

def toConsensus (s : Voting A B V Q num) : Consensus V :=
  ⟨fun v => decide (Chosen s v)⟩

abbrev Safe (s : Voting A B V Q num) (b : B) (v : V) :=
  ∀ d, num d < num b → ∃ q : Q, ∀ a ∈ q, s.votes a d v = true ∨
    (num d + 1 < ballotRank num (s.maxBal a) ∧ DidNotVoteAt s.votes a d)

structure VotingInv (s : Voting A B V Q num) : Prop where
  unique : ∀ a c b v w, s.votes a b v = true → s.votes c b w = true → v = w
  safe : ∀ a b v, s.votes a b v = true → Safe s b v

theorem Progress.safe {s t : Voting A B V Q num} (p : Progress s t) {b v}
    (h : Safe s b v) : Safe t b v := by
  intro d hd
  obtain ⟨q, hq⟩ := h d hd
  exact ⟨q, fun a ha => (hq a ha).imp (p.vote a d v) fun ⟨hlt, hn⟩ =>
    ⟨Nat.lt_of_lt_of_le hlt (p.bal a), p.didNotVoteAt hlt hn⟩⟩

private theorem showsSafe {s : Voting A B V Q num} (inv : VotingInv s)
    (inj : ∀ b c, num b = num c → b = c) {q : Q} {b v}
    (h : ShowsSafeAt num s.votes s.maxBal q b v) : Safe s b v := by
  obtain ⟨hb, c, _, hv, hn⟩ := h
  intro d hd
  have locked {a : A} (ha : a ∈ q) : num d + 1 < ballotRank num (s.maxBal a) :=
    Nat.lt_of_lt_of_le (Nat.succ_lt_succ hd) (hb a ha)
  by_cases above : ballotRank num c < num d + 1
  · exact ⟨q, fun a ha => Or.inr ⟨locked ha, hn d above hd a ha⟩⟩
  cases c with
  | none => exact absurd (Nat.zero_lt_succ _) above
  | some n =>
    obtain ⟨_, _, hx⟩ := hv n rfl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt above) with lt | eq
    · exact inv.safe _ _ _ hx d (Nat.lt_of_succ_lt_succ lt)
    · obtain rfl := inj d n (Nat.succ.inj eq)
      refine ⟨q, fun a ha => ?_⟩
      by_cases hv' : s.votes a d v = true
      · exact Or.inl hv'
      · exact Or.inr ⟨locked ha, fun w hw => hv' (inv.unique _ _ _ _ _ hw hx ▸ hw)⟩

theorem votingAgreement {s : Voting A B V Q num} (inv : VotingInv s)
    (inter : ∀ q r : Q, ∃ a : A, a ∈ q ∧ a ∈ r)
    (inj : ∀ b c, num b = num c → b = c) {v w} (hv : Chosen s v) (hw : Chosen s w) : v = w := by
  obtain ⟨b, q, hq⟩ := hv
  obtain ⟨c, r, hr⟩ := hw
  obtain ⟨a, ha, ha'⟩ := inter q r
  have lower {i j : B} {u z : V} {p : Q}
      (hi : ∀ x ∈ p, s.votes x i u = true) (hj : s.votes a j z = true)
      (hlt : num i < num j) : u = z := by
    obtain ⟨f, hf⟩ := inv.safe _ _ _ hj i hlt
    obtain ⟨x, hp, hx⟩ := inter p f
    rcases hf x hx with h | ⟨_, h⟩
    · exact inv.unique _ _ _ _ _ (hi x hp) h
    · exact False.elim (h u (hi x hp))
  rcases Nat.lt_trichotomy (num b) (num c) with lt | eq | gt
  · exact lower hq (hr a ha') lt
  · obtain rfl := inj b c eq
    exact inv.unique _ _ _ _ _ (hq a ha) (hr a ha')
  · exact (lower hr (hq a ha) gt).symm

variable [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]

theorem votingPreserves {s t : Voting A B V Q num} (inv : VotingInv s)
    (inj : ∀ b c, num b = num c → b = c) {l} (step : (votingSystem A B V Q num).tr {} s l t) :
    Progress s t ∧ VotingInv t := by
  cases l with
  | IncreaseMaxBal a b =>
    obtain ⟨hb, rfl⟩ := (increaseStep ..).mp step
    have p := promiseProgress s a b (Nat.le_of_lt hb)
    exact ⟨p, inv.unique, fun x y z h => p.safe (inv.safe x y z h)⟩
  | VoteFor a b v =>
    obtain ⟨⟨hb, hn, hu, q, hq⟩, rfl⟩ := (voteStep ..).mp step
    have p := castProgress s a b v hb
    have same (x w) (h : s.votes x b w = true) : w = v := by
      by_cases e : x = a
      · subst x; exact (hn w h).elim
      · exact hu x w e h
    refine ⟨p, ?_, ?_⟩
    · intro x y d u w hx hy
      grind only [castVote_votes, VotingInv.unique]
    · intro x y z h
      rcases castVote_votes.mp h with ⟨_, rfl, rfl⟩ | old
      · exact p.safe (showsSafe inv inj hq)
      · exact p.safe (inv.safe _ _ _ old)

omit [Inhabited A] [Inhabited B] [Inhabited Q] in
/-- The first quorum decision performs Choose. Later votes and promises preserve
that decision by quorum agreement. -/
theorem votingMatch {s t : Voting A B V Q num} (p : Progress s t) (inv : VotingInv t)
    (inter : ∀ q r : Q, ∃ a : A, a ∈ q ∧ a ∈ r) (inj : ∀ b c, num b = num c → b = c) :
    toConsensus s = toConsensus t ∨ (consensusSystem V).next {} (toConsensus s) (toConsensus t) := by
  have mono {v} : Chosen s v → Chosen t v := by
    rintro ⟨b, q, h⟩; exact ⟨b, q, fun a ha => p.vote _ _ _ (h a ha)⟩
  by_cases fresh : ∃ v, Chosen t v ∧ ¬Chosen s v
  · obtain ⟨v, hv, hn⟩ := fresh
    have only {w} (hw : Chosen t w) : w = v := votingAgreement inv inter inj hw hv
    right
    refine ⟨.Choose v, (chooseStep ..).mpr ⟨?_, ?_⟩⟩
    · simpa [toConsensus] using (fun w hw => hn (only (mono hw) ▸ hw) : ∀ w, ¬Chosen s w)
    · simp [toConsensus, funext_iff]
      exact fun w => ⟨fun e => e ▸ hv, only⟩
  · left
    simp [toConsensus, funext_iff]
    exact fun w => ⟨mono, fun h => Classical.byContradiction fun hn => fresh ⟨w, h, hn⟩⟩

end

open Veil CSLib RelationalTransitionSystem Classical

variable {A B V Q : Type} [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
  [Membership A Q] {num : B → Nat}

theorem votingInitial (assumptions : (votingSystem A B V Q num).assumptions {}) {s : Voting A B V Q num}
    (h : (votingSystem A B V Q num).init {} s) : VotingInv s ∧ (consensusSystem V).init {} (toConsensus s) := by
  obtain rfl := (votingInit _).mp h
  refine ⟨⟨by simp, by simp⟩, (consensusInit _).mpr ?_⟩
  have nonempty (q : Q) : ∃ a : A, a ∈ q := by
    obtain ⟨a, ha, _⟩ := assumptions.1 q q
    exact ⟨a, ha⟩
  simp [toConsensus, Chosen, funext_iff, nonempty]

theorem votingRefinesConsensus (h : (votingSystem A B V Q num).assumptions {}) :
    LTS.IsSimulation ((votingSystem A B V Q num).stutteringLTS {}) ((consensusSystem V).stutteringLTS {})
      (fun s t => VotingInv s ∧ toConsensus s = t) :=
  simulation_of_stuttering_steps fun _ inv _ _ step => by
    obtain ⟨p, post⟩ := votingPreserves inv h.2 step
    exact ⟨post, votingMatch p post h.1 h.2⟩

end PaxosRefinement.Proof
