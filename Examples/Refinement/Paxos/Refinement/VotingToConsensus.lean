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
  refine ⟨q, fun a ha => ?_⟩
  rcases hq a ha with hv | ⟨hlt, hn⟩
  · exact Or.inl (p.vote _ _ _ hv)
  · exact Or.inr ⟨Nat.lt_of_lt_of_le hlt (p.bal a), fun w hw => hn w (p.frozen _ _ _ hlt hw)⟩

private theorem showsSafe {s : Voting A B V Q num} (inv : VotingInv s)
    (inj : ∀ b c, num b = num c → b = c) {q : Q} {b v}
    (h : ShowsSafeAt num s.votes s.maxBal q b v) : Safe s b v := by
  obtain ⟨hb, c, hc, hv, hn⟩ := h
  intro d hd
  have locked (a : A) (ha : a ∈ q) : num d + 1 < ballotRank num (s.maxBal a) := by
    have h := hb a ha; change num b + 1 ≤ _ at h; omega
  by_cases above : ballotRank num c < num d + 1
  · exact ⟨q, fun a ha => Or.inr ⟨locked a ha, hn d above hd a ha⟩⟩
  cases c with
  | none => simp [ballotRank] at above
  | some n =>
    obtain ⟨x, _, hx⟩ := hv n rfl
    by_cases eq : num d = num n
    · obtain rfl := inj d n eq
      refine ⟨q, fun a ha => ?_⟩
      by_cases existsVote : ∃ w, s.votes a d w = true
      · obtain ⟨w, hw⟩ := existsVote
        exact Or.inl ((inv.unique _ _ _ _ _ hw hx) ▸ hw)
      · exact Or.inr ⟨locked a ha, fun w hw => existsVote ⟨w, hw⟩⟩
    · change ¬ num n + 1 < num d + 1 at above
      exact inv.safe _ _ _ hx d (by omega)

theorem votingAgreement {s : Voting A B V Q num} (inv : VotingInv s)
    (inter : ∀ q r : Q, ∃ a : A, a ∈ q ∧ a ∈ r)
    (inj : ∀ b c, num b = num c → b = c) {v w} (hv : Chosen s v) (hw : Chosen s w) : v = w := by
  obtain ⟨b, q, hq⟩ := hv
  obtain ⟨c, r, hr⟩ := hw
  have lower {i j : B} {u z : V} {p k : Q}
      (hi : ∀ a ∈ p, s.votes a i u = true) (hj : ∀ a ∈ k, s.votes a j z = true)
      (hlt : num i < num j) : u = z := by
    obtain ⟨a, ha, _⟩ := inter k k
    obtain ⟨f, hf⟩ := inv.safe _ _ _ (hj a ha) i hlt
    obtain ⟨x, hp, hx⟩ := inter p f
    rcases hf x hx with h | ⟨_, h⟩
    · exact inv.unique _ _ _ _ _ (hi x hp) h
    · exact False.elim (h u (hi x hp))
  by_cases eq : num b = num c
  · obtain rfl := inj b c eq
    obtain ⟨a, ha, ha'⟩ := inter q r
    exact inv.unique _ _ _ _ _ (hq a ha) (hr a ha')
  · by_cases lt : num b < num c
    · exact lower hq hr lt
    · exact (lower hr hq (by omega)).symm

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
    have read (x y z) : (castVote s a b v).votes x y z = true ↔
        (a = x ∧ b = y ∧ v = z) ∨ s.votes x y z = true := by simp [castVote]
    have same (x w) (h : s.votes x b w = true) : w = v := by
      by_cases e : x = a
      · subst x; exact (hn w h).elim
      · exact hu x w e h
    refine ⟨p, ?_, ?_⟩
    · intro x y d u w hx hy
      rcases (read ..).mp hx with ⟨_, rfl, rfl⟩ | ox
      · rcases (read ..).mp hy with eq | oy
        · exact eq.2.2
        · exact (same _ _ oy).symm
      · rcases (read ..).mp hy with ⟨_, rfl, rfl⟩ | oy
        · exact same _ _ ox
        · exact inv.unique _ _ _ _ _ ox oy
    · intro x y z h
      rcases (read ..).mp h with ⟨rfl, rfl, rfl⟩ | old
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
    right; refine ⟨.Choose v, (chooseStep ..).mpr ⟨?_, ?_⟩⟩
    · intro w hw
      have old : Chosen s w := of_decide_eq_true hw
      exact hn (votingAgreement inv inter inj (mono old) hv ▸ old)
    · apply congrArg LectureConsensus.State.mk; funext w
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact ⟨fun e => e ▸ hv, fun h => votingAgreement inv inter inj h hv⟩
  · left; apply congrArg LectureConsensus.State.mk; funext w
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact ⟨mono, fun h => Classical.byContradiction fun hn => fresh ⟨w, h, hn⟩⟩

end

open Veil CSLib RelationalTransitionSystem Classical

variable {A B V Q : Type} [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
  [Membership A Q] {num : B → Nat}

theorem votingInitial (assumptions : (votingSystem A B V Q num).assumptions {}) {s : Voting A B V Q num}
    (h : (votingSystem A B V Q num).init {} s) : VotingInv s ∧ (consensusSystem V).init {} (toConsensus s) := by
  obtain rfl := (votingInit _).mp h
  refine ⟨⟨by simp, by simp⟩, (consensusInit _).mpr ?_⟩
  apply congrArg LectureConsensus.State.mk
  funext v
  apply Eq.symm
  apply decide_eq_false
  rintro ⟨_, q, hq⟩
  obtain ⟨a, ha, _⟩ := assumptions.1 q q
  exact Bool.noConfusion (hq a ha)

theorem votingRefinesConsensus (h : (votingSystem A B V Q num).assumptions {}) :
    LTS.IsSimulation ((votingSystem A B V Q num).stutteringLTS {}) ((consensusSystem V).stutteringLTS {})
      (fun s t => VotingInv s ∧ toConsensus s = t) := by
  apply simulation_of_stuttering_steps
  intro s inv label t step
  obtain ⟨p, post⟩ := votingPreserves inv h.2 step
  exact ⟨post, votingMatch p post h.1 h.2⟩

end PaxosRefinement.Proof
