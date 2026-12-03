module

public import Examples.Refinement.Paxos.Refinement.Transitions
public import Veil.Refinement.Stuttering

@[expose] public section
namespace PaxosRefinement.Proof

open Classical
noncomputable section

variable {A B V Q : Type}

section
variable {num : B → Nat}

def toVoting (s : Paxos A B V Q num) : Voting A B V Q num :=
  ⟨fun a b v => s.msgs (.phase2b a b v), s.maxBal⟩

abbrev Report (s : Paxos A B V Q num) (a : A) (b : B) (c : Option B) (w : Option V) :=
  num b + 1 ≤ ballotRank num (s.maxBal a) ∧ ballotRank num c < num b + 1 ∧
  (∀ n, c = some n → ∃ v, w = some v ∧ s.msgs (.phase2b a n v) = true) ∧
  (∀ d, ballotRank num c < num d + 1 → num d < num b → DidNotVoteAt (toVoting s).votes a d)

private theorem Progress.report {s t : Paxos A B V Q num} (p : Progress (toVoting s) (toVoting t))
    {a b c w} (r : Report s a b c w) : Report t a b c w := by
  refine ⟨Nat.le_trans r.1 (p.bal a), r.2.1, ?_, ?_⟩
  · intro n hn
    obtain ⟨v, e, hv⟩ := r.2.2.1 n hn
    exact ⟨v, e, p.vote _ _ _ hv⟩
  · intro d hd hdb
    exact p.didNotVoteAt (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hdb) r.1) (r.2.2.2 d hd hdb)

private theorem sent {s : Paxos A B V Q num} {m n} :
    (send s m).msgs n = true ↔ m = n ∨ s.msgs n = true := by
  by_cases e : m = n <;> simp [send, setAt, e]

end

variable [Membership A Q] {num : B → Nat}

theorem Progress.shows {s t : Voting A B V Q num} (p : Progress s t) {q : Q} {b v}
    (h : ShowsSafeAt num s.votes s.maxBal q b v) :
    ShowsSafeAt num t.votes t.maxBal q b v := by
  obtain ⟨hbal, c, hc, hv, hn⟩ := h
  refine ⟨fun a ha => Nat.le_trans (hbal a ha) (p.bal a), c, hc, ?_, ?_⟩
  · intro n he
    obtain ⟨a, ha, hw⟩ := hv n he
    exact ⟨a, ha, p.vote _ _ _ hw⟩
  · intro d hd hdb a ha
    exact p.didNotVoteAt (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hdb) (hbal a ha)) (hn d hd hdb a ha)

structure PaxosInv (s : Paxos A B V Q num) : Prop where
  bound : ∀ a, ballotRank num (s.maxVBal a) ≤ ballotRank num (s.maxBal a)
  lastVote : ∀ a n, s.maxVBal a = some n → ∃ v, s.maxVal a = some v ∧ s.msgs (.phase2b a n v) = true
  report : ∀ a b c w, s.msgs (.phase1b a b c w) = true → Report s a b c w
  unique : ∀ b v w, s.msgs (.phase2a b v) = true → s.msgs (.phase2a b w) = true → v = w
  shows : ∀ b v, s.msgs (.phase2a b v) = true →
    ∃ q : Q, ShowsSafeAt num (toVoting s).votes s.maxBal q b v
  issued : ∀ a b v, s.msgs (.phase2b a b v) = true →
    num b + 1 ≤ ballotRank num (s.maxVBal a) ∧ s.msgs (.phase2a b v) = true

/-- What a step from `s` to `t` must establish about the one message it sends. -/
private abbrev NewMessageOk (s t : Paxos A B V Q num) : Message A B V → Prop
  | .phase1a _ => True
  | .phase1b a b c w => Report t a b c w
  | .phase2a b v => (∀ w, ¬s.msgs (.phase2a b w)) ∧
      ∃ q : Q, ShowsSafeAt num (toVoting s).votes s.maxBal q b v
  | .phase2b a b v => num b + 1 ≤ ballotRank num (t.maxVBal a) ∧ t.msgs (.phase2a b v) = true

/-- Phase 2a's choice of value is safe: the highest ballot reported by the
quorum bounds every report, and each report vouches for the ballots above it. -/
private theorem certificate {s : Paxos A B V Q num} (inv : PaxosInv s) {q b v}
    (covered : Covered s q b) (highest : Highest s q b v) :
    ShowsSafeAt num (toVoting s).votes s.maxBal q b v := by
  have fromHighest (c₀ : Option B) (hlt : ballotRank num c₀ < num b + 1)
      (vote : ∀ n, c₀ = some n → ∃ a ∈ q, s.msgs (.phase2b a n v) = true)
      (below : ∀ x ∈ q, ∀ c w, s.msgs (.phase1b x b c w) → ballotRank num c ≤ ballotRank num c₀) :
      ShowsSafeAt num (toVoting s).votes s.maxBal q b v := by
    refine ⟨fun x hx => ?_, c₀, hlt, vote, fun d hd hdb x hx => ?_⟩ <;>
      obtain ⟨c, w, _, h⟩ := covered x hx
    · exact (inv.report _ _ _ _ h).1
    · exact (inv.report _ _ _ _ h).2.2.2 d (Nat.lt_of_le_of_lt (below x hx c w h) hd) hdb
  rcases highest with empty | ⟨a, n, ⟨ha, hm⟩, hmax⟩
  · refine fromHighest none (Nat.zero_lt_succ _) nofun fun x hx c w h => ?_
    cases c with
    | none => exact Nat.le_refl _
    | some j => exact (empty x j w hx h).elim
  · have rep := inv.report _ _ _ _ hm
    refine fromHighest (some n) rep.2.1 ?_ fun x hx c w h => ?_
    · rintro _ ⟨⟩
      obtain ⟨_, ⟨⟩, hv⟩ := rep.2.2.1 n rfl
      exact ⟨a, ha, hv⟩
    · cases c with
      | none => exact Nat.zero_le _
      | some j => exact Nat.succ_le_succ (hmax x j w hx h)

/-- A step that sends one sound message, makes Voting progress, and keeps the
acceptors' last votes consistent preserves the invariant. -/
private theorem persist {s t : Paxos A B V Q num} (inv : PaxosInv s) (m : Message A B V)
    (msgs : t.msgs = (send s m).msgs) (p : Progress (toVoting s) (toVoting t))
    (vbal : ∀ a, ballotRank num (s.maxVBal a) ≤ ballotRank num (t.maxVBal a))
    (bound : ∀ a, ballotRank num (t.maxVBal a) ≤ ballotRank num (t.maxBal a))
    (last : ∀ a n, t.maxVBal a = some n → ∃ v, t.maxVal a = some v ∧ t.msgs (.phase2b a n v) = true)
    (new : NewMessageOk (Q := Q) s t m) : PaxosInv t := by
  have read (n) : t.msgs n = true ↔ m = n ∨ s.msgs n = true := msgs ▸ sent
  refine ⟨bound, last, ?_, ?_, ?_, ?_⟩
  · intro a b c w h
    rcases (read _).mp h with rfl | old
    · exact new
    · exact p.report (inv.report _ _ _ _ old)
  · intro b v w hv hw
    rcases (read _).mp hv with rfl | ov <;> rcases (read _).mp hw with e | ow
    · cases e; rfl
    · exact absurd ow (new.1 w)
    · cases e; exact absurd ov (new.1 v)
    · exact inv.unique _ _ _ ov ow
  · intro b v h
    obtain ⟨q, hq⟩ : ∃ q : Q, ShowsSafeAt num (toVoting s).votes s.maxBal q b v := by
      rcases (read _).mp h with rfl | old
      · exact new.2
      · exact inv.shows _ _ old
    exact ⟨q, p.shows hq⟩
  · intro a b v h
    rcases (read _).mp h with rfl | old
    · exact new
    · obtain ⟨hle, hsent⟩ := inv.issued _ _ _ old
      exact ⟨Nat.le_trans hle (vbal _), (read _).mpr (Or.inr hsent)⟩

/-- Steps that leave every acceptor's last vote alone. -/
private theorem persistWithoutVote {s t : Paxos A B V Q num} (inv : PaxosInv s) (m : Message A B V)
    (msgs : t.msgs = (send s m).msgs) (p : Progress (toVoting s) (toVoting t))
    (vbal : t.maxVBal = s.maxVBal) (val : t.maxVal = s.maxVal)
    (new : NewMessageOk (Q := Q) s t m) : PaxosInv t := by
  refine persist inv m msgs p (fun a => vbal ▸ Nat.le_refl _)
    (fun a => vbal ▸ Nat.le_trans (inv.bound a) (p.bal a)) ?_ new
  intro a n h
  obtain ⟨v, e, hv⟩ := inv.lastVote a n (vbal ▸ h)
  exact ⟨v, val ▸ e, p.vote _ _ _ hv⟩

private theorem sendStutters {s : Paxos A B V Q num} (inv : PaxosInv s) {m : Message A B V}
    (noVote : ∀ a b v, m ≠ .phase2b a b v) (new : NewMessageOk s (send s m) m) :
    PaxosInv (send s m) ∧ toVoting s = toVoting (send s m) := by
  have view : toVoting (send s m) = toVoting s := by simp [toVoting, send, setAt, noVote]
  have p : Progress (toVoting s) (toVoting s) :=
    ⟨fun _ _ _ h => h, fun _ => Nat.le_refl _, fun _ _ _ _ h => h⟩
  exact ⟨persistWithoutVote inv m rfl (view ▸ p) rfl rfl new, view.symm⟩

variable [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]

/-- Every lecture action preserves the message invariant and performs at most
one Voting action under the refinement map. -/
theorem paxosMatch {s t : Paxos A B V Q num} (inv : PaxosInv s)
    (inj : ∀ b c, num b = num c → b = c) {l} (step : (paxosSystem A B V Q num).tr {} s l t) :
    PaxosInv t ∧ (toVoting s = toVoting t ∨ (votingSystem A B V Q num).next {} (toVoting s) (toVoting t)) := by
  cases l with
  | Phase1a b =>
    obtain rfl := (phase1aStep ..).mp step
    exact (sendStutters inv (m := .phase1a b) (by simp) trivial).imp_right Or.inl
  | Phase1b a =>
    obtain ⟨b, ⟨_, h⟩, rfl⟩ := (phase1bStep ..).mp step
    have view : toVoting (reply s a b) = promise (toVoting s) a b := by
      simp [toVoting, reply, send, setAt, promise]
    have p := view ▸ promiseProgress (toVoting s) a b (Nat.le_of_lt h)
    refine ⟨persistWithoutVote inv _ rfl p rfl rfl ?_,
      Or.inr ⟨.IncreaseMaxBal a b, (increaseStep ..).mpr ⟨h, view.symm⟩⟩⟩
    refine ⟨by simp [reply, setAt, ballotRank], Nat.lt_of_le_of_lt (inv.bound a) h, ?_, ?_⟩
    · intro n hn
      obtain ⟨v, e, hv⟩ := inv.lastVote _ _ hn
      exact ⟨v, e, p.vote _ _ _ hv⟩
    · intro d hd _ v hv
      rw [view] at hv
      exact (Nat.not_lt_of_ge (inv.issued _ _ _ hv).1) hd
  | Phase2a b v =>
    obtain ⟨fresh, q, covered, highest, rfl⟩ := (phase2aStep ..).mp step
    exact (sendStutters inv (m := .phase2a b v) (by simp)
      ⟨fresh, q, certificate inv covered highest⟩).imp_right Or.inl
  | Phase2b a =>
    obtain ⟨b, v, ⟨hm, hb⟩, rfl⟩ := (phase2bStep ..).mp step
    have view : toVoting (accept s a b v) = castVote (toVoting s) a b v := by
      simp [toVoting, accept, send, setAt, castVote]
    have p := view ▸ castProgress (toVoting s) a b v hb
    have post : PaxosInv (accept s a b v) := by
      refine persist inv _ rfl p (setAt_rank_le (Nat.le_trans (inv.bound a) hb)) ?_ ?_
        ⟨by simp [accept, setAt, ballotRank], sent.mpr (Or.inr hm)⟩
      · intro x
        by_cases e : a = x <;> simp [accept, setAt, e, inv.bound]
      · intro x n hn
        by_cases e : a = x
        · subst x
          obtain rfl : b = n := by simpa [accept, setAt] using hn
          exact ⟨v, by simp [accept, setAt], sent.mpr (Or.inl rfl)⟩
        · obtain ⟨w, hw, hv⟩ := inv.lastVote x n (by simpa [accept, setAt, e] using hn)
          exact ⟨w, by simpa [accept, setAt, e] using hw, p.vote _ _ _ hv⟩
    refine ⟨post, ?_⟩
    rw [view]
    have same {x w} (hw : s.msgs (.phase2b x b w) = true) : w = v :=
      inv.unique _ _ _ (inv.issued _ _ _ hw).2 hm
    by_cases hv : s.msgs (.phase2b a b v) = true
    · -- Repeating a vote at the promised ballot leaves the Voting state unchanged.
      have lo := Nat.le_trans (inv.issued _ _ _ hv).1 (inv.bound a)
      have eq : s.maxBal a = some b := by
        have hrank := Nat.le_antisymm hb lo
        cases e : s.maxBal a with
        | none => simp [e, ballotRank] at hrank
        | some n => exact congrArg some (inj _ _ (by simpa [e, ballotRank] using hrank))
      left; symm
      simp [castVote, toVoting, funext_iff, setAt, hv, eq]
    · right
      refine ⟨.VoteFor a b v, (voteStep ..).mpr ⟨⟨hb, ?_, ?_, inv.shows _ _ hm⟩, rfl⟩⟩
      · exact fun w hw => hv (same hw ▸ hw)
      · exact fun _ _ _ hw => same hw

end

open Veil CSLib RelationalTransitionSystem Classical

variable {A B V Q : Type} [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
  [Membership A Q] {num : B → Nat}

theorem paxosInitial {s : Paxos A B V Q num} (h : (paxosSystem A B V Q num).init {} s) :
    PaxosInv s ∧ (votingSystem A B V Q num).init {} (toVoting s) := by
  obtain rfl := (paxosInit _).mp h
  exact ⟨by constructor <;> simp [ballotRank], (votingInit _).mpr rfl⟩

theorem paxosRefinesVoting (h : (paxosSystem A B V Q num).assumptions {}) :
    LTS.IsSimulation ((paxosSystem A B V Q num).stutteringLTS {}) ((votingSystem A B V Q num).stutteringLTS {})
      (fun s t => PaxosInv s ∧ toVoting s = t) :=
  simulation_of_stuttering_steps fun _ inv _ _ step => paxosMatch inv h.2 step

end PaxosRefinement.Proof
