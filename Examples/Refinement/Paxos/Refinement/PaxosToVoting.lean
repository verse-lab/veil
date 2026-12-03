module

public import Examples.Refinement.Paxos.Refinement.Transitions
public import Veil.Refinement.Stuttering

@[expose] public section
namespace PaxosRefinement.Proof

open Classical
noncomputable section

variable {A B V Q : Type} [Membership A Q] {num : B → Nat}

def toVoting (s : Paxos A B V Q num) : Voting A B V Q num :=
  ⟨fun a b v => s.msgs (.phase2b a b v), s.maxBal⟩

theorem Progress.shows {s t : Voting A B V Q num} (p : Progress s t) {q : Q} {b v}
    (h : ShowsSafeAt num s.votes s.maxBal q b v) :
    ShowsSafeAt num t.votes t.maxBal q b v := by
  obtain ⟨hbal, c, hc, hv, hn⟩ := h
  refine ⟨fun a ha => Nat.le_trans (hbal a ha) (p.bal a), c, hc, ?_, ?_⟩
  · intro n he
    obtain ⟨a, ha, hw⟩ := hv n he
    exact ⟨a, ha, p.vote _ _ _ hw⟩
  · intro d hd hdb a ha w hw
    have := hbal a ha
    exact hn d hd hdb a ha w (p.frozen _ _ _ (by change num b + 1 ≤ _ at this; omega) hw)

abbrev Report (s : Paxos A B V Q num) (a : A) (b : B) (c : Option B) (w : Option V) :=
  num b + 1 ≤ ballotRank num (s.maxBal a) ∧ ballotRank num c < num b + 1 ∧
  (∀ n, c = some n → ∃ v, w = some v ∧ s.msgs (.phase2b a n v) = true) ∧
  (∀ d, ballotRank num c < num d + 1 → num d < num b → DidNotVoteAt (toVoting s).votes a d)

structure PaxosInv (s : Paxos A B V Q num) : Prop where
  bound : ∀ a, ballotRank num (s.maxVBal a) ≤ ballotRank num (s.maxBal a)
  lastVote : ∀ a n, s.maxVBal a = some n → ∃ v, s.maxVal a = some v ∧ s.msgs (.phase2b a n v) = true
  report : ∀ a b c w, s.msgs (.phase1b a b c w) = true → Report s a b c w
  unique : ∀ b v w, s.msgs (.phase2a b v) = true → s.msgs (.phase2a b w) = true → v = w
  shows : ∀ b v, s.msgs (.phase2a b v) = true →
    ∃ q : Q, ShowsSafeAt num (toVoting s).votes s.maxBal q b v
  issued : ∀ a b v, s.msgs (.phase2b a b v) = true →
    num b + 1 ≤ ballotRank num (s.maxVBal a) ∧ s.msgs (.phase2a b v) = true

private theorem certificate {s : Paxos A B V Q num} (inv : PaxosInv s) {q b v}
    (covered : Covered s q b) (highest : Highest s q b v) :
    ShowsSafeAt num (toVoting s).votes s.maxBal q b v := by
  constructor
  · intro a ha
    obtain ⟨c, w, _, h⟩ := covered a ha
    exact (inv.report _ _ _ _ h).1
  rcases highest with empty | ⟨a, n, ⟨ha, hm⟩, hmax⟩
  · refine ⟨none, Nat.zero_lt_succ _, ?_, ?_⟩
    · simp
    · intro d hd hdb x hx
      obtain ⟨c, w, _, h⟩ := covered x hx
      cases c with
      | none => exact (inv.report _ _ _ _ h).2.2.2 _ hd hdb
      | some n => exact (empty _ _ _ hx h).elim
  · have rep := inv.report _ _ _ _ hm
    refine ⟨some n, rep.2.1, ?_, ?_⟩
    · intro j he; cases he
      obtain ⟨u, e, hu⟩ := rep.2.2.1 n rfl
      cases e; exact ⟨a, ha, hu⟩
    · intro d hd hdb x hx
      obtain ⟨c, w, _, h⟩ := covered x hx
      apply (inv.report _ _ _ _ h).2.2.2 _ _ hdb
      cases c with
      | none => exact Nat.zero_lt_succ _
      | some j =>
        have hj := hmax _ _ _ hx h
        change num n + 1 < num d + 1 at hd
        change num j + 1 < num d + 1; omega

omit [Membership A Q] in
private theorem reportPersists {s t : Paxos A B V Q num} (p : Progress (toVoting s) (toVoting t))
    {a b c w} (r : Report s a b c w) : Report t a b c w := by
  refine ⟨Nat.le_trans r.1 (p.bal a), r.2.1, ?_, ?_⟩
  · intro n hn
    obtain ⟨v, e, hv⟩ := r.2.2.1 n hn
    exact ⟨v, e, p.vote _ _ _ hv⟩
  · intro d hd hdb v hv
    apply r.2.2.2 d hd hdb v
    exact p.frozen _ _ _ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hdb) r.1) hv

omit [Membership A Q] in
private theorem sent {s : Paxos A B V Q num} {m n} :
    (send s m).msgs n = true ↔ m = n ∨ s.msgs n = true := by
  by_cases e : m = n <;> simp [send, setAt, e]

omit [Membership A Q] in
private theorem view1a (s : Paxos A B V Q num) (b : B) :
    toVoting (send s (.phase1a b)) = toVoting s := by
  simp [toVoting, send, setAt]
omit [Membership A Q] in
private theorem view2a (s : Paxos A B V Q num) (b : B) (v : V) :
    toVoting (send s (.phase2a b v)) = toVoting s := by
  simp [toVoting, send, setAt]
omit [Membership A Q] in
private theorem view1b (s : Paxos A B V Q num) (a : A) (b : B) :
    toVoting (reply s a b) = promise (toVoting s) a b := by
  simp [toVoting, reply, send, setAt, promise]
omit [Membership A Q] in
private theorem view2b (s : Paxos A B V Q num) (a : A) (b : B) (v : V) :
    toVoting (accept s a b v) = castVote (toVoting s) a b v := by
  simp [toVoting, accept, send, setAt, castVote]

private theorem persist {s t : Paxos A B V Q num} (m : Message A B V) (inv : PaxosInv s)
    (p : Progress (toVoting s) (toVoting t))
    (msgs : ∀ n, t.msgs n = true ↔ m = n ∨ s.msgs n = true)
    (vbal : ∀ a, ballotRank num (s.maxVBal a) ≤ ballotRank num (t.maxVBal a))
    (bound : ∀ a, ballotRank num (t.maxVBal a) ≤ ballotRank num (t.maxBal a))
    (last : ∀ a n, t.maxVBal a = some n → ∃ v, t.maxVal a = some v ∧ t.msgs (.phase2b a n v) = true)
    (replyOk : ∀ a b c w, m = .phase1b a b c w → Report t a b c w)
    (fresh : ∀ b v w, m = .phase2a b v → ¬s.msgs (.phase2a b w) = true)
    (safe : ∀ b v, m = .phase2a b v → ∃ q : Q, ShowsSafeAt num (toVoting s).votes s.maxBal q b v)
    (vote : ∀ a b v, m = .phase2b a b v →
      num b + 1 ≤ ballotRank num (t.maxVBal a) ∧ t.msgs (.phase2a b v) = true) : PaxosInv t := by
  refine ⟨bound, last, ?_, ?_, ?_, ?_⟩
  · intro a b c w h
    rcases (msgs _).mp h with e | old
    · exact replyOk _ _ _ _ e
    · exact reportPersists p (inv.report _ _ _ _ old)
  · intro b v w hv hw
    rcases (msgs _).mp hv with ev | ov <;> rcases (msgs _).mp hw with ew | ow
    · exact (Message.phase2a.inj (ev.symm.trans ew)).2
    · exact (fresh _ _ _ ev ow).elim
    · exact (fresh _ _ _ ew ov).elim
    · exact inv.unique _ _ _ ov ow
  · intro b v h
    obtain ⟨q, hq⟩ := ((msgs _).mp h).elim (safe _ _) (inv.shows _ _)
    exact ⟨q, p.shows hq⟩
  · intro a b v h
    rcases (msgs _).mp h with e | old
    · exact vote _ _ _ e
    · obtain ⟨hle, hsent⟩ := inv.issued _ _ _ old
      exact ⟨Nat.le_trans hle (vbal _), (msgs _).mpr (Or.inr hsent)⟩

omit [Membership A Q] in
private theorem unchanged (s : Voting A B V Q num) : Progress s s :=
  ⟨fun _ _ _ h => h, fun _ => Nat.le_refl _, fun _ _ _ _ h => h⟩

private theorem sendPreserves {s : Paxos A B V Q num} (inv : PaxosInv s) (m : Message A B V)
    (view : toVoting (send s m) = toVoting s)
    (noReply : ∀ a b c w, m ≠ .phase1b a b c w)
    (noVote : ∀ a b v, m ≠ .phase2b a b v)
    (fresh : ∀ b v w, m = .phase2a b v → ¬s.msgs (.phase2a b w) = true)
    (safe : ∀ b v, m = .phase2a b v → ∃ q : Q, ShowsSafeAt num (toVoting s).votes s.maxBal q b v) :
    PaxosInv (send s m) := by
  apply persist m inv (view ▸ unchanged (toVoting s)) (fun _ => sent)
    (fun _ => Nat.le_refl _) inv.bound
  · intro a n h
    obtain ⟨v, e, hv⟩ := inv.lastVote _ _ h
    exact ⟨v, e, sent.mpr (Or.inr hv)⟩
  · exact fun a b c w e => (noReply a b c w e).elim
  · exact fresh
  · exact safe
  · exact fun a b v e => (noVote a b v e).elim

private theorem replyPreserves {s : Paxos A B V Q num} (inv : PaxosInv s) (a : A) (b : B)
    (h : ballotRank num (s.maxBal a) < num b + 1) : PaxosInv (reply s a b) := by
  have p := promiseProgress (toVoting s) a b (Nat.le_of_lt h)
  rw [← view1b] at p
  apply persist (.phase1b a b (s.maxVBal a) (s.maxVal a)) inv p (fun _ => sent) (fun _ => Nat.le_refl _)
  · intro x; exact Nat.le_trans (inv.bound x) (p.bal x)
  · intro x n he
    obtain ⟨v, e, hv⟩ := inv.lastVote x n he
    exact ⟨v, e, p.vote _ _ _ hv⟩
  · intro x j c w e; cases e
    refine ⟨by simp [reply, setAt, ballotRank], Nat.lt_of_le_of_lt (inv.bound _) h, ?_, ?_⟩
    · intro n hn
      obtain ⟨v, e, hv⟩ := inv.lastVote _ _ hn
      exact ⟨v, e, p.vote _ _ _ hv⟩
    · intro d hd _ v hv
      have old : s.msgs (.phase2b a d v) = true := by simpa [toVoting, reply, send, setAt] using hv
      exact (Nat.not_lt_of_ge (inv.issued _ _ _ old).1) hd
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction

private theorem acceptPreserves {s : Paxos A B V Q num} (inv : PaxosInv s) (a : A) (b : B) (v : V)
    (prop : s.msgs (.phase2a b v) = true) (h : ballotRank num (s.maxBal a) ≤ num b + 1) :
    PaxosInv (accept s a b v) := by
  have p := castProgress (toVoting s) a b v h
  rw [← view2b] at p
  apply persist (.phase2b a b v) inv p (fun _ => sent)
  · intro x; by_cases e : a = x
    · subst x; simpa [accept, setAt, ballotRank] using Nat.le_trans (inv.bound a) h
    · simp [accept, setAt, e]
  · intro x; by_cases e : a = x
    · simp [accept, setAt, e]
    · simpa [accept, setAt, e] using inv.bound x
  · intro x n hn
    by_cases e : a = x
    · subst x; simp [accept, setAt] at hn
      subst n; exact ⟨v, by simp [accept, setAt], sent.mpr (Or.inl rfl)⟩
    · have old : s.maxVBal x = some n := by simpa [accept, setAt, e] using hn
      obtain ⟨w, hw, hv⟩ := inv.lastVote x n old
      exact ⟨w, by simpa [accept, setAt, e] using hw, p.vote _ _ _ hv⟩
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intro x j w e; cases e
    exact ⟨by simp [accept, setAt, ballotRank], sent.mpr (Or.inr prop)⟩

variable [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]

/-- Every lecture action preserves the message invariant and performs at most
one Voting action under the refinement map. -/
theorem paxosMatch {s t : Paxos A B V Q num} (inv : PaxosInv s)
    (inj : ∀ b c, num b = num c → b = c) {l} (step : (paxosSystem A B V Q num).tr {} s l t) :
    PaxosInv t ∧ (toVoting s = toVoting t ∨ (votingSystem A B V Q num).next {} (toVoting s) (toVoting t)) := by
  cases l with
  | Phase1a b =>
    obtain rfl := (phase1aStep ..).mp step
    exact ⟨sendPreserves inv _ (view1a s b) (by simp) (by simp) (by simp) (by simp), Or.inl (view1a s b).symm⟩
  | Phase1b a =>
    obtain ⟨b, ⟨_, h⟩, rfl⟩ := (phase1bStep ..).mp step
    exact ⟨replyPreserves inv a b h, Or.inr ⟨.IncreaseMaxBal a b, (increaseStep ..).mpr ⟨h, (view1b ..).symm⟩⟩⟩
  | Phase2a b v =>
    obtain ⟨fresh, q, covered, highest, rfl⟩ := (phase2aStep ..).mp step
    refine ⟨sendPreserves inv _ (view2a s b v) (by simp) (by simp) ?_ ?_, Or.inl (view2a ..).symm⟩
    · intro j u w e; cases e; exact fresh w
    · intro j u e; cases e; exact ⟨q, certificate inv covered highest⟩
  | Phase2b a =>
    obtain ⟨b, v, ⟨hm, hb⟩, rfl⟩ := (phase2bStep ..).mp step
    refine ⟨acceptPreserves inv a b v hm hb, ?_⟩
    rw [view2b]
    have same {x w} (hw : s.msgs (.phase2b x b w) = true) : w = v :=
      inv.unique _ _ _ (inv.issued _ _ _ hw).2 hm
    by_cases existsVote : ∃ w, s.msgs (.phase2b a b w) = true
    · obtain ⟨w, hw⟩ := existsVote
      obtain rfl := same hw
      have lo := Nat.le_trans (inv.issued _ _ _ hw).1 (inv.bound a)
      have eq : s.maxBal a = some b := by
        cases e : s.maxBal a with
        | none => rw [e] at lo; contradiction
        | some n =>
          rw [e] at lo hb
          change num b + 1 ≤ num n + 1 at lo
          change num n + 1 ≤ num b + 1 at hb
          rw [inj n b (by omega)]
      left; unfold castVote toVoting
      congr 1
      · funext x y z; by_cases e : a = x ∧ b = y ∧ w = z
        · obtain ⟨rfl, rfl, rfl⟩ := e; simpa [toVoting] using hw
        · simp [e]
      · funext x; by_cases e : a = x
        · subst x; simpa [toVoting, setAt] using eq
        · simp [setAt, e]
    · right; refine ⟨.VoteFor a b v, (voteStep ..).mpr ⟨⟨hb, ?_, ?_, inv.shows _ _ hm⟩, rfl⟩⟩
      · exact fun w h => existsVote ⟨w, h⟩
      · exact fun _ _ _ hw => same hw

end

open Veil CSLib RelationalTransitionSystem Classical

variable {A B V Q : Type} [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
  [Membership A Q] {num : B → Nat}

theorem paxosInitial {s : Paxos A B V Q num} (h : (paxosSystem A B V Q num).init {} s) :
    PaxosInv s ∧ (votingSystem A B V Q num).init {} (toVoting s) := by
  obtain rfl := (paxosInit _).mp h
  refine ⟨?_, (votingInit _).mpr rfl⟩
  constructor <;> simp [ballotRank]

theorem paxosRefinesVoting (h : (paxosSystem A B V Q num).assumptions {}) :
    LTS.IsSimulation ((paxosSystem A B V Q num).stutteringLTS {}) ((votingSystem A B V Q num).stutteringLTS {})
      (fun s t => PaxosInv s ∧ toVoting s = t) :=
  simulation_of_stuttering_steps fun _ inv _ _ step => paxosMatch inv h.2 step

end PaxosRefinement.Proof
