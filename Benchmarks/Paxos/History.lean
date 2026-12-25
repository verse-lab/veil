module

public import Std

/-!
One acceptor's local history for Examples/TLA/Paxos.lean.

A 1b response promises a strictly higher ballot and records the last vote.
A 2b vote can repeat the current ballot. Each vote agrees with the proposal
table at the end of the run. This last condition is the use of Phase2a's
one-proposal-per-ballot guard. Ballot zero is the no-vote sentinel.

`decode_encode` shows that retaining only a response bit and a vote bit per
ballot for this acceptor loses no information given the shared proposal table.
It covers local histories satisfying the guards below. Relating Veil's extracted
steps to these histories and the native bit operations to this decoder are
separate obligations.
-/

@[expose] public section

namespace PaxosHistory

variable {α : Type}

/-- Local parts of the message set and the three mutable fields. -/
structure State (α : Type) where
  replies : Nat → Option (Nat × Option α)
  votes : Nat → Option α
  maxBal : Nat
  maxVBal : Nat
  maxVal : Option α

def initial : State α :=
  ⟨fun _ => none, fun _ => none, 0, 0, none⟩

def respond (s : State α) (b : Nat) : State α :=
  { s with
    replies := fun i => if i = b then some (s.maxVBal, s.maxVal) else s.replies i
    maxBal := b }

def vote (s : State α) (b : Nat) (v : α) : State α :=
  { s with
    votes := fun i => if i = b then some v else s.votes i
    maxBal := b
    maxVBal := b
    maxVal := some v }

/-- Events by other acceptors, prepares and proposals leave this projection unchanged. -/
inductive Reachable (limit : Nat) (proposal : Nat → Option α) : State α → Prop where
  | start : Reachable limit proposal initial
  | phase1b {s b} : Reachable limit proposal s → s.maxBal < b → b ≤ limit →
      Reachable limit proposal (respond s b)
  | phase2b {s b v} : Reachable limit proposal s → 0 < b → s.maxBal ≤ b → b ≤ limit →
      proposal b = some v → Reachable limit proposal (vote s b v)

structure Bits where
  replied : Nat → Bool
  voted : Nat → Bool

def encode (s : State α) : Bits :=
  ⟨fun i => (s.replies i).isSome, fun i => (s.votes i).isSome⟩

/-- Scan ballots from the bound down to one, returning zero if no bit is set. -/
def highest (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p (n+1) then n+1 else highest p n

def Bits.participated (bits : Bits) (i : Nat) : Bool := bits.replied i || bits.voted i

def value (proposal : Nat → Option α) (b : Nat) : Option α :=
  if b = 0 then none else proposal b

def decode (limit : Nat) (proposal : Nat → Option α) (bits : Bits) : State α :=
  let latest := highest bits.voted limit
  { replies := fun i =>
      if bits.replied i then
        let prior := highest bits.voted (i - 1)
        some (prior, value proposal prior)
      else none
    votes := fun i => if bits.voted i then proposal i else none
    maxBal := highest bits.participated limit
    maxVBal := latest
    maxVal := value proposal latest }

private structure Last (p : Nat → Bool) (k : Nat) : Prop where
  upper : ∀ i, p i → i ≤ k
  hit : 0 < k → p k

private theorem Last.highest_eq {p : Nat → Bool} {k n : Nat} (h : Last p k) (le : k ≤ n) :
    highest p n = k := by
  induction n with
  | zero => simp [highest]; omega
  | succ n ih =>
    rw [highest]
    split
    next hit => exact Nat.le_antisymm (h.upper _ hit) le
    next miss =>
      apply ih
      by_cases eq : k = n + 1
      · subst k
        exact False.elim (miss (h.hit (by omega)))
      · omega

private theorem highest_congr {p q : Nat → Bool} {n : Nat}
    (h : ∀ i, i ≤ n → p i = q i) : highest p n = highest q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [highest, h (n+1) (by omega), ih (fun i hi => h i (by omega))]

private structure Valid (limit : Nat) (proposal : Nat → Option α) (s : State α) : Prop where
  bound : s.maxBal ≤ limit
  typeOK : s.maxVBal ≤ s.maxBal
  promised : Last (encode s).participated s.maxBal
  voted : Last (encode s).voted s.maxVBal
  latest : s.maxVal = value proposal s.maxVBal
  votePayload : ∀ i v, s.votes i = some v → proposal i = some v
  replyPayload : ∀ i msg, s.replies i = some msg →
    0 < i ∧ msg = (highest (encode s).voted (i-1), value proposal (highest (encode s).voted (i-1)))

private theorem valid {limit : Nat} {proposal : Nat → Option α} {s : State α}
    (h : Reachable limit proposal s) : Valid limit proposal s := by
  induction h with
  | start =>
    constructor
    · exact Nat.zero_le _
    · exact Nat.le_refl _
    · constructor <;> simp [encode, Bits.participated, initial]
    · constructor <;> simp [encode, initial]
    · rfl
    · simp [initial]
    · simp [initial]
  | @phase1b s b _ lt le ih =>
    refine ⟨le, Nat.le_trans ih.typeOK (Nat.le_of_lt lt), ?_, ih.voted, ih.latest, ih.votePayload, ?_⟩
    · constructor
      · intro i hit
        by_cases eq : i = b
        · exact Nat.le_of_eq eq
        · exact Nat.le_trans (ih.promised.upper i (by
            simpa [Bits.participated, encode, respond, eq] using hit)) (Nat.le_of_lt lt)
      · simp [Bits.participated, encode, respond]
    · intro i msg hit
      by_cases eq : i = b
      · subst i
        simp [respond] at hit
        have prior := ih.voted.highest_eq (n := b-1) (by have := ih.typeOK; omega)
        refine ⟨by omega, ?_⟩
        change highest (encode (respond s b)).voted (b-1) = s.maxVBal at prior
        rw [prior, ← hit, ih.latest]
      · exact ih.replyPayload i msg (by simpa [respond, eq] using hit)
  | @phase2b s b v _ pos ge le agrees ih =>
    refine ⟨le, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro i hit
        by_cases eq : i = b
        · exact Nat.le_of_eq eq
        · exact Nat.le_trans (ih.promised.upper i (by
            simpa [Bits.participated, encode, vote, eq] using hit)) ge
      · simp [Bits.participated, encode, vote]
    · constructor
      · intro i hit
        by_cases eq : i = b
        · exact Nat.le_of_eq eq
        · exact Nat.le_trans (ih.voted.upper i (by
            simpa [encode, vote, eq] using hit)) (Nat.le_trans ih.typeOK ge)
      · simp [encode, vote]
    · simp [vote, value, show b ≠ 0 by omega, agrees]
    · intro i w hit
      by_cases eq : i = b
      · subst i
        simpa [vote, agrees] using hit
      · exact ih.votePayload i w (by simpa [vote, eq] using hit)
    · intro i msg hit
      obtain ⟨positive, prior⟩ := ih.replyPayload i msg hit
      have ib : i ≤ b := Nat.le_trans (ih.promised.upper i (by
        change s.replies i = some msg at hit
        simp [Bits.participated, encode, hit])) ge
      -- A later vote cannot affect the snapshot in a previously sent promise.
      have same : highest (encode (vote s b v)).voted (i-1) = highest (encode s).voted (i-1) :=
        highest_congr fun j hj => by simp [vote, encode, show j ≠ b by omega]
      exact ⟨positive, by rw [same, prior]⟩

theorem decode_encode {limit : Nat} {proposal : Nat → Option α} {s : State α}
    (h : Reachable limit proposal s) : decode limit proposal (encode s) = s := by
  have inv := valid h
  have latest := inv.voted.highest_eq (Nat.le_trans inv.typeOK inv.bound)
  unfold decode
  dsimp only
  rw [inv.promised.highest_eq inv.bound, latest, ← inv.latest]
  congr 1
  · funext i
    cases hit : s.replies i with
    | none => simp [encode, hit]
    | some msg =>
      have payload := (inv.replyPayload i msg hit).2
      simp [encode, hit, payload]
  · funext i
    cases hit : s.votes i with
    | none => simp [encode, hit]
    | some v => simp [encode, hit, inv.votePayload i v hit]

theorem encode_injective {limit : Nat} {proposal : Nat → Option α} {s t : State α}
    (hs : Reachable limit proposal s) (ht : Reachable limit proposal t)
    (same : encode s = encode t) : s = t :=
  (decode_encode hs).symm.trans ((congrArg (decode limit proposal) same).trans (decode_encode ht))

/-- The native layout stores ballots 1 through `limit`, with no sentinel slot. -/
def bitsAt (limit : Nat) (s : State α) (i : Fin limit) : Bool × Bool :=
  ((encode s).replied (i.val + 1), (encode s).voted (i.val + 1))

private theorem outside {limit : Nat} {proposal : Nat → Option α} {s : State α}
    (h : Reachable limit proposal s) {i : Nat} (out : i = 0 ∨ limit < i) :
    ((encode s).replied i, (encode s).voted i) = (false, false) := by
  induction h with
  | start => rfl
  | @phase1b s b _ lt le ih =>
    simpa [respond, encode, show i ≠ b by omega] using ih
  | @phase2b s b v _ pos _ le _ ih =>
    simpa [vote, encode, show i ≠ b by omega] using ih

/-- Two bits per positive ballot distinguish all local states for the same proposals. -/
theorem state_eq_iff {limit : Nat} {proposal : Nat → Option α} {s t : State α}
    (hs : Reachable limit proposal s) (ht : Reachable limit proposal t) :
    s = t ↔ bitsAt limit s = bitsAt limit t := by
  refine ⟨congrArg (bitsAt limit), fun eq => encode_injective hs ht ?_⟩
  have same (i : Nat) :
      ((encode s).replied i, (encode s).voted i) = ((encode t).replied i, (encode t).voted i) := by
    by_cases out : i = 0 ∨ limit < i
    · exact (outside hs out).trans (outside ht out).symm
    · cases i with
      | zero => omega
      | succ j => exact congrFun eq ⟨j, by omega⟩
  unfold encode
  congr 1
  · exact funext fun i => congrArg Prod.fst (same i)
  · exact funext fun i => congrArg Prod.snd (same i)

private theorem highest_le (p : Nat → Bool) (n : Nat) : highest p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [highest]
    split <;> omega

private theorem highest_or (p q : Nat → Bool) (n : Nat) :
    highest (fun i => p i || q i) n = max (highest p n) (highest q n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := highest_le p n
    have := highest_le q n
    cases hp : p (n+1) <;> cases hq : q (n+1) <;>
      simp [highest, hp, hq, ih] <;> omega

/-- In Phase2a, `allow` looks for the highest earlier ballot with any vote
by the selected responders. This gives exactly the maximum of the prior
ballots carried by their 1b messages, including zero when nobody voted. -/
theorem selected_highest {limit b : Nat} {proposal : Nat → Option α}
    (selected : List (State α))
    (responders : ∀ s ∈ selected, Reachable limit proposal s ∧ (s.replies b).isSome) :
    highest (fun i => selected.any fun s => (encode s).voted i) (b-1) =
      selected.foldr (fun s acc => max (((s.replies b).map Prod.fst).getD 0) acc) 0 := by
  induction selected with
  | nil =>
    exact Last.highest_eq (p := fun _ => false) ⟨by simp, by simp⟩ (Nat.zero_le _)
  | cons s rest ih =>
    obtain ⟨reach, replied⟩ := responders s (by simp)
    obtain ⟨msg, hit⟩ := Option.isSome_iff_exists.mp replied
    have payload := ((valid reach).replyPayload b msg hit).2
    have tail := ih (fun t ht => responders t (by simp [ht]))
    simp only [List.any_cons, List.foldr_cons, highest_or, tail, hit, payload,
      Option.map_some, Option.getD_some]

/-- One three-bit lane of the history in `allow`. Bit zero is acceptor zero. -/
def voteMask (x y z : Bool) : BitVec 3 :=
  (if x then 1 else 0) ||| (if y then 2 else 0) ||| (if z then 4 else 0)

def selectThree (m : BitVec 3) (x y z : State α) : List (State α) :=
  (if m[0] then [x] else []) ++ (if m[1] then [y] else []) ++ (if m[2] then [z] else [])

private theorem voteMask_nonzero : ∀ (m : BitVec 3) (x y z : Bool),
    ((m &&& voteMask x y z) != 0) = ((m[0] && x) || (m[1] && y) || (m[2] && z)) := by
  decide +kernel

/-- For the three-acceptor instance, scan the history lanes intersected with
the selection mask. The result is the maximum of the selected 1b payloads. -/
theorem allow_three {limit b : Nat} {proposal : Nat → Option α}
    (m : BitVec 3) (x y z : State α)
    (responders : ∀ s ∈ selectThree m x y z, Reachable limit proposal s ∧ (s.replies b).isSome) :
    highest (fun i => (m &&& voteMask ((encode x).voted i) ((encode y).voted i)
      ((encode z).voted i)) != 0) (b-1) =
      (selectThree m x y z).foldr (fun s acc => max (((s.replies b).map Prod.fst).getD 0) acc) 0 := by
  rw [← selected_highest _ responders]
  apply highest_congr
  intro i _
  rw [voteMask_nonzero]
  cases hx : m[0] <;> cases hy : m[1] <;> cases hz : m[2] <;>
    simp [selectThree, hx, hy, hz, Bool.or_assoc]

end PaxosHistory
