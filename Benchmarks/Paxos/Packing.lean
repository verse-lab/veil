module

public import History

/-!
The four-ballot key used by the native Paxos search. The model below assumes
the guarded local histories from History.lean, one proposal per ballot, a
quorum before a proposal, and a proposal before any vote. These are explicit
hypotheses. This file does not establish a simulation of the C code.
-/

@[expose] public section

namespace PaxosHistory

abbrev Value := Fin 3

/-- All four kinds of messages, with payloads determined by the local histories. -/
structure Snapshot where
  prepared : Fin 4 → Bool
  proposals : Fin 4 → Option Value
  acceptors : Fin 3 → State Value

namespace Snapshot

def proposalAt (s : Snapshot) (b : Nat) : Option Value :=
  if b = 0 then none else if h : b - 1 < 4 then s.proposals ⟨b - 1, h⟩ else none

def mask (f : Fin 3 → Bool) : Nat := (voteMask (f 0) (f 1) (f 2)).toNat

theorem mask_lt (f : Fin 3 → Bool) : mask f < 8 :=
  BitVec.isLt _

theorem mask_inj {f g : Fin 3 → Bool} (h : mask f = mask g) : f = g := by
  have inj : ∀ a b c x y z, (voteMask a b c).toNat = (voteMask x y z).toNat →
      a = x ∧ b = y ∧ c = z := by decide +kernel
  obtain ⟨h0, h1, h2⟩ := inj _ _ _ _ _ _ h
  funext i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

def replies (s : Snapshot) (i : Fin 4) (a : Fin 3) := (bitsAt 4 (s.acceptors a) i).1
def votes (s : Snapshot) (i : Fin 4) (a : Fin 3) := (bitsAt 4 (s.acceptors a) i).2

def allowed (sent : Bool) (r : Nat) (p : Option Value) (v : Nat) : Prop :=
  r < 8 ∧ v < 8 ∧
  (sent = false → r = 0 ∧ p = none) ∧
  (p = none → v = 0) ∧
  (p ≠ none → r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 7)

def Valid (s : Snapshot) : Prop :=
  (∀ a, Reachable 4 s.proposalAt (s.acceptors a)) ∧
  ∀ i, allowed (s.prepared i) (mask (s.replies i)) (s.proposals i) (mask (s.votes i))

/-- The arithmetic in paxos.c's digit function. -/
def encodeBallot (sent : Bool) (r : Nat) (p : Option Value) (v : Nat) : Nat :=
  if !sent then 0 else
  match p with
  | none => 1 + r
  | some value =>
    -- Natural subtraction sends the four quorum-covering masks 3, 5, 6, 7 to 0..3.
    let rank := r - 4
    9 + 32 * value.val + 8 * rank + v

private theorem bounds {sent r p v} (h : allowed sent r p v) :
    encodeBallot sent r p v < 105 := by
  cases sent <;> cases p <;> simp [allowed, encodeBallot] at * <;> omega

private theorem unique {a r p v b x q y}
    (h : allowed a r p v) (k : allowed b x q y)
    (eq : encodeBallot a r p v = encodeBallot b x q y) :
    a = b ∧ r = x ∧ p = q ∧ v = y := by
  cases a <;> cases b <;> cases p <;> cases q <;>
    simp [allowed, encodeBallot, Fin.ext_iff] at * <;> omega

def digit (s : Snapshot) (i : Fin 4) : Nat :=
  encodeBallot (s.prepared i) (mask (s.replies i)) (s.proposals i) (mask (s.votes i))

def key (s : Snapshot) : Nat :=
  s.digit 0 + 128 * s.digit 1 + 16384 * s.digit 2 + 2097152 * s.digit 3

private theorem digit_lt {s : Snapshot} (hs : s.Valid) (i : Fin 4) : s.digit i < 105 :=
  bounds (hs.2 i)

theorem key_lt {s : Snapshot} (hs : s.Valid) : s.key < 2^28 := by
  have := digit_lt hs 0
  have := digit_lt hs 1
  have := digit_lt hs 2
  have := digit_lt hs 3
  unfold key
  omega

theorem key_injective {s t : Snapshot} (hs : s.Valid) (ht : t.Valid)
    (same : s.key = t.key) : s = t := by
  have digits (i : Fin 4) : s.digit i = t.digit i := by
    have := digit_lt hs 0
    have := digit_lt hs 1
    have := digit_lt hs 2
    have := digit_lt hs 3
    have := digit_lt ht 0
    have := digit_lt ht 1
    have := digit_lt ht 2
    have := digit_lt ht 3
    unfold key at same
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  have fields (i : Fin 4) := unique (hs.2 i) (ht.2 i) (digits i)
  have preparedEq := funext fun i => (fields i).1
  have proposalEq := funext fun i => (fields i).2.2.1
  have historyEq : s.proposalAt = t.proposalAt := by
    funext b
    simp [proposalAt, proposalEq]
  have acceptorEq : s.acceptors = t.acceptors := by
    funext a
    apply (state_eq_iff (hs.1 a) (historyEq.symm ▸ ht.1 a)).mpr
    funext i
    exact Prod.ext (congrFun (mask_inj (fields i).2.1) a)
      (congrFun (mask_inj (fields i).2.2.2) a)
  cases s
  cases t
  congr

/-- The shared ownership table uses a dense radix, skipping unused codes. -/
def ownerIndex (s : Snapshot) : Nat :=
  s.digit 0 + 105 * s.digit 1 + 11025 * (s.digit 2 + 105 * s.digit 3)

theorem ownerIndex_lt {s : Snapshot} (hs : s.Valid) : s.ownerIndex < 105^4 := by
  have := digit_lt hs 0
  have := digit_lt hs 1
  have := digit_lt hs 2
  have := digit_lt hs 3
  unfold ownerIndex
  omega

theorem ownerIndex_injective {s t : Snapshot} (hs : s.Valid) (ht : t.Valid)
    (same : s.ownerIndex = t.ownerIndex) : s = t := by
  apply key_injective hs ht
  have := digit_lt hs 0
  have := digit_lt hs 1
  have := digit_lt hs 2
  have := digit_lt hs 3
  have := digit_lt ht 0
  have := digit_lt ht 1
  have := digit_lt ht 2
  have := digit_lt ht 3
  unfold ownerIndex at same
  unfold key
  omega

end Snapshot
end PaxosHistory
