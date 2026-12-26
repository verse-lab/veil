module

public import Examples.TLA.Paxos
public import PaxosChecks

@[expose] public section

namespace PaxosChecks
open Veil Paxos

variable {A V Q : Type} {n : Nat} {L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]

local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "R" => Theory A V Q n L C
local notation "S" => State (FieldConcreteType A V Q n L C)
variable [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

variable [Enumeration Q] [∀ (a : A) (q : Q), Decidable (a ∈ q)]

def chosen (s : S) (v : V) : Bool :=
  (Enumeration.allValues : List B).any fun b =>
    (Enumeration.allValues : List Q).any fun q =>
      (Enumeration.allValues : List A).all fun a =>
        !(decide (a ∈ q)) || TSet.contains (Msg.phase2b a b v : M) (s.msgs : L)

theorem chosen_spec (s : S) (v : V) : chosen s v = true ↔ Chosen v ({} : R) s := by
  cases s
  change _ ↔ ∃ b : B, ∃ q : Q, ∀ a : A, a ∈ q →
    TSet.contains (Msg.phase2b a b v : M) (_ : L) = true
  have impl (p q : Prop) : (¬ p ∨ q) ↔ (p → q) := by grind
  simp [chosen, Enumeration.complete, impl]
  rfl

def flag (b : Bool) : BitVec 64 := if b then 1 else 0
def word {n : Nat} (b : BallotTy n) := BitVec.ofNat 64 b.val

def check (s : S) (v w : V) (a : A) : BitVec 64 :=
  safe (flag (chosen s v)) (flag (decide (w ≠ v) && chosen s w))
    (word (FinmapLike.get s.maxVBal a)) (word (FinmapLike.get s.maxBal a))

private theorem flag_zero (b : Bool) : flag b = 0#64 ↔ ¬ b = true := by
  cases b <;> decide

private theorem cmp {n : Nat} (h : n + 2 ≤ 2^64) (x y : BallotTy n) : word x ≤ word y ↔ x ≤ y := by
  rw [word, word, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt h), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt h)]
  rfl

theorem pointwise (s : S) (bound : n + 2 ≤ 2^64) (v w : V) (a : A) :
    check s v w a = 1 ↔
    (Chosen v ({} : R) s ∧ Chosen w ({} : R) s → v = w) ∧
    FinmapLike.get s.maxVBal a ≤ FinmapLike.get s.maxBal a := by
  rw [← chosen_spec, ← chosen_spec]
  simp [check, safe, flag_zero, cmp bound]
  grind

theorem checks_correct (s : S) (bound : n + 2 ≤ 2^64) :
    (∀ v w a, check s v w a = 1) ↔ Consistency ({} : R) s ∧ TypeOK ({} : R) s := by
  simp only [pointwise s bound]
  have typeOK : TypeOK ({} : R) s ↔ ∀ a : A, FinmapLike.get s.maxVBal a ≤ FinmapLike.get s.maxBal a := by
    cases s
    rfl
  have cons : Consistency ({} : R) s ↔
      ∀ v w : V, Chosen v ({} : R) s ∧ Chosen w ({} : R) s → v = w := by
    cases s
    rfl
  rw [typeOK, cons]
  exact ⟨fun h => ⟨fun v w => (h v w default).1, fun a => (h default default a).2⟩,
    fun ⟨h, p⟩ v w a => ⟨h v w, p a⟩⟩

end PaxosChecks
