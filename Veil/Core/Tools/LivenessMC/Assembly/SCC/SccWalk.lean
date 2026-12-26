module

public import SccStream

/-!
Validate a proposed stem and loop by streaming the relevant rows again.
Every claimed edge must appear before the first zero at its source.
The same packed word supplies both the target and the missing-mark bits.
-/

@[expose] public section

namespace GenericLasso.SCC.Stream

def findEdge (next : Next) (key e : UInt64) (i : Nat) : Nat → Bool
  | 0 => false
  | budget + 1 =>
    let actual := next key i.toUInt64
    if actual == 0 then false
    else if actual == e then true
    else findEdge next key e (i+1) budget

/-- Carry just the current vertex and the intersection of missing marks.
Bits 3 through 26 encode a nonzero vertex ID, bits 27 through 30 the mask. -/
def follow (next : Next) (budget x : Nat) (mask : UInt64) :
    List UInt64 → Option (Nat × UInt64)
  | [] => some (x, mask)
  | e :: es =>
    if target e != 0 && e &&& 0x7ffffff8 == e && findEdge next (x.toUInt64 <<< 3) e 0 budget then
      follow next budget (target e).toNat (mask &&& e) es
    else none

/-- Roots are vertex IDs. Both lists contain packed edges. The stem ends
at the anchor and the loop includes its closing edge. Each lookup may
inspect at most `budget` entries of the current row. -/
def verifyWalk (next : Next) (budget : Nat) (roots : List Nat) (root : Nat)
    (stem loop : List UInt64) : Bool :=
  if root != 0 && decide (root < 2^24) && decide (root ∈ roots) && !loop.isEmpty then
    match follow next budget root 0 stem with
    | none => false
    | some (anchor, _) => follow next budget anchor 0x78000000 loop == some (anchor, 0)
  else false

variable {next : Next} {x y budget : Nat} {e mask result : UInt64}

private theorem found {key : UInt64} {i : Nat} (h : findEdge next key e i budget = true) :
    ∃ j : Nat, next key j.toUInt64 = e ∧ e ≠ 0 ∧
      ∀ k : Nat, i ≤ k → k < j → next key k.toUInt64 ≠ 0 := by
  induction budget generalizing i with
  | zero => contradiction
  | succ n ih =>
    simp only [findEdge, beq_iff_eq] at h
    split at h
    · contradiction
    rename_i nz
    split at h
    · rename_i eq
      exact ⟨i, eq, eq ▸ nz, by omega⟩
    obtain ⟨j, atJ, ne, before⟩ := ih h
    refine ⟨j, atJ, ne, ?_⟩
    intro k le lt
    rcases Nat.eq_or_lt_of_le le with rfl | later
    · exact nz
    exact before _ later lt

theorem follow_cons {es : List UInt64}
    (h : follow next budget x mask (e :: es) = some (y, result)) :
    Emits next x e ∧ follow next budget (target e).toNat (mask &&& e) es = some (y, result) := by
  rw [follow] at h
  split at h
  · rename_i ok
    obtain ⟨j, atJ, ne, before⟩ := found (Bool.and_eq_true _ _ |>.mp ok).2
    exact ⟨⟨j, atJ, ne, fun k lt => before k (Nat.zero_le k) lt⟩, h⟩
  contradiction

theorem verifyWalk_parts {roots : List Nat} {stem loop : List UInt64}
    (ok : verifyWalk next budget roots x stem loop = true) :
    x ∈ roots ∧ loop ≠ [] ∧ ∃ anchor mask,
      follow next budget x 0 stem = some (anchor, mask) ∧
      follow next budget anchor 0x78000000 loop = some (anchor, 0) := by
  simp only [verifyWalk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at ok
  split at ok
  · rename_i valid
    split at ok
    · contradiction
    exact ⟨valid.1.2, valid.2, _, _, by assumption, beq_iff_eq.mp ok⟩
  contradiction

end GenericLasso.SCC.Stream
