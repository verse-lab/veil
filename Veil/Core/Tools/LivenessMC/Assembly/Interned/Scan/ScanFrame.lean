module

public import Scan
public import Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFast

/-!
The assembly scan flattens the retained successor rows, reads live positions
at component closure and delays the mark shift until the end. Lasso skips
uniform suffixes and stops once both masks are final. Neither shortcut changes
the masks returned by scanning every record.
-/

namespace GenericLasso.Interned.Scan
open Lasso

variable {State : Type u} {L : Type w} [BEq State] [Hashable State]

/-- At closure a cleared live-index cell contains 0 and live index j is stored
as j + 1. An absent option payload (the no-option case) contributes no bits. -/
@[expose] public def row (liveIndex : Std.HashMap State Nat) (ss : Array State)
    (os : Array Nat) (k : Nat) : List Edge :=
  if h : k < ss.size then
    ⟨(liveIndex[ss[k]]?.map (· + 1)).getD 0, os[k]?.getD 0⟩ ::
      row liveIndex ss os (k + 1)
  else []
termination_by ss.size - k

/-- All retained successors, starting with the row at live index i. -/
@[expose] public def records (liveIndex : Std.HashMap State Nat)
    (lsuccs : Array (Array State)) (lopts : Array (Array Nat)) (i : Nat) : List Edge :=
  if h : i < lsuccs.size then
    row liveIndex lsuccs[i] (lopts[i]?.getD #[]) 0 ++ records liveIndex lsuccs lopts (i + 1)
  else []
termination_by lsuccs.size - i

private theorem getD_eq_bang {α : Type} [Inhabited α] (a : Array α) (k : Nat) :
    a[k]?.getD default = a[k]! := by
  rw [getElem!_def]
  cases a[k]? <;> rfl

private def decoded (shift : Nat) (r : Nat × Nat) := (r.1, r.2 >>> shift)

private theorem fold_append (lower : Nat) (xs ys : List Edge) (alive raw : Nat) :
    fold lower (xs ++ ys) alive raw =
      let r := fold lower xs alive raw
      fold lower ys r.1 r.2 := by
  induction xs generalizing alive raw with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append, fold]
    split <;> apply ih

/-- After an internal edge in a uniform row, every remaining update is idempotent. -/
private theorem fold_uniform (liveIndex : Std.HashMap State Nat) (ss : Array State)
    (os : Array Nat) (lower k alive raw bits : Nat)
    (hu : ∀ j, j < ss.size → os[j]! = bits) :
    fold lower (row liveIndex ss os k) (alive &&& bits) (raw ||| bits) =
      (alive &&& bits, raw ||| bits) := by
  induction k using row.induct ss with
  | case1 k hk ih =>
    rw [row, dite_eq_left hk, fold, show os[k]?.getD 0 = bits from (getD_eq_bang os k).trans (hu k hk)]
    simp only [Nat.and_assoc, Nat.and_self, Nat.or_assoc, Nat.or_self, ite_self, ih]
  | case2 k hk => rw [row, dite_eq_right hk, fold]

private theorem fold_row (liveIndex : Std.HashMap State Nat) (lo shift : Nat)
    (ss : Array State) (os : Array Nat) (uniform : Bool) (k alive raw : Nat)
    (hu : uniform = true → ∀ j, j < ss.size → os[j]! = os[0]!) :
    decoded shift (fold (lo + 1) (row liveIndex ss os k) alive raw) =
      scanEdgesF liveIndex lo shift ss os uniform k alive (raw >>> shift) := by
  induction k using row.induct ss generalizing alive raw with
  | case1 k hk ih =>
    rw [row, dite_eq_left hk, fold, scanEdgesF, dite_eq_left hk]
    cases he : liveIndex[ss[k]]? with
    | none => simpa using ih alive raw
    | some j =>
      by_cases hj : lo ≤ j
      · simp only [Option.map_some, Option.getD_some, Nat.add_lt_add_iff_right,
          Nat.not_lt_of_le hj, ite_false, hj, ite_true, show os[k]?.getD 0 = os[k]! from getD_eq_bang os k]
        split
        · next h =>
          rw [fold_uniform _ _ _ _ _ _ _ _ (fun j hj => (hu h j hj).trans (hu h k hk).symm)]
          simp only [decoded, Nat.shiftRight_or_distrib]
        · simpa only [Nat.shiftRight_or_distrib] using ih (alive &&& os[k]!) (raw ||| os[k]!)
      · simpa [hj, Nat.lt_of_not_ge hj] using ih alive raw
  | case2 k hk => rw [row, dite_eq_right hk, fold, scanEdgesF, dite_eq_right hk]; rfl

private theorem marks_full {bits shift marks : Nat} (hb : bits < 2 ^ (shift + marks)) :
    ((1 <<< marks) - 1) ||| (bits >>> shift) = (1 <<< marks) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hi : i < marks
  · simp [hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.le_of_not_gt hi) shift)))]
    simp

/-- After Lasso's early exit, even a full scan leaves the decoded masks unchanged. -/
private theorem fold_saturated (es : List Edge) (lower shift marks raw : Nat)
    (hbits : ∀ e ∈ es, e.bits < 2 ^ (shift + marks))
    (hfull : raw >>> shift = (1 <<< marks) - 1) :
    decoded shift (fold lower es 0 raw) = (0, (1 <<< marks) - 1) := by
  induction es generalizing raw with
  | nil => exact Prod.ext rfl hfull
  | cons e es ih =>
    obtain ⟨hb, htail⟩ := List.forall_mem_cons.mp hbits
    rw [fold, Nat.zero_and]
    split
    · exact ih raw htail hfull
    · apply ih _ htail
      rw [Nat.shiftRight_or_distrib, hfull, marks_full hb]

private theorem fold_records (cs : CompiledSpec State L) (liveIndex : Std.HashMap State Nat)
    (lsuccs : Array (Array State)) (lopts : Array (Array Nat)) (lo i alive raw : Nat)
    (hbits : ∀ e ∈ records liveIndex lsuccs lopts i,
      e.bits < 2 ^ (cs.numOptions + cs.numOptMarks)) :
    decoded cs.numOptions (fold (lo + 1) (records liveIndex lsuccs lopts i) alive raw) =
      scanLiveF cs liveIndex lsuccs lopts lo ((1 <<< cs.numOptMarks) - 1) i alive
        (raw >>> cs.numOptions) := by
  induction i using records.induct lsuccs generalizing alive raw with
  | case1 i hi ih =>
    rw [scanLiveF, dite_eq_left hi]
    split
    · next hexit =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hexit
      obtain ⟨rfl, hfull⟩ := hexit
      exact (fold_saturated _ _ _ _ _ hbits hfull).trans (by rw [hfull])
    · rw [records, dite_eq_left hi] at hbits ⊢
      rw [fold_append, show lopts[i]?.getD #[] = lopts[i]! from getD_eq_bang lopts i,
        ← fold_row]
      · exact ih _ _ (List.forall_mem_append.mp hbits).2
      · intro hu j hj
        exact (sameBitsFrom_eq_true _ _ _ _ _ rfl).mp hu j (Nat.zero_le j) hj
  | case2 i hi =>
    rw [records, dite_eq_right hi, fold, scanLiveF, dite_eq_right hi]
    rfl

/-- Scanning the retained records produces exactly Lasso's region and mark masks. -/
public theorem fold_eq_scanFrameF (cs : CompiledSpec State L) (liveIndex : Std.HashMap State Nat)
    (lsuccs : Array (Array State)) (lopts : Array (Array Nat)) (lo : Nat)
    (hbits : ∀ e ∈ records liveIndex lsuccs lopts lo,
      e.bits < 2 ^ (cs.numOptions + cs.numOptMarks)) :
    let r := fold (lo + 1) (records liveIndex lsuccs lopts lo) ((1 <<< cs.numOptions) - 1) 0
    (r.1, r.2 >>> cs.numOptions) = scanFrameF cs liveIndex lsuccs lopts lo := by
  simpa only [scanFrameF, decoded, Nat.zero_shiftRight] using
    fold_records cs liveIndex lsuccs lopts lo lo ((1 <<< cs.numOptions) - 1) 0 hbits

end GenericLasso.Interned.Scan
