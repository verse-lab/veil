module

public import Instance
public import Filter

/-!
Numerical Phase 2a filter used by `filter_proposals` in `Lasso.c`. The table
is a function from ballot words to masks, updated in one pass over the
current parent. The proofs concern the arithmetic and ordered label list.
Allocation, indexing and pointer updates in the C adapter remain trusted.
-/

@[expose] public section

namespace PaxosNative.Runtime
open Veil Paxos GenericLace.Native

/-- A Phase 2a blocks the ballot. A Phase 1b contributes its acceptor bit. -/
def contribution (x : Row) : Nat :=
  if x.tag = 2 then 2^63 else if x.tag = 3 then 2^x.acc.toNat else 0

def record (m : W → Nat) (x : Row) (b : W) : Nat :=
  if x.bal = b then m b ||| contribution x else m b

def replies (xs : List Row) : W → Nat := xs.foldl record (fun _ => 0)

def keep (a : Nat) (m : W → Nat) : Action → Bool
  | .propose b => b != 0 && !(m b).testBit 63 &&
      (majorities a).any fun q => (m b &&& q) == q
  | _ => true

/-- Threading retained proposal labels backwards into the Phase 2b list
results in this order. The other three phases pass through unchanged. -/
def filtered (a n : Nat) (ss : List Slot) (xs : List Row) : List Action :=
  (labels n ss).filter (keep a (replies xs))

private theorem bit (xs : List Row) (b : W) (i : Nat) :
    (replies xs b).testBit i = xs.any fun x => x.bal == b && (contribution x).testBit i := by
  have aux (m : W → Nat) : (xs.foldl record m b).testBit i =
      ((m b).testBit i || (xs.any fun x => x.bal == b && (contribution x).testBit i)) := by
    induction xs generalizing m with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      by_cases h : x.bal = b
      · simp [record,h,Nat.testBit_or,Bool.or_assoc]
      · simp [record,h,beq_eq_false_iff_ne.mpr h]
  simpa [replies] using aux (fun _ => 0)

private theorem subset (a m q : Nat) (hq : q < 2 ^ a) :
    m &&& q = q ↔ ∀ i < a, q.testBit i = true → m.testBit i = true := by
  constructor
  · intro h i _ hi
    have := congrArg (fun x : Nat => x.testBit i) h
    simpa [Nat.testBit_and,hi] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < a
    · cases e : q.testBit i with
      | false => simp
      | true => simp [h i hi e]
    · have lt := Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi))
      simp [Nat.testBit_lt_two_pow lt]

private theorem pairs (l : List Nat) (q : Nat) :
    (l.map (BitVec.ofNat 64)).zip (l.map q.testBit) =
      l.map fun i => (BitVec.ofNat 64 i, q.testBit i) := by
  induction l <;> simp [*]

variable (a v : Nat) [NeZero a] [NeZero v]
  (ha : a ≤ 2 ^ 63) (hv : v < 2 ^ 63) (n : Nat) (s : State a v n)
local notation "k" => finCodec a v ha hv
local notation "xs" => messages k s

private theorem acc_lt (x : Row) (hx : x ∈ xs) (tag : x.tag = 3) : x.acc.toNat < a := by
  obtain ⟨msg,_,rfl⟩ := List.mem_map.mp hx
  cases msg <;> simp [encode] at tag
  rename_i i b p o mem
  simp [encode,finCodec,Nat.mod_eq_of_lt (show i.val < 2^64 by omega)]

/-- Every intermediate mask during the scan fits in one unsigned word. -/
theorem replies_fit (narrow : a ≤ 63) (ys : List Row) (sub : ys ⊆ xs) (b : W) :
    replies ys b < 2 ^ 64 := by
  have aux (m : W → Nat) (h : m b < 2 ^ 64) : ys.foldl record m b < 2 ^ 64 := by
    induction ys generalizing m with
    | nil => exact h
    | cons x ys ih =>
      obtain ⟨hx,tail⟩ := List.cons_subset.mp sub
      apply ih tail
      unfold record
      split
      · apply Nat.or_lt_two_pow h
        unfold contribution
        split
        · decide
        · split
          · rename_i tag
            have := acc_lt a v ha hv n s x hx tag
            exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
          · decide
      · exact h
  exact aux (fun _ => 0) (by decide)

private theorem any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨x,hx,t⟩ <;> exact ⟨x,hx,by simpa only [h x hx] using t⟩

private theorem blocked (narrow : a ≤ 63) (b : W) :
    (replies xs b).testBit 63 = existsRequest 2 b xs := by
  rw [bit,existsRequest]
  apply any_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,contribution]
  split
  · rename_i h
    rw [Nat.testBit_two_pow]
    simp [h]
  · rename_i h
    split
    · rename_i tag
      have := acc_lt a v ha hv n s x hx tag
      rw [Nat.testBit_two_pow]
      simp [tag,show x.acc.toNat ≠ 63 by omega]
    · simp only [h,Nat.zero_testBit]
      simp

private theorem replied (b : W) (i : Nat) (hi : i < 63) :
    (replies xs b).testBit i = (xs).any (reports b (BitVec.ofNat 64 i)) := by
  rw [bit]
  apply any_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [reports,Bool.and_eq_true,beq_iff_eq,contribution]
  split
  · rename_i h
    rw [Nat.testBit_two_pow]
    simp [h,show 63 ≠ i by omega]
  · split
    · rename_i tag
      rw [Nat.testBit_two_pow]
      simp [tag,← BitVec.toNat_inj,Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    · rename_i tag
      simp only [tag,Nat.zero_testBit]
      simp

private theorem covered (narrow : a ≤ 63) (b : W) (q : Nat) (hq : q ∈ majorities a) :
    (((List.range a).map (BitVec.ofNat 64)).zip (bits a q)).all
      (fun (u, req) => !req || (xs).any (reports b u)) =
    ((replies xs b &&& q) == q) := by
  have lt := List.mem_range.mp (List.mem_filter.mp hq).1
  apply Bool.eq_iff_iff.mpr
  rw [bits,pairs,List.all_eq_true,List.forall_mem_map,beq_iff_eq,subset a _ _ lt]
  simp only [List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [replied a v ha hv n s b i (Nat.lt_of_lt_of_le hi narrow)]
  cases q.testBit i <;> simp

theorem filteredLabels_eq (narrow : a ≤ 63) :
    filteredLabels k s = filtered a n (slots k s) xs := by
  unfold filteredLabels filtered
  dsimp only
  rw [parameters_eq,labels_eq]
  have keys : (Enumeration.allValues : List (Fin a)).map (finCodec a v ha hv).acc =
      (List.range a).map (BitVec.ofNat 64) := by
    change (List.finRange a).map (fun i => BitVec.ofNat 64 i.val) = _
    apply List.ext_getElem <;> simp
  rw [keys]
  apply List.filter_congr
  intro l _
  cases l with
  | propose b =>
    simp only [Parameters.keepAction,keep,blocked a v ha hv n s narrow,domains,List.any_map]
    congr 1
    apply any_congr
    exact covered a v ha hv n s narrow b
  | _ => rfl

/-- The two expansion modes emit identical change rows before decoding. -/
theorem filtered_rows_eq (narrow : a ≤ 63) :
    (domains a v).expand xs (filtered a n (slots k s) xs) =
      (domains a v).expand xs (labels n (slots k s)) := by
  rw [← filteredLabels_eq a v ha hv n s narrow, ← parameters_eq a v ha hv,
    ← labels_eq a v ha hv n s]
  unfold filteredLabels
  dsimp only
  rw [Parameters.expand_filter]
  simp [parameters, Function.comp_def]

theorem filtered_expand_eq (narrow : a ≤ 63) (bound : n + 2 ≤ 2 ^ 63) :
    let ys := (domains a v).expand xs (filtered a n (slots k s) xs)
    (model a v n).tr {} s = ⟨decoded k s ys, []⟩ := by
  dsimp only
  rw [filtered_rows_eq a v ha hv n s narrow]
  exact expand_eq a v ha hv n s bound

end PaxosNative.Runtime
