module

public import Stack
import all Lasso.SCC.LiveStack
import all Kraken.Separation

/-!
The live stack is scanned backwards. Each iteration follows one status
pointer and replaces that word with the dead sentinel. The slot itself
is retained, so witnesses and pending candidates can use the closed SCC.
-/

@[expose] public section

namespace GenericLasso.Interned.Flush
open GenericLace.Native Lasso Std.ExtHashMap GenericLasso.Interned.Stack

/-- A finite sequence of reads and writes. The linked proofs execute every
iteration, with the stop address fixed throughout the call. -/
inductive Sweep (stop : W) : W → Mem 64 → Mem 64 → Prop
  | done {m} : Sweep stop stop m m
  | step {p r old m out} (more : p ≠ stop) (slot : Cell (p - 24) r m)
      (dst : Cell r old m) (next : Sweep stop (p - 24) (write m r (-1)) out) :
      Sweep stop p m out

private theorem prev (base : W) (n : Nat) :
    endAt base (n+1) 24 - 24 = endAt base n 24 := by
  simp only [endAt, BitVec.ofNat_add, BitVec.add_mul]
  change base + (BitVec.ofNat 64 n * 24 + 1 * 24) - 24 = _
  rw [show (1 : W) * 24 = 24 by decide, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem distinct (base : W) (n k : Nat) (lt : k < n) (small : n * 24 < 2 ^ 64) :
    endAt base n 24 ≠ endAt base k 24 := by
  intro eq
  have h := congrArg (fun w : W => (w - base).toNat) eq
  have val (i : Nat) (h : i ≤ n) : (endAt base i 24 - base).toNat = i * 24 := by
    rw [endAt, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    change (i * 24) % 2^64 = i * 24
    exact Nat.mod_eq_of_lt (by omega)
  rw [val n (by omega), val k (by omega)] at h
  omega

variable {σ : Type u} [BEq σ] [Hashable σ]

def region (l : Layout σ) (domain : List σ) (xs : List (σ × Array σ × Array Nat))
    (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ) : Mem 64 → Prop :=
  statusAt l.ptr (status idx dead) domain ⋆ liveAt l l.live xs

private theorem live_prefix (pos : Nat) (live : Array σ) (idx : Std.HashMap σ Nat)
    (dead : Std.HashSet σ) :
    (liveFlush live idx dead pos).1.toList = live.toList.take pos := by
  induction live, idx, dead using liveFlush.induct (pos := pos) with
  | case1 live idx dead gt empty =>
    have := Array.back?_eq_none_iff.mp empty
    subst live
    simp at gt
  | case2 live idx dead gt q hb ih =>
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp hb
    unfold liveFlush
    simp only [gt, ite_true, hb]
    rw [ih, Array.pop_push, Array.toList_push, List.take_append_of_le_length]
    simp only [Array.size_push] at gt
    simpa using Nat.le_of_lt_succ gt
  | case3 live idx dead hn =>
    unfold liveFlush
    simp only [hn, ite_false]
    rw [List.take_of_length_le (by simpa using Nat.le_of_not_gt hn)]

private theorem zip_take {α : Type u} {β : Type v} (xs : List α) (ys : List β) (n : Nat) :
    (xs.take n).zip (ys.take n) = (xs.zip ys).take n := by
  induction n generalizing xs ys with
  | zero => simp
  | succ n ih =>
    cases xs <;> cases ys <;> simp [ih]

omit [BEq σ] [Hashable σ] in
private theorem append (l : Layout σ) (base : W)
    (xs ys : List (σ × Array σ × Array Nat)) :
    liveAt l base (xs ++ ys) =
      liveAt l base xs ⋆ liveAt l (endAt base xs.length 24) ys := by
  induction xs generalizing base with
  | nil => simp [liveAt, endAt, emp_sep]
  | cons a xs ih =>
    rcases a with ⟨x,y,z⟩
    rw [List.cons_append, liveAt, liveAt, ih, List.length_cons, endAt_succ, sep_assoc]

/-- Exactly the active rows retained after a component closes. -/
def remaining (aux : StreettAuxF σ) (pos : Nat) :=
  let out := liveFlush aux.live aux.liveIndex aux.dead pos
  out.1.toList.zip ((aux.liveSuccs.shrink pos).toList.zip (aux.liveOpts.shrink pos).toList)

/-- The live prefix represents the stack returned by Lasso. The caller
recovers the rest as separate storage, including every retained handle. -/
theorem separate (l : Layout σ) (domain : List σ) {aux : StreettAuxF σ} {pos : Nat}
    (bound : pos ≤ aux.live.size) (hs : aux.liveSuccs.size = aux.live.size)
    (ho : aux.liveOpts.size = aux.live.size) (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ) :
    region l domain (rows aux) idx dead =
      region l domain (remaining aux pos) idx dead ⋆
        liveAt l (endAt l.live pos 24) ((rows aux).drop pos) := by
  have eq : remaining aux pos = (rows aux).take pos := by
    simp only [remaining, live_prefix, Array.toList_shrink, zip_take, rows]
  have len : pos ≤ (rows aux).length := by simpa [rows, hs, ho] using bound
  have split := append l l.live ((rows aux).take pos) ((rows aux).drop pos)
  rw [List.take_append_drop, List.length_take_of_le len] at split
  rw [eq, region, split, region, sep_assoc]

variable [LawfulBEq σ] [LawfulHashable σ]

private theorem sweep {l : Layout σ} {domain : List σ} (nd : domain.Nodup) (pos : Nat)
    (live : Array σ) (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ)
    (xs : List (σ × Array σ × Array Nat)) (align : xs.map Prod.fst = live.toList)
    (covers : live.toList ⊆ domain) (bound : pos ≤ live.size)
    (small : live.size * 24 < 2 ^ 64) (R : Mem 64 → Prop) (m : Mem 64)
    (h : (region l domain xs idx dead ⋆ R) m) :
    let out := liveFlush live idx dead pos
    ∃ m', Sweep (endAt l.live pos 24) (endAt l.live live.size 24) m m' ∧
      (region l domain xs out.2.1 out.2.2 ⋆ R) m' := by
  induction live, idx, dead using liveFlush.induct (pos := pos) generalizing xs R m with
  | case1 live idx dead gt empty =>
    have := Array.back?_eq_none_iff.mp empty
    subst live
    simp at gt
  | case3 live idx dead hn =>
    unfold liveFlush
    simp only [hn, ite_false]
    rw [show live.size = pos by omega]
    exact ⟨_, .done, h⟩
  | case2 live idx dead gt q hb ih =>
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp hb
    simp only [Array.toList_push] at align covers
    have split : ∃ rest row, xs = rest ++ [row] := by
      have ne : xs ≠ [] := by intro nil; simp [nil] at align
      exact ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    obtain ⟨rest, ⟨x, succ, opt⟩, rfl⟩ := split
    rw [List.map_append, List.map_singleton] at align
    obtain ⟨aligned, tail⟩ := List.append_inj' align rfl
    simp only [List.singleton_inj] at tail
    subst x
    have len : rest.length = ys.size := by simpa using congrArg List.length aligned
    have hq : q ∈ domain := covers (by simp)
    have same : ∀ x, q ≠ x → status (idx.erase q) (dead.insert q) x = status idx dead x := by
      intro x ne
      simp [status, Std.HashMap.getElem?_erase, Std.HashSet.contains_insert, ne]
    obtain ⟨F, before, after⟩ := focus nd hq l.ptr same
    have marked : status (idx.erase q) (dead.insert q) q = -1 := by simp [status]
    rw [region, before, live_push, len] at h
    simp only [sep_assoc] at h
    have next : (region l domain rest (idx.erase q) (dead.insert q) ⋆
        (rowAt l (endAt l.live ys.size 24) q succ opt ⋆ R))
        (write m (l.ptr q) (-1)) := by
      rw [region, after, marked]
      simp only [sep_assoc]
      exact Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _
    rw [Array.pop_push] at ih
    simp only [Array.size_push] at gt small
    obtain ⟨m', run, post⟩ := ih rest aligned (fun _ hx => covers (List.mem_append_left _ hx))
      (by omega) (by omega) _ _ next
    unfold liveFlush
    simp only [Array.size_push, gt, ite_true, hb, Array.pop_push]
    refine ⟨m', .step (distinct _ _ _ gt small) ?_ ⟨_, h⟩ ?_, ?_⟩
    · rw [prev]
      rw [sep_comm_l _ (rowAt _ _ _ _ _), sep_comm_l _ (rowAt _ _ _ _ _),
        sep_comm_l _ (rowAt _ _ _ _ _)] at h
      exact rowAt.read h
    · rwa [prev]
    · rw [region, live_push, len]
      simpa only [region, sep_assoc] using post

/-- The suffix above the new end remains readable with its original payload.
Only the status words change. -/
theorem access {l : Layout σ} {domain : List σ} {aux : StreettAuxF σ} {pos : Nat}
    (nd : domain.Nodup) (covers : aux.live.toList ⊆ domain) (bound : pos ≤ aux.live.size)
    (small : aux.live.size * 24 < 2 ^ 64)
    (hs : aux.liveSuccs.size = aux.live.size) (ho : aux.liveOpts.size = aux.live.size)
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region l domain (rows aux) aux.liveIndex aux.dead ⋆ R) m) :
    let out := liveFlush aux.live aux.liveIndex aux.dead pos
    ∃ m', Sweep (endAt l.live pos 24) (endAt l.live aux.live.size 24) m m' ∧
      (region l domain (rows aux) out.2.1 out.2.2 ⋆ R) m' :=
  sweep nd pos _ _ _ _ (List.map_fst_zip (by simp [hs, ho])) covers bound small R m h

end GenericLasso.Interned.Flush
