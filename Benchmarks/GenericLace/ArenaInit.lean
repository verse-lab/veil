module

public import Seeds
import all Kraken.Separation

/-!
The FIFO and visited table have legal initial memories. Use one concrete
placement for the existence proof only. The search proof permits other
addresses as long as all of its separation requirements hold.
-/

@[expose] public section

namespace GenericLace.Native
open Std.ExtHashMap

local notation "W" => BitVec 64

/-- A witness for a memory assertion whose bytes all satisfy the given
address constraint. -/
private def Fits (R : Mem 64 → Prop) (region : Nat → Prop) : Prop :=
  ∃ m, R m ∧ ∀ p ∈ m, region p.toNat

private theorem word_bound {addr v p : W} {m : Mem 64} (h : wordAt addr v m)
    (room : addr.toNat + 8 ≤ 2^64) (hp : p ∈ m) :
    addr.toNat ≤ p.toNat ∧ p.toNat < addr.toNat + 8 := by
  subst m
  rw [mem_At_iff, Int.toBytes_length] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem Fits.word {P Q : Nat → Prop} {R : Mem 64 → Prop} {addr v : W}
    (h : Fits R P) (room : addr.toNat + 8 ≤ 2^64)
    (fresh : ∀ i, addr.toNat ≤ i → i < addr.toNat + 8 → ¬P i)
    (add : ∀ i, addr.toNat ≤ i → i < addr.toNat + 8 → Q i)
    (old : ∀ i, P i → Q i) :
    Fits (wordAt addr v ⋆ R) Q := by
  obtain ⟨m, hm, prev⟩ := h
  let w := (Int.toBytes 8 v.toInt).At addr
  have hw : wordAt addr v w := rfl
  refine ⟨w.union m, ⟨w, m, rfl, ?_, hw, hm⟩, ?_⟩
  · rw [eq_empty_iff_forall_not_mem]
    intro p hp
    obtain ⟨hw', hm'⟩ := mem_inter_iff.mp hp
    obtain ⟨lo, hi⟩ := word_bound hw room hw'
    exact fresh _ lo hi (prev _ hm')
  · intro p hp
    rcases mem_union_iff.mp hp with hp | hp
    · obtain ⟨lo, hi⟩ := word_bound hw room hp
      exact add _ lo hi
    · exact old _ (prev _ hp)

private def tableRegion (keys : List W) (p : Nat) : Prop :=
  p < 0x20000 ∨ ∃ k ∈ keys, 0x20000 + k.toNat ≤ p ∧ p < 0x20000 + k.toNat + 8

private theorem Fits.table {R : Mem 64 → Prop} (h : Fits R (· < 0x20000))
    {keys : List W} (nd : keys.Nodup)
    (bounds : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40) :
    Fits (visitedAt 0x20000 [] keys ⋆ R) (tableRegion keys) := by
  induction keys with
  | nil =>
    rw [visitedAt, emp_sep]
    obtain ⟨m, hm, prev⟩ := h
    exact ⟨m, hm, fun p hp => .inl (prev p hp)⟩
  | cons k ks ih =>
    obtain ⟨ne, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨align, size⟩ := bounds k (.head _)
    have addr : ((0x20000 : W) + k).toNat = 0x20000 + k.toNat := by
      rw [BitVec.toNat_add]
      change (0x20000 + k.toNat) % 2^64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [visitedAt, sep_assoc]
    refine (ih nd (fun p hp => bounds p (.tail _ hp))).word (by omega) ?_ ?_ ?_
    · rintro p lo hi (small | ⟨j, hj, lj, uj⟩)
      · omega
      obtain ⟨aj, _⟩ := bounds j (.tail _ hj)
      have diff : j.toNat ≠ k.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq ▸ hj)
      omega
    · intro p lo hi
      exact .inr ⟨k, .head _, by omega, by omega⟩
    · rintro p (small | ⟨j, hj, lj, uj⟩)
      · exact .inl small
      · exact .inr ⟨j, .tail _ hj, lj, uj⟩

/-- Allocate a contiguous array above the current region. -/
private theorem Fits.words {R : Mem 64 → Prop} {P : Nat → Prop} (h : Fits R P)
    (head : W) (xs : List W) (low : ∀ i, P i → i < head.toNat)
    (room : head.toNat + 8 * xs.length < 2^64) :
    Fits (wordsAt head xs ⋆ R) (fun i => P i ∨ head.toNat ≤ i ∧ i < head.toNat + 8 * xs.length) := by
  induction xs generalizing head with
  | nil =>
    rw [wordsAt, emp_sep]
    obtain ⟨m, hm, prev⟩ := h
    exact ⟨m, hm, fun p hp => .inl (prev p hp)⟩
  | cons x xs ih =>
    rw [List.length_cons] at room ⊢
    have addr : (head + 8).toNat = head.toNat + 8 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change head.toNat + 8 < 2^64; omega)
    rw [wordsAt, sep_assoc]
    refine (ih (head + 8) (fun i hi => by have := low i hi; omega) (by omega)).word
      (by omega) ?_ ?_ ?_
    · rintro i lo hi (l | u)
      · exact (by have := low i l; omega)
      · omega
    · exact fun _ lo _ => .inr ⟨lo, by omega⟩
    · exact fun _ h => h.imp_right fun _ => by omega

/-- Allocate the zeroed prefix, extending downwards from the initial head. -/
private theorem Fits.prefix {R : Mem 64 → Prop} {P : Nat → Prop} (h : Fits R P)
    (head : W) (n : Nat) (low : ∀ i, P i → i + 8 * n < head.toNat)
    (room : 8 * n ≤ head.toNat) :
    Fits (prefixAt head n ⋆ R) (· < head.toNat) := by
  induction n generalizing head with
  | zero =>
    rw [prefixAt, emp_sep]
    obtain ⟨m, hm, prev⟩ := h
    exact ⟨m, hm, fun p hp => by simpa using low _ (prev p hp)⟩
  | succ n ih =>
    have addr : (head - 8).toNat = head.toNat - 8 := by
      exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 8 ≤ head.toNat; omega)
    rw [prefixAt, sep_assoc]
    refine (ih (head - 8) (fun i hi => by have := low i hi; omega) (by omega)).word
      (by have := head.isLt; omega) ?_ ?_ ?_
    · exact fun _ _ _ _ => by omega
    · exact fun _ _ _ => by omega
    · exact fun _ _ => by omega

variable {keys : List W} (nd : keys.Nodup) (size : keys.length < 2^40)
  (bounds : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40)
  (roots : List W) (small : roots.length < 2^40)

include nd size bounds small

private theorem inputs_exist {R : Mem 64 → Prop} (h : Fits R (· < 0x20000)) :
    ∃ m, InputsMem 0x20000 (2^45) (2^42) keys roots R m := by
  have low : ∀ i, tableRegion keys i → i < (2^42 : W).toNat := by
    change ∀ i, tableRegion keys i → i < 2^42
    rintro i (l | ⟨j, hj, _, hi⟩)
    · omega
    · have := (bounds j hj).2
      omega
  have input := (h.table nd bounds).words (2^42) roots low
    (by change 2^42 + 8 * roots.length < 2^64; omega)
  have spare := input.prefix (2^45) roots.length (by
    rintro i (l | u)
    · have := low i l
      change i < 2^42 at this
      change i + 8 * roots.length < 2^45
      omega
    · change 2^42 ≤ i ∧ i < 2^42 + 8 * roots.length at u
      change i + 8 * roots.length < 2^45
      omega)
    (by change 8 * roots.length ≤ 2^45; omega)
  obtain ⟨m, hm, _⟩ := spare.words (2^45) (List.replicate keys.length 0) (fun _ a => a)
    (by rw [List.length_replicate]; change 2^45 + 8 * keys.length < 2^64; omega)
  refine ⟨m, ?_⟩
  rw [InputsMem.eq]
  rw [sep_comm_l _ (visitedAt _ _ _), sep_comm_l _ (visitedAt _ _ _),
      sep_comm_l _ (visitedAt _ _ _), sep_comm_l _ (prefixAt _ _)] at hm
  exact hm

theorem InputsMem.exists_empty :
    ∃ m, InputsMem 0x20000 (2^45) (2^42) keys roots emp m :=
  inputs_exist nd size bounds roots small ⟨∅, rfl, fun _ hp => False.elim (not_mem_empty hp)⟩

theorem InputsMem.exists_return (ra : Int64) :
    ∃ m, InputsMem 0x20000 (2^45) (2^42) keys roots (wordAt 0x10008 ra.toBitVec) m := by
  apply inputs_exist nd size bounds roots small
  refine ⟨_, rfl, ?_⟩
  intro p hp
  have bound := word_bound (addr := 0x10008) (v := ra.toBitVec) rfl (by decide) hp
  change 0x10008 ≤ p.toNat ∧ p.toNat < 0x10008 + 8 at bound
  omega

end GenericLace.Native
