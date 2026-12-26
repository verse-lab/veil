module

public import Close
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Internal.WF
import all Std.Data.HashSet.Basic
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Raw

@[expose] public section

namespace GenericLasso.Interned.Capture
open GenericLace.Native Lasso Std Std.DHashMap.Internal Std.Internal

variable {σ : Type u} [BEq σ] [Hashable σ]

def width (n : Nat) := (n * 4 / 3).nextPowerOfTwo

def stamp (q : σ) : W := (scrambleHash (hash q)).toBitVec

inductive Scatter (mask : W) : List (List σ) → List σ → List (List σ) → Prop
  | done {bs} : Scatter mask bs [] bs
  | step {l b r q xs bs} (idx : (stamp q &&& mask).toNat = l.length)
      (rest : Scatter mask (l ++ (q :: b) :: r) xs bs) :
      Scatter mask (l ++ b :: r) (q :: xs) bs

private def bins (s : HashSet σ) : List (List σ) :=
  s.inner.inner.inner.buckets.toList.map (fun b => b.toList.map (·.1))

private theorem order (s : HashSet σ) : (bins s).flatten = s.toList := by
  change _ = s.inner.inner.inner.keys
  rw [Raw.keys_eq_keys_toListModel, List.keys_eq_map, toListModel, List.map_flatMap]
  rfl


private theorem update (s : HashSet σ) (q : σ) (fresh : q ∉ s)
    (room : (s.size+1)*4/3 ≤ (bins s).length) :
    let a := s.inner.inner.inner.buckets
    let i := (mkIdx a.size s.inner.inner.wf.size_buckets_pos (hash q)).val.toNat
    bins (s.insert q) = (bins s).set i (q :: (bins s)[i]'(by
      simp only [bins, List.length_map, Array.length_toList]
      exact (mkIdx _ s.inner.inner.wf.size_buckets_pos (hash q)).property)) := by
  have miss := HashSet.contains_eq_false_iff_not_mem.mpr fresh
  change Raw₀.contains ⟨s.inner.inner.inner, s.inner.inner.wf.size_buckets_pos⟩ q = false at miss
  simp only [Raw₀.contains, Array.ugetElem_eq_getElem] at miss
  simp only [bins, List.length_map, Array.length_toList] at room
  change (s.inner.inner.inner.size + 1) * 4 / 3 ≤ _ at room
  simp only [bins, HashSet.insert, HashMap.insertIfNew, DHashMap.insertIfNew, Raw₀.insertIfNew,
    miss, Bool.false_eq_true, ite_false, Raw₀.expandIfNecessary, numBucketsForCapacity,
    Array.uset_eq_set, Array.size_set, room, ite_true, Array.toList_set, Array.ugetElem_eq_getElem, List.map_set, List.getElem_map, Array.getElem_toList, AssocList.toList_cons, List.map_cons]

omit [BEq σ] in
private theorem index (q : σ) (n : Nat) (pos : 0 < n) (fit : n < USize.size) :
    (stamp q &&& .ofNat 64 (n-1)).toNat = (mkIdx n pos (hash q)).val.toNat := by
  have fit64 := Nat.lt_of_lt_of_le fit USize.size_le
  have one : (1 : USize) ≤ .ofNat n := by
    simp [USize.le_iff_toNat_le, USize.toNat_ofNat_of_lt' fit]
    exact pos
  simp only [stamp, BitVec.toNat_and, UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n-1 < 2^64 by omega), mkIdx, USize.toNat_and,
    USize.toNat_sub_of_le _ _ one, USize.toNat_ofNat_of_lt' fit,
    USize.toNat_one, UInt64.toNat_toUSize, ← Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.and_assoc, Nat.and_comm (2 ^ _ - 1), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show n-1 < USize.size by omega)]

variable [LawfulBEq σ]

private theorem insertAll (s : HashSet σ) (xs : List σ) (nd : xs.Nodup)
    (fresh : ∀ q ∈ xs, q ∉ s)
    (room : (s.size + xs.length) * 4 / 3 ≤ (bins s).length)
    (fit : (bins s).length < USize.size) :
    Scatter (.ofNat 64 ((bins s).length-1)) (bins s) xs
      (bins (xs.foldl (·.insert ·) s)) := by
  induction xs generalizing s with
  | nil => exact .done
  | cons q qs ih =>
    have miss := fresh q List.mem_cons_self
    obtain ⟨outside, nd⟩ := List.nodup_cons.mp nd
    rw [List.length_cons] at room
    have eq := update s q miss (by omega)
    dsimp only at eq
    have same : (bins (s.insert q)).length = (bins s).length := by
      rw [eq, List.length_set]
    have rest := ih (s.insert q) nd (fun x hx => by
      have ne : x ≠ q := by rintro rfl; exact outside hx
      simp [Ne.symm ne, fresh x (List.mem_cons_of_mem q hx)])
      (by rw [HashSet.size_insert, ite_eq_right miss, same]; omega) (by rwa [same])
    let i := (mkIdx _ s.inner.inner.wf.size_buckets_pos (hash q)).val.toNat
    have top : i < (bins s).length := by
      simp only [bins, List.length_map, Array.length_toList]
      exact (mkIdx _ s.inner.inner.wf.size_buckets_pos (hash q)).property
    let l := (bins s).take i
    let r := (bins s).drop (i+1)
    have old : (bins s) = l ++ (bins s)[i] :: r := by
      simp only [l, r, List.getElem_cons_drop top, List.take_append_drop]
    have new : bins (s.insert q) = l ++ (q :: (bins s)[i]) :: r := by
      rw [eq, List.set_eq_take_append_cons_drop, ite_eq_left top]
    have key : (stamp q &&& .ofNat 64 ((bins s).length-1)).toNat = l.length := by
      unfold l
      rw [List.length_take_of_le (Nat.le_of_lt top)]
      simp only [bins, List.length_map, Array.length_toList] at fit ⊢
      exact index q _ s.inner.inner.wf.size_buckets_pos fit
    rw [same, new] at rest
    exact (congrArg (fun start => Scatter (.ofNat 64 ((bins s).length-1)) start (q :: qs) _) old).mpr (Scatter.step key rest)

/-- Insertion needs no growth for a component of distinct vertices. The
resulting bucket chains, read in order, are the precise candidate roots. -/
theorem rootOrder (a : Array σ) (lo : Nat)
    (nd : (a.extract lo a.size).toList.Nodup)
    (fit : width (a.size-lo) < USize.size) :
    let n := width (a.size-lo)
    ∃ bs, Scatter (.ofNat 64 (n-1)) (List.replicate n []) (a.extract lo a.size).toList bs ∧
      bs.flatten = (sccSetOf a lo).toList := by
  intro n
  let s : HashSet σ := HashSet.emptyWithCapacity (a.size-lo)
  have empty : bins s = List.replicate n [] := by
    change (Array.replicate n (AssocList.nil : AssocList σ (fun _ => Unit))).toList.map
      (fun b => b.toList.map (·.1)) = _
    rw [Array.toList_replicate, List.map_replicate]
    rfl
  have work := insertAll s _ nd (by simp [s])
    (by simp [empty, s, n, width])
    (by simpa [empty, n] using fit)
  rw [empty, List.length_replicate, Array.foldl_toList] at work
  exact ⟨_, work, order (sccSetOf a lo)⟩

end GenericLasso.Interned.Capture
