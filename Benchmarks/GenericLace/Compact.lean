module

public import Bitmap

@[expose] public section

namespace GenericLace.Bitmap

/-- A successful run, after checking that its multiplicity is positive. -/
structure Run where
  key : Key
  copies : Nat
  positive : 0 < copies

def compact (parent : Key) (runs : List Run) : List Key :=
  runs.filterMap fun r => if r.key = parent then none else some r.key

def record (acc : Words × List Key) (k : Key) : Words × List Key :=
  (insert acc.1 k, if test acc.1 k then acc.2 else acc.2 ++ [k])

private theorem record_seen (acc : Words × List Key) (k : Key) (h : contains acc.1 k) :
    record acc k = acc := by
  have hit := (discover acc.1 k (Nat.lt_succ_self _)).2.2.1.mpr h
  simp [record, hit, duplicate _ _ hit]

private theorem record_contains (acc : Words × List Key) (k q : Key) :
    contains (record acc k).1 q ↔ contains acc.1 q ∨ q = k :=
  (discover acc.1 k (Nat.lt_succ_self _)).2.2.2 q

private theorem repeat_seen (acc : Words × List Key) (k : Key) (n : Nat)
    (h : contains acc.1 k) : (List.replicate n k).foldl record acc = acc := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, record_seen _ _ h, ih]

/-- A worker may emit one key per non-self run. Committing these keys
preserves both the exact bitmap and the ordered FIFO suffix, even if a key
also occurs in other runs or earlier rows. -/
theorem compact_eq (parent : Key) (runs : List Run) (acc : Words × List Key)
    (seen : contains acc.1 parent) :
    (compact parent runs).foldl record acc =
      (runs.flatMap fun r => List.replicate r.copies r.key).foldl record acc := by
  induction runs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k, _ | n, h⟩ := r
    · contradiction
    have hit := (record_contains acc k k).mpr (Or.inr rfl)
    simp only [compact, List.filterMap_cons, List.flatMap_cons, List.foldl_append,
      List.replicate_succ, List.foldl_cons, repeat_seen _ _ _ hit]
    by_cases e : k = parent
    · subst k
      simpa [compact, record_seen acc parent seen] using ih acc seen
    · simpa [compact, e] using ih (record acc k) ((record_contains acc k parent).mpr (.inl seen))

end GenericLace.Bitmap
