module

public import Std.Data.HashMap.Lemmas

/-!
The compiled Lace adapter assigns dense one-based IDs to fingerprints.
A direct array covers small fingerprints, and a hash map handles sparse ones
without allocating an array proportional to the largest key.
-/

@[expose] public section

namespace Veil.ModelChecker.Concrete.Assembly

/-- A nonzero direct entry wins. An empty slot may still have an ID in the
sparse map if the array grew past a previously discovered fingerprint. -/
structure Index where
  direct : Array Nat := #[]
  sparse : Std.HashMap Nat Nat := {}
  size : Nat := 0

namespace Index

@[noinline] def internSparse (t : Index) (k : Nat) : Nat × Index :=
  let fresh := t.size + 1
  let (old, sparse) := t.sparse.getThenInsertIfNew? k fresh
  match old with
  | none => (fresh, ⟨t.direct, sparse, fresh⟩)
  | some i => (i, ⟨t.direct, sparse, t.size⟩)

def grow (a : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut a := a
  for _ in [a.size:k] do a := a.push 0
  return a

/-- Grow the array only for keys below twice the next ID. Check the sparse
map when filling any new slot so it retains the original ID. -/
@[inline] def intern (t : Index) (k : Nat) : Nat × Index :=
  let fresh := t.size + 1
  if h : k < t.direct.size then
    let i := t.direct[k]
    if i != 0 then (i, t)
    else
      let i := if t.sparse.isEmpty then fresh else t.sparse.getD k fresh
      (i, ⟨t.direct.set k i, t.sparse, max i t.size⟩)
  else if k < fresh * 2 then
    let i := if t.sparse.isEmpty then fresh else t.sparse.getD k fresh
    let a := if k == t.direct.size then t.direct else grow t.direct k
    (i, ⟨a.push i, t.sparse, max i t.size⟩)
  else internSparse t k

/-- Out-of-range positions and unfilled slots both yield zero. -/
def slot (a : Array Nat) (k : Nat) := a[k]?.getD 0

private theorem grow_spec (a : Array Nat) (k : Nat) (hk : a.size ≤ k) :
    (grow a k).size = k ∧ ∀ q, slot (grow a k) q = slot a q := by
  simp [grow]
  refine ⟨by omega, ?_⟩
  intro q
  simp only [slot, Array.getElem?_append]
  split
  · rfl
  · next h =>
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt h), List.getElem?_map]
    cases (List.range' a.size (k - a.size))[q - a.size]? <;> rfl

/-- Logical lookup, including sparse hits inside the current array range. -/
def lookup (t : Index) (k : Nat) : Option Nat :=
  let i := slot t.direct k
  if i = 0 then t.sparse[k]? else some i

/-- The function `f` maps each fingerprint to its ID or zero if absent. -/
structure Represents (t : Index) (f : Nat → Nat) : Prop where
  read : ∀ k, t.lookup k = if f k = 0 then none else some (f k)
  le_size : ∀ k, f k ≤ t.size

theorem empty_represents : Represents {} (fun _ => 0) := by
  constructor <;> simp [lookup, slot]

private theorem Represents.valid {t f} (h : Represents t f) {k i : Nat}
    (hi : t.lookup k = some i) : 0 < i ∧ i ≤ t.size := by
  rw [h.read] at hi
  split at hi
  · contradiction
  · have := Option.some.inj hi
    have := h.le_size k
    omega

private def Updated (t : Index) (k : Nat) (r : Nat × Index) : Prop :=
  let i := (t.lookup k).getD (t.size + 1)
  r.1 = i ∧ r.2.size = max i t.size ∧
    ∀ q, r.2.lookup q = if k = q then some i else t.lookup q

private theorem update_sparse {t f} (h : Represents t f) (k : Nat) (hk : slot t.direct k = 0) :
    Updated t k (t.internSparse k) := by
  have eq : t.lookup k = t.sparse[k]? := by simp [lookup, hk]
  simp only [Updated, internSparse, Std.HashMap.getThenInsertIfNew?_fst,
    Std.HashMap.getThenInsertIfNew?_snd, eq]
  cases he : t.sparse[k]? with
  | none =>
    simp only [Option.getD_none, Nat.max_eq_left (Nat.le_succ _), true_and]
    intro q
    simp only [lookup, Std.HashMap.getElem?_insertIfNew, Std.HashMap.mem_iff_isSome_getElem?, he]
    by_cases hq : k = q
    · subst q
      simp [hk]
    · simp [hq]
  | some i =>
    have bound := (h.valid (eq.trans he)).2
    simp only [Option.getD_some, Nat.max_eq_right bound, true_and]
    intro q
    simp only [lookup, Std.HashMap.getElem?_insertIfNew, Std.HashMap.mem_iff_isSome_getElem?, he]
    by_cases hq : k = q
    · subst q
      simp [hk, he]
    · simp [hq]

private theorem update_direct {t f} (h : Represents t f) (k : Nat) (hk : slot t.direct k = 0)
    (a : Array Nat) (i : Nat)
    (hi : i = if t.sparse.isEmpty then t.size + 1 else t.sparse.getD k (t.size + 1))
    (ha : ∀ q, slot a q = if k = q then i else slot t.direct q) :
    Updated t k (i, ⟨a, t.sparse, max i t.size⟩) := by
  have eq : i = (t.lookup k).getD (t.size + 1) := by
    rw [hi]
    simp only [lookup, hk, ite_true, Std.HashMap.getD_eq_getD_getElem?]
    split
    · next he => simp [Std.HashMap.getElem?_of_isEmpty he]
    · rfl
  have pos : i ≠ 0 := by
    rw [eq]
    cases he : t.lookup k with
    | none => simp
    | some n => exact Nat.ne_of_gt (h.valid he).1
  simp only [Updated, ← eq, true_and]
  intro q
  by_cases hq : k = q <;> simp [lookup, ha, hq, pos]

private theorem slot_push (a : Array Nat) (k q v : Nat) (ha : a.size = k) :
    slot (a.push v) q = if k = q then v else slot a q := by
  simp only [slot, Array.getElem?_push, ha, eq_comm (a := q) (b := k)]
  split <;> rfl

private theorem update {t f} (h : Represents t f) (k : Nat) : Updated t k (t.intern k) := by
  unfold intern
  split
  · next hk =>
    have slot_eq : slot t.direct k = t.direct[k] := by
      simp [slot, Array.getElem?_eq_getElem hk]
    by_cases hi : t.direct[k] ≠ 0
    · simp only [bne_iff_ne, ite_eq_left hi]
      have he : t.lookup k = some t.direct[k] := by simp [lookup, slot_eq, hi]
      simp only [Updated, he, Option.getD_some, Nat.max_eq_right (h.valid he).2, true_and]
      intro q
      split
      · subst q
        exact he
      · rfl
    · simp only [bne_iff_ne, ite_eq_right hi]
      have h0 : slot t.direct k = 0 := by simpa [slot_eq] using hi
      apply update_direct h k h0 _ _ rfl
      intro q
      simp only [slot, Array.getElem?_set]
      split <;> rfl
  · next hk =>
    have le := Nat.le_of_not_gt hk
    have h0 : slot t.direct k = 0 := by simp [slot, Array.getElem?_eq_none le]
    by_cases small : k < (t.size + 1) * 2 <;> simp only [small, ite_true]
    · apply update_direct h k h0 _ _ rfl
      intro q
      let a := if k == t.direct.size then t.direct else grow t.direct k
      have spec : a.size = k ∧ slot a q = slot t.direct q := by
        dsimp only [a]
        split
        · next he => simp [eq_of_beq he]
        · exact ⟨(grow_spec _ _ le).1, (grow_spec _ _ le).2 q⟩
      rw [← spec.2]
      exact slot_push a _ _ _ spec.1
    · exact update_sparse h k h0

/-- The returned ID is the original ID on a hit and the next ID on a miss.
Only a miss extends the index, and all other lookups are unchanged. -/
theorem Represents.intern {t f} (h : Represents t f) (k : Nat) :
    let (i, next) := t.intern k
    0 < i ∧
    (i > t.size ↔ f k = 0) ∧
    i = (if f k = 0 then t.size + 1 else f k) ∧
    next.size = (if f k = 0 then t.size + 1 else t.size) ∧
    Represents next (fun q => if k = q then i else f q) := by
  have hs := update h k
  cases he : t.intern k with
  | mk i next =>
    rw [he] at hs
    obtain ⟨hi, hsize, hq⟩ := hs
    change i = _ at hi
    rw [← hi] at hsize hq
    change next.size = max i t.size at hsize
    have result : i = (if f k = 0 then t.size + 1 else f k) := by
      rw [hi, h.read]
      split <;> rfl
    have pos : 0 < i := by split at result <;> omega
    have bound := h.le_size k
    refine ⟨pos, ?_, result, ?_, ?_⟩
    · split at result <;> omega
    · split <;> split at result <;> omega
    · constructor
      · intro q
        rw [show next.lookup q = _ from hq q, h.read]
        by_cases same : k = q <;> simp [same, Nat.ne_of_gt pos]
      · intro q
        rw [hsize]
        split
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (h.le_size q) (Nat.le_max_right _ _)

end Index
end Veil.ModelChecker.Concrete.Assembly
