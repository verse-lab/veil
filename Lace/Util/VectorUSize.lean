module

public import Std
public import Lace.Util.List

@[expose] public section

/-! # Vectors with USize indices

The parallel search uses these vectors to bucket work by shard and combine shards in parallel. -/

namespace ShardedSetUInt

variable {α : Type u} [Hashable α]

/-- Compute the shard index for a given key. -/
@[inline, specialize]
def shardIdxOfUSize (numShards : USize) (k : α) : USize :=
  (hash k).toUSize % numShards

theorem shardIdxOfUSize_lt {numShards : USize} (k : α) (h_pos : 0 < numShards) :
  shardIdxOfUSize numShards k < numShards := Nat.mod_lt _ h_pos

end ShardedSetUInt

/-- A positive `USize`, such as a number of shards. At run time, it is just the `USize`. -/
abbrev PosUSize := { n : USize // 0 < n }

/-! ## Vector using UInt-based operations -/

/-- Similar to `Vector`, but with `USize` indices and size. -/
abbrev VectorUSize (α : Type u) (n : USize) := { arr : Array α // arr.size = n.toNat }

namespace VectorUSize

theorem usize_eq (v : VectorUSize α n) : v.val.usize = n := by
  rcases v with ⟨arr, h_size⟩
  simp only [Array.usize, h_size, Nat.toUSize_eq, USize.ofNat_toNat]

@[inline]
def replicateUSize (n : USize) (x : α) : VectorUSize α n :=
  ⟨Array.replicate n.toNat x, by simp⟩

@[inline]
def uget (v : VectorUSize α n) (i : USize) (h_lt : i < n) : α :=
  v.val.uget i (v.property.symm ▸ h_lt)

@[inline]
def uset (v : VectorUSize α n) (i : USize) (x : α) (h_lt : i < n) : VectorUSize α n :=
  ⟨v.val.uset i x (v.property.symm ▸ h_lt), Eq.trans (Array.size_uset (v.property.symm ▸ h_lt)) v.property⟩

-- NOTE: If not using `umodifyUnsafe`, in-place modification would be very
-- difficult to achieve
/-- Modify the element at index `i` by applying `f` to it, returning a new vector.
This is implemented in the way as `Array.modifyMUnsafe` to allow for in-place
modification when possible. -/
@[inline]
unsafe def umodifyUnsafe (v : VectorUSize α n) (i : USize) (f : α → α) (h_lt : i < n) : VectorUSize α n :=
  let y                := v.uget i h_lt
  -- Replace a[i] by `box(0)`.  This ensures that `v` remains unshared if possible.
  -- Note: we assume that arrays have a uniform representation irrespective
  -- of the element type, and that it is valid to store `box(0)` in any array.
  let v'               := v.uset i (unsafeCast ()) h_lt
  let y := f y
  v'.uset i y h_lt

@[implemented_by umodifyUnsafe]
def umodify (v : VectorUSize α n) (i : USize) (f : α → α) (h_lt : i < n) : VectorUSize α n :=
  let y := v.uget i h_lt
  v.uset i (f y) h_lt

open ShardedSetUInt

@[inline, specialize]
def ugetViaHash [Hashable β] (v : VectorUSize α n) (x : β) (h_pos : 0 < n) : α :=
  let idx := shardIdxOfUSize n x
  v.uget idx (shardIdxOfUSize_lt x h_pos)

@[inline, specialize]
def umodifyViaHash [Hashable β] (v : VectorUSize α n) (x : β) (f : α → α) (h_pos : 0 < n) : VectorUSize α n :=
  let idx := shardIdxOfUSize n x
  v.umodify idx f (shardIdxOfUSize_lt x h_pos)

@[inline]
def map (f : α → β) (v : VectorUSize α n) : VectorUSize β n :=
  ⟨v.val.map f, by simp [v.property]⟩

/-- Combine each element with the element of `w` at the same index, each pair in a task of its own.
It takes the arrays of `v` and `w` (`Array.toList`), so that each element is unshared and `f` can
update it in place. -/
@[specialize]
def zipPar (v : VectorUSize α n) (w : VectorUSize β n) (f : α → β → γ) : VectorUSize γ n :=
  let tasks := (v.val.toList.zip w.val.toList).map fun (a, b) => Task.spawn fun () => f a b
  ⟨(tasks.map Task.get).toArray, by simp [tasks, v.property, w.property]⟩

theorem uget_map {f : α → β} {v : VectorUSize α n} {i : USize} {h : i < n} :
    (v.map f).uget i h = f (v.uget i h) := by
  simp [map, uget, Array.uget]

theorem uget_zipPar {w : VectorUSize β n} {f : α → β → γ} {v : VectorUSize α n} {i : USize} {h : i < n} :
    (v.zipPar w f).uget i h = f (v.uget i h) (w.uget i h) := by
  simp [zipPar, uget, Array.uget, Task.spawn]

theorem ext_uget {v w : VectorUSize α n} (h : ∀ (i : USize) (hi : i < n), v.uget i hi = w.uget i hi) :
    v = w := by
  apply Subtype.ext ; apply Array.ext (by rw [v.property, w.property])
  intro j hj _
  have hj_ns : j < n.toNat := by simpa [v.property] using hj
  exact h (USize.ofNatLT j (Nat.lt_trans hj_ns n.toNat_lt_size)) hj_ns

theorem uget_replicateUSize {x : α} {i : USize} {h : i < n} :
    (replicateUSize n x).uget i h = x := by
  simp [replicateUSize, uget, Array.uget]

theorem uget_umodifyViaHash [Hashable β] {v : VectorUSize α n} {x : β} {f : α → α} {h_pos : 0 < n}
    {i : USize} {h : i < n} :
    (v.umodifyViaHash x f h_pos).uget i h =
      if shardIdxOfUSize n x = i then f (v.uget i h) else v.uget i h := by
  simp only [umodifyViaHash, umodify, uset, uget, Array.uget, Array.uset, Array.getElem_set]
  split <;> split <;> grind [USize.toNat_inj]

theorem mem_toList_iff {v : VectorUSize α n} {x : α} :
    x ∈ v.val.toList ↔ ∃ (i : USize) (h : i < n), v.uget i h = x := by
  constructor
  · intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    have hi_ns : i < n.toNat := by simpa [v.property] using hi
    exact ⟨USize.ofNatLT i (Nat.lt_trans hi_ns n.toNat_lt_size), hi_ns, rfl⟩
  · rintro ⟨i, h, rfl⟩
    simp only [uget, Array.uget]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem ..)

/-- The keys of all shards are pairwise distinct, when each shard holds keys of its own index
only and has no duplicate keys itself. -/
theorem nodup_flatMap_of_shards [Hashable β] {v : VectorUSize α n} (keys : α → List β)
    (hsh : ∀ (i : USize) (h : i < n), ∀ k ∈ keys (v.uget i h), shardIdxOfUSize n k = i)
    (hnd : ∀ (i : USize) (h : i < n), (keys (v.uget i h)).Nodup) :
    (v.val.toList.flatMap keys).Nodup := by
  have hsh_nat (i : Nat) (hi : i < v.val.size) (k : β) (hk : k ∈ keys v.val[i]) :
      (shardIdxOfUSize n k).toNat = i := by
    have hi_ns : i < n.toNat := by simpa [v.property] using hi
    exact congrArg USize.toNat (hsh (USize.ofNatLT i (Nat.lt_trans hi_ns n.toNat_lt_size)) hi_ns k hk)
  rw [Veil.List.nodup_flatMap] ; constructor
  · intro l hl ; obtain ⟨i, h, rfl⟩ := mem_toList_iff.mp hl ; exact hnd i h
  · rw [List.pairwise_iff_getElem] ; intros i j hi hj hne
    intro k hx hy
    simp only [Array.getElem_toList] at hx hy
    simp at hi hj
    have h1 := hsh_nat i hi k hx
    have h2 := hsh_nat j hj k hy
    omega

variable {α : Type u} {β : Type v} {n : USize}

@[inline, specialize]
def usetViaHash [Hashable β] (v : VectorUSize α n) (x : β) (y : α) (h_pos : 0 < n) : VectorUSize α n :=
  let idx := shardIdxOfUSize n x
  v.uset idx y (shardIdxOfUSize_lt x h_pos)

/-- `buckets` with each element of `l` put in front of the bucket of its key's shard. -/
@[specialize]
def distributeInto [Hashable β] (key : α → β) (h_pos : 0 < n) (buckets : VectorUSize (List α) n)
    (l : List α) : VectorUSize (List α) n :=
  l.foldl (init := buckets) fun buckets x => buckets.umodifyViaHash (key x) (x :: ·) h_pos

theorem mem_uget_distributeInto [Hashable β] {key : α → β} {h_pos : 0 < n}
    {buckets : VectorUSize (List α) n} {l : List α} {i : USize} {h : i < n} {x : α} :
    x ∈ (distributeInto key h_pos buckets l).uget i h ↔
      x ∈ buckets.uget i h ∨ (x ∈ l ∧ shardIdxOfUSize n (key x) = i) := by
  induction l generalizing buckets with
  | nil => simp [distributeInto]
  | cons y l ih =>
    simp only [distributeInto, List.foldl_cons] at ih ⊢
    rw [ih, uget_umodifyViaHash]
    split <;> grind

end VectorUSize
