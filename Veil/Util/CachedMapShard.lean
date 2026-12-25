module

public import Veil.Util.ShardedMapUInt

@[expose] public section

/-!
A direct-mapped cache for the repeated positive membership tests in parallel Lace.
The HAMT owns the log. Cache entries are full keys already present in the log.
In particular, two different keys with the same slot cannot hide a new state.
-/

/-- Use the existing `MapShard` instance for `Std.HashMap` as a parallel seen set.
The `seenSet` option requires the value type to be the last argument. -/
abbrev HashMapShard (α : Type u) [BEq α] [Hashable α] (β : Type v) := Std.HashMap α β

/-- A HAMT log with a direct-mapped cache of previously inserted keys. -/
structure CachedMapShard (α : Type u) [BEq α] [Hashable α] (β : Type v) where
  log : HAMTMapShard α β
  keys : Array α
  sound : ∀ k ∈ keys, k ∈ log

namespace CachedMapShard

variable {α : Type u} {β : Type v} [BEq α] [Hashable α] [LawfulBEq α]

instance : Membership α (CachedMapShard α β) := ⟨fun s k => k ∈ s.log⟩

/-- Use the high bits of a multiplicative hash. The parallel search has already used
the low bits of the original hash to choose the shard. -/
@[inline] def index (h : UInt64) : Nat := ((h * 0x9e3779b97f4a7c15) >>> 48).toNat

/-- Keep the hot lookup borrowed, as in `HAMTShard.contains`. -/
@[noinline] def contains (s : CachedMapShard α β) (k : α) : Bool :=
  let i := index (hash k)
  if hi : i < s.keys.size then s.keys[i] == k || KeyShard.contains s.log k
  else KeyShard.contains s.log k

theorem contains_iff {s : CachedMapShard α β} {k : α} : contains s k = true ↔ k ∈ s.log := by
  unfold contains
  dsimp only
  split
  · rename_i h
    rw [Bool.or_eq_true, beq_iff_eq, KeyShard.contains_iff_mem]
    exact or_iff_right_of_imp fun e => e ▸ s.sound _ (Array.getElem_mem h)
  · exact KeyShard.contains_iff_mem

/-- Start caching only once a shard has enough entries. Fill unused slots with
the triggering key, so that no sentinel value or boxed option is needed. -/
def insert (s : CachedMapShard α β) (k : α) (v : β) : CachedMapShard α β :=
  let i := index (hash k)
  let keys := if h : i < s.keys.size then s.keys.set i k h
    else if KeyShard.size (α := α) s.log == 1024 then Array.replicate 65536 k
    else s.keys
  ⟨MapShard.insert s.log k v, keys, by
    intro q hq
    rw [MapShard.mem_insert, beq_iff_eq]
    dsimp only [keys] at hq
    split at hq
    · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hq
      rw [Array.getElem_set]
      split
      · exact .inl rfl
      · exact .inr (s.sound _ (Array.getElem_mem _))
    · split at hq
      · exact .inl (Array.mem_replicate.mp hq).2.symm
      · exact .inr (s.sound _ hq)⟩

instance : MapShard α β (CachedMapShard α β) where
  empty := ⟨KeyShard.empty α, #[], by simp⟩
  contains := contains
  size s := KeyShard.size (α := α) s.log
  toList s := KeyShard.toList s.log
  insert := insert
  get? s k := MapShard.get? s.log k
  not_mem_empty := KeyShard.not_mem_empty (S := HAMTMapShard α β)
  contains_iff_mem := contains_iff
  mem_toList := KeyShard.mem_toList (S := HAMTMapShard α β)
  nodup_toList := KeyShard.nodup_toList (S := HAMTMapShard α β)
  length_toList := KeyShard.length_toList (S := HAMTMapShard α β)
  mem_iff_isSome_get? := MapShard.mem_iff_isSome_get? (S := HAMTMapShard α β)
  get?_empty := MapShard.get?_empty (S := HAMTMapShard α β)
  get?_insert := MapShard.get?_insert (S := HAMTMapShard α β)

end CachedMapShard
