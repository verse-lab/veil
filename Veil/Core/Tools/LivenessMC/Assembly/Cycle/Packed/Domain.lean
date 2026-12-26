module

public import Rows

/-! Storage and closure obligations, discharged once for all plug-ins.
The key list exists only in the proof. Runtime setup uses the byte bound
and the roots, and allocates pages on first access. -/

@[expose] public section

namespace GenericLasso.Packed
open GenericLace.Native

def capacity : Nat := 2^31

/-- The active vertex comes from a legal encoding. Overapproximate both
the saved vertex and the mark bits, so no reachability computation is needed. -/
def Legal (good : Vertex → Prop) (k : W) : Prop :=
  ∃ x z m, good x ∧ k = word x z m

noncomputable def offsets (good : Vertex → Prop) : List W := by
  classical
  exact ((List.range (2^28)).map fun i => BitVec.ofNat 64 (8*i)).filter
    (fun k => decide (Legal good k))

/-- Keep the proof-only domain opaque. In particular unifying two budgets
must never normalize a list containing hundreds of millions of offsets. -/
noncomputable opaque domain (good : Vertex → Prop) :
    { xs : List W // xs = offsets good } := ⟨_, rfl⟩

noncomputable def keys (good : Vertex → Prop) : List W := (domain good).val

private theorem keys_eq (good : Vertex → Prop) : keys good = offsets good :=
  (domain good).property

variable {good : Vertex → Prop} {next : Adj} {k : W}

theorem mem_keys : k ∈ keys good ↔ Legal good k := by
  classical
  rw [keys_eq, offsets, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨x, z, m, _, rfl⟩
  apply List.mem_map.mpr
  exact ⟨(word x z m).toNat / 8, List.mem_range.mpr (by rw [word_nat]; omega),
    by rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, word_nat]; omega⟩

theorem size (good : Vertex → Prop) : (keys good).length < 2^40 := by
  rw [keys_eq, offsets]
  apply Nat.lt_of_le_of_lt (List.length_filter_le _ _)
  rw [List.length_map, List.length_range]
  decide

private theorem nodup (good : Vertex → Prop) : (keys good).Nodup := by
  rw [keys_eq, offsets]
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi hj ne eq
  rw [List.mem_range] at hi hj
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
  omega

theorem aligned (h : k ∈ keys good) : k.toNat % 8 = 0 ∧ k.toNat < capacity := by
  obtain ⟨x, z, m, _, rfl⟩ := mem_keys.mp h
  rw [word_nat, capacity]
  omega

theorem storage (good : Vertex → Prop) :
    capacity ≤ 2^40 ∧ ∀ k ∈ keys good, k.toNat < capacity :=
  ⟨by decide, fun _ h => (aligned h).2⟩

/-- Only per-vertex obligations. All savings, mark accumulation, row
indexing, alignment and arena bounds are handled by the shared proof. -/
structure WellFormed (good : Vertex → Prop) (next : Adj) : Prop where
  positive : ∀ x, good x → x ≠ 0
  small : ∀ x, good x → (next (word x 0 0)).length < 2^23
  targets : ∀ x, good x → ∀ e ∈ next (word x 0 0), ∃ y m, good y ∧ e = word y 0 m

private theorem positive {x : Vertex} (h : x ≠ 0) (z : Vertex) (m : Mask) :
    1 < (word x z m).toNat := by
  have nz : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  rw [word_nat]
  omega

theorem WellFormed.provider (h : WellFormed good next)
    {edges : Edges} (indexed : ∀ x j, edges x j = (next x)[j.toNat]?.getD 0) :
    ∀ k ∈ keys good, ∀ i, query edges k i = answer (rows next) k i := by
  intro k hk
  apply agrees indexed
  obtain ⟨x, z, m, hx, rfl⟩ := mem_keys.mp hk
  rw [current_word]
  intro e he eq
  obtain ⟨y, n, hy, rfl⟩ := h.targets x hx e he
  have pos := GenericLasso.Packed.positive (h.positive y hy) 0 n
  rw [eq] at pos
  exact Nat.not_lt_zero 1 pos

theorem WellFormed.valid (h : WellFormed good next) : Valid (keys good) (rows next) := by
  refine ⟨nodup good, Nat.lt_trans (size good) (by decide), ?_, ?_,
    fun k hk => Nat.lt_of_lt_of_le ((storage good).2 k hk) (storage good).1⟩
  · intro k hk
    obtain ⟨x, z, m, hx, rfl⟩ := mem_keys.mp hk
    have pos := GenericLasso.Packed.positive (h.positive x hx) z m
    constructor
    · intro eq; rw [eq] at pos; exact Nat.not_lt_zero 1 pos
    · intro eq; rw [eq] at pos; exact Nat.lt_irrefl 1 pos
  intro k hk xs row
  obtain ⟨x, z, m, hx, rfl⟩ := mem_keys.mp hk
  have bound := h.small x hx
  simp only [rows, current_word] at row
  split at row
  · cases row
  split at row
  · rename_i root
    obtain ⟨rfl, rfl⟩ := (saved_zero ..).mp root
    cases row
    refine ⟨?_, by rw [branches_length]; omega⟩
    intro b hb
    obtain ⟨e, he, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨y, n, hy, rfl⟩ := h.targets x hx e he
    simp only [List.mem_cons, List.not_mem_nil, or_false, current_word, save] at hb
    rcases hb with rfl | rfl <;> exact mem_keys.mpr ⟨_, _, _, hy, rfl⟩
  · cases row
    refine ⟨?_, by rw [List.length_map]; omega⟩
    intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    obtain ⟨y, n, hy, rfl⟩ := h.targets x hx e he
    exact mem_keys.mpr ⟨_, _, _, hy, advance x y z m n⟩

end GenericLasso.Packed
