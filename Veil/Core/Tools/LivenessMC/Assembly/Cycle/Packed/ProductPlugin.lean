module

public import Solution

/-!
Interface to the packed monitor for the TGBA of a negated temporal
property. A plug-in computes one edge of the product on demand. The
state space need only fit the encoding on a closed set of vertices,
which can be established by local invariants.
-/

@[expose] public section

namespace GenericLasso.Packed
open GenericLasso.Fast GenericLace.Native Veil.LivenessMC

variable {ρ σ κ : Type}

namespace ProductPlugin

/-- The state code determines both the system and automaton states.
The witness decoder needs only the projection back to system states. -/
structure Property (g : Graph (σ × Nat)) (valid : σ × Nat → Prop)
    (code : σ × Nat → Vertex) (view : W → σ) (next : Adj) (roots : List W) : Prop where
  invariant : Invariant g valid
  marks : g.required ≤ 4
  initial : roots = g.roots.map (fun x => word (code x) 0 0)
  small : roots.length < 2^24
  positive : ∀ x, valid x → code x ≠ 0
  injective : ∀ x y, valid x → valid y → code x = code y → x = y
  project : ∀ x, valid x → view (word (code x) 0 0) = x.1
  bound : ∀ x, valid x → (next (word (code x) 0 0)).length < 2^23
  outgoing : ∀ x, valid x → next (word (code x) 0 0) = (g.succ x).toList.map
    (fun y => word (code y) 0 (missing g.required (fun i => i ∈ g.marks x y)))

/-- The search shares one key space across all selected properties.
Two properties may reuse a vertex code if their local equations agree. -/
def vertices (m : LassoSpec.Model ρ σ κ) (valid : Lean.Name → σ × Nat → Prop)
    (code : Lean.Name → σ × Nat → Vertex) (v : Vertex) : Prop :=
  ∃ p ∈ m.properties, ∃ x, valid p.name x ∧ code p.name x = v

end ProductPlugin

/-- Local interface for arbitrary formulas, including action atoms,
enabledness and fairness, through the ordinary Lasso TGBA product. -/
structure ProductPlugin (m : LassoSpec.Model ρ σ κ) (valid : Lean.Name → σ × Nat → Prop)
    (code : Lean.Name → σ × Nat → Vertex) (view : W → σ) (next : Adj) (edges : Edges)
    (roots : Lean.Name → List W) : Prop where
  finite : Finite m
  assumptions : m.params.violatedAssumptions m.theoryValue = []
  indexed : ∀ x j, edges x j = (next x)[j.toNat]?.getD 0
  properties : ∀ p ∈ m.properties, ProductPlugin.Property (product m p) (valid p.name)
    (code p.name) view next (roots p.name)

namespace ProductPlugin

variable {m : LassoSpec.Model ρ σ κ} {valid : Lean.Name → σ × Nat → Prop}
  {code : Lean.Name → σ × Nat → Vertex} {view : W → σ} {next : Adj} {edges : Edges}
  {roots : Lean.Name → List W}

private theorem wellFormed (h : ProductPlugin m valid code view next edges roots) :
    WellFormed (vertices m valid code) next := by
  constructor
  · rintro _ ⟨p, hp, x, hx, rfl⟩
    exact (h.properties p hp).positive x hx
  · rintro _ ⟨p, hp, x, hx, rfl⟩
    exact (h.properties p hp).bound x hx
  · rintro _ ⟨p, hp, x, hx, rfl⟩ e he
    have localSpec := h.properties p hp
    rw [localSpec.outgoing x hx] at he
    obtain ⟨y, edge, rfl⟩ := List.mem_map.mp he
    have hy := localSpec.invariant.step x hx y (Array.mem_toList_iff.mp edge)
    exact ⟨_, _, ⟨p, hp, y, hy, rfl⟩, rfl⟩

private theorem implements (h : ProductPlugin m valid code view next edges roots)
    (p : LivenessProperty ρ σ κ) (hp : p ∈ m.properties) :
    Implements (product m p) (pack (product m p) (code p.name)) (roots p.name) (rows next) := by
  have spec := h.properties p hp
  rw [spec.initial]
  exact refinement_on _ _ _ spec.invariant spec.marks spec.positive spec.injective spec.outgoing

/-- Checking the vertex and edge equations suffices for both verdicts and
the state sequence recovered from the machine's discovery log. -/
theorem solution (h : ProductPlugin m valid code view next edges roots) :
    Solution m (vertices m valid code) roots view next edges := by
  refine ⟨⟨h.finite, h.assumptions, h.wellFormed.valid, size _, ?_, ?_,
    fun p hp => (h.properties p hp).small,
    fun p hp => compile_product h.finite _ (h.implements p hp)⟩, ?_,
    h.wellFormed.provider h.indexed⟩
  · intro k hk
    exact ⟨(aligned hk).1, Nat.lt_of_lt_of_le (aligned hk).2 (storage (vertices m valid code)).1⟩
  · intro p hp k hk
    have spec := h.properties p hp
    rw [spec.initial] at hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    exact mem_keys.mpr ⟨_, _, _, ⟨p, hp, x, spec.invariant.root x hx, rfl⟩, rfl⟩
  · intro p hp xs k path fail
    have spec := h.properties p hp
    apply recover_product m p (h.implements p hp) _ path fail
    constructor
    · intro x visited
      have decode := spec.project x (spec.invariant.visits visited)
      simp only [Function.comp_apply, pack, current_word, decode, bne_eq_false_iff_eq,
        saved_zero, and_self]
    · intro z x seen visited
      have both := spec.invariant.visits visited
      have decode := spec.project x both.2
      have nonzero := spec.positive z both.1
      simp only [Function.comp_apply, pack, current_word, decode, bne_iff_ne, ne_eq,
        saved_zero, nonzero, false_and, not_false_eq_true, and_self]

end ProductPlugin
end GenericLasso.Packed
