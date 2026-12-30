module

public import Graph
public import Eventually
public import Words

@[expose] public section

namespace GenericLasso.Packed
open GenericLasso.Fast GenericLace.Native

/-- A model with state eventualities. The edge function enumerates the
totalized successors while the atom remains false. Its only inputs are
a product vertex and a zero-based edge index. -/
structure Plugin {ρ σ κ : Type} (model : LassoSpec.Model ρ σ κ)
    (code : Lean.Name → σ → Vertex) (view : W → σ) (next : W → List W) (edges : Edges) : Prop where
  finite : Finite model
  assumptions : model.params.violatedAssumptions model.theoryValue = []
  small : model.restricted.initStates.length < 2^24
  indexed : ∀ x j, edges x j = (next x)[j.toNat]?.getD 0
  properties : ∀ p ∈ model.properties, ∃ i,
    p.φ = .eventually (.atom i) ∧ p.isEdgeAtom i = false ∧ ∀ s,
      code p.name s ≠ 0 ∧ view (word (code p.name s) 0 0) = s ∧
      (next (word (code p.name s) 0 0)).length < 2^23 ∧
      next (word (code p.name s) 0 0) =
        ((model.avoidingSucc p i s).toList.map fun t => word (code p.name t) 0 0)

end GenericLasso.Packed
