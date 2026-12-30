module

public import Domain
public import Refinement
public import Recover

@[expose] public section

namespace GenericLasso.Packed
open GenericLasso.Fast GenericLace.Native

/-- Only the current vertex is visible to the model decoder. The shared
reader obtains cycle boundaries and the closing edge from the search. -/
def witness {σ : Type} (view : W → σ) : Witness σ :=
  fun _ => recover (view ∘ current) (fun k => saved k != 0)

structure Solution {ρ σ κ : Type} (m : LassoSpec.Model ρ σ κ) (good : Vertex → Prop)
    (roots : Lean.Name → List W) (view : W → σ) (next : Adj) (edges : Edges) : Prop where
  task : Task m (keys good) roots (rows next)
  decodes : WitnessCorrect m roots (rows next) (witness view)
  agrees : ∀ k ∈ keys good, ∀ i, query edges k i = answer (rows next) k i

end GenericLasso.Packed
