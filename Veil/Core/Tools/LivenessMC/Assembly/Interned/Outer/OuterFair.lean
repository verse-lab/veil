module

public import OuterBranches
public import Lasso.InternNat.Correct
import all Lasso.InternNat.Check
import all Lasso.InternNat.Correct

/-! Initial interning, the public routing decision, and final decoding
are exactly Lasso's. The two shipped routes below are explicit. Neither
route participates in a successful native search and decode. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open Lasso Lasso.InternNat

variable {σ : Type v} {ρ : Type x} [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ]

def seed (initial : List σ) : Array Nat × IdTable σ :=
  initial.foldl internInit (#[], IdTable.empty)

def decode (t : IdTable σ) : Outcome → Option (EmptinessResult (σ × Nat))
  | .empty n => some (.empty n)
  | .found stem loop => do
    let s ← stem.mapM t.decode?
    let l ← loop.mapM t.decode?
    return .nonEmpty s l
  | .fallback => none

variable {step : LSys.StepFn Nat σ}

namespace Backend

/-- The non-pruning route is never sent to the Streett driver. For a
pruning branch we supply exactly the roots produced by the interner.
Validation failure and decoding failure both retry the shipped route. -/
inductive FairRun (b : Backend (internSys step) ρ) (φ : Formula Nat) (initial : List σ)
    (edge : Nat → Bool) (x : ρ) : EmptinessResult (σ × Nat) → ρ → Prop where
  | cross (route : pruneApplicableNat edge φ = false) :
      FairRun b φ initial edge x (shippedCross φ initial step) x
  | checked {o final z result} (route : pruneApplicableNat edge φ = true)
      (run : b.Check φ (seed initial).1.toList (seed initial).2 x o final z)
      (ok : decode final.table o = some result) :
      FairRun b φ initial edge x result z
  | retry {o final z} (route : pruneApplicableNat edge φ = true)
      (run : b.Check φ (seed initial).1.toList (seed initial).2 x o final z)
      (miss : decode final.table o = none) :
      FairRun b φ initial edge x (shippedRouted φ initial step edge) z

variable {b : Backend (internSys step) ρ} {φ : Formula Nat} {initial : List σ}
  {edge : Nat → Bool} {x z : ρ} {o : Outcome} {final : St (IdTable σ)}
  {result : EmptinessResult (σ × Nat)}

theorem Check.public_result (route : pruneApplicableNat edge φ = true)
    (run : b.Check φ (seed initial).1.toList (seed initial).2 x o final z) :
    checkFair φ initial step edge =
      (decode final.table o).getD (shippedRouted φ initial step edge) := by
  unfold checkFair
  rw [ite_eq_left route]
  dsimp only
  erw [run.exact]
  cases o with
  | empty | fallback => rfl
  | found stem loop =>
    dsimp only [decode]
    cases stem.mapM final.table.decode? <;> cases loop.mapM final.table.decode? <;> rfl

theorem FairRun.exact (run : b.FairRun φ initial edge x result z) :
    checkFair φ initial step edge = result := by
  cases run with
  | cross route => simp [checkFair, route]
  | checked route run ok => rw [run.public_result route, ok]; rfl
  | retry route run miss => rw [run.public_result route, miss]; rfl

theorem FairRun.empty_unsat {n : Nat} (run : b.FairRun φ initial edge x (.empty n) z)
    (finite : FiniteReach initial (LSys.targets fun s => (step s).1)) :
    ∀ r : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (fun s => (step s).1) initial (fun s => (step s).2)).isRun r →
      Formula.directSatisfies (LSys.valuation (fun s => (step s).2) r) φ :=
  checkFair_empty_unsat φ initial step edge finite run.exact

theorem FairRun.nonEmpty_sat {stem loop : List (σ × Nat)}
    (run : b.FairRun φ initial edge x (.nonEmpty stem loop) z)
    (labels : ∀ s, ∀ st ∈ LSys.totalize (fun s => (step s).1) s, ∀ a ∈ st.1, edge a = true)
    (finite : pruneApplicable edge φ = false →
      FiniteReach initial (LSys.targets fun s => (step s).1)) :
    ∃ r : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (fun s => (step s).1) initial (fun s => (step s).2)).isRun r ∧
      ¬ Formula.directSatisfies (LSys.valuation (fun s => (step s).2) r) φ ∧
      (∀ n, (lassoAt stem loop.tail n).map Prod.fst = some (r n).1) :=
  checkFair_nonEmpty_sat φ initial step edge labels finite run.exact

end Backend
end GenericLasso.Interned.Outer
