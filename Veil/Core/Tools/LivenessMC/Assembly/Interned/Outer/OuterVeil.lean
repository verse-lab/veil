module

public import OuterFair
public import Veil.Core.Tools.LivenessMC.LivenessMC
import all Veil.Core.Tools.LivenessMC.LivenessMC

/-! Specialization to Veil's public interned checker. Both the exact
witness and the original lasso/run correspondence are preserved. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open Lasso Lasso.InternNat Veil Veil.LivenessMC

variable {σ ρ l : Type} [BEq σ] [Hashable σ] [LawfulBEq σ] [Inhabited σ]
    [BEq l] [Hashable l] {th : ρ} {M : Type x}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int l (Transitions l Int σ) th)
    (p : LivenessProperty ρ σ l)

abbrev Run (b : Backend (internSys (sysStepOf sys p th)) M) :=
  b.FairRun p.φ sys.initStates p.isEdgeAtom

variable {sys p} {b : Backend (internSys (sysStepOf sys p th)) M}
    {x z : M} {result : EmptinessResult (σ × Nat)}

theorem Run.exact (run : Run sys p b x result z) :
    checkFairInterned sys p = result := Backend.FairRun.exact run

variable [LawfulHashable σ]

theorem Run.empty_unsat {n : Nat} (run : Run sys p b x (.empty n) z)
    (finite : FiniteReach sys.initStates (LSys.targets (sysStepsLabelled sys (edgeLabelling p)))) :
    ∀ r : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (sysStepsLabelled sys (edgeLabelling p)) sys.initStates
        (sysLabelOf sys p th)).isRun r →
      Formula.directSatisfies (LSys.valuation (sysLabelOf sys p th) r) p.φ :=
  checkFairInterned_empty_unsat sys p finite (Run.exact run)

theorem Run.nonEmpty_sat {stem loop : List (σ × Nat)}
    (run : Run sys p b x (.nonEmpty stem loop) z)
    (finite : FiniteReach sys.initStates (LSys.targets (sysStepsLabelled sys (edgeLabelling p)))) :
    ∃ r : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (sysStepsLabelled sys (edgeLabelling p)) sys.initStates
        (sysLabelOf sys p th)).isRun r ∧
      ¬ Formula.directSatisfies (LSys.valuation (sysLabelOf sys p th) r) p.φ ∧
      ∀ n, lassoAt (stem.map Prod.fst) (loop.tail.map Prod.fst) n = some (r n).1 :=
  checkFairInterned_nonEmpty_sat sys p finite (Run.exact run)

end GenericLasso.Interned.Outer
