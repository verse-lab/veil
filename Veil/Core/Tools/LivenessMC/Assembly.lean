module

public import Veil.Core.Tools.LivenessMC.Assembly.Rows

/-!
Run the linked Lasso search and reconstruction routines on the compiled
Veil system. Route selection, property descriptors, and on-demand model
callbacks live in `Assembly.Rows`. The two assembly targets share the ABI
in `Assembly/Interned/Compiled`.
-/

public section

namespace Veil.LivenessMC.Assembly
open Lean ModelChecker

variable {ρ σ l : Type} [BEq σ] [Hashable σ] [LawfulBEq σ] [Inhabited σ]
    [BEq l] [Hashable l] {th : ρ}

/-- Use the same restriction, property ordering, progress reporting and
projection as the default interned checker. Keep the product coordinates
until the final projection so witness reconstruction retains the exact loop. -/
def checkAllWithProgress [ToJson ρ] [ToJson σ] (invoke : Invoke)
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int l (Transitions l Int σ) th)
    (params : SearchParameters ρ σ) (properties : List (LivenessProperty ρ σ l))
    (instanceId : Nat) (cancelToken : IO.CancelToken) : IO Json :=
  let rsys := restrictSystemByStateConstraints sys params th
  checkPropertiesWithProgress th params properties instanceId cancelToken "assembly" fun p => do
    let answer ← checkFair invoke p.φ rsys.initStates (sysStepOf rsys p th) p.isEdgeAtom
    return answer.map Prod.fst

end Veil.LivenessMC.Assembly
