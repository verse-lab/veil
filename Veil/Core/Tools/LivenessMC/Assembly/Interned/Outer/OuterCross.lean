module

public import OuterSearch
import all Lasso.InternNat.Check
import all Lasso.Fairness.FairCheck
import all Lasso.Fairness.FairRouter
import all Lasso.Fairness.FairPipeline

/-! The crossing route runs a feasibility test on the latched system
before creating a latched product. Both routines have the same generic
Dijkstra interface. Unsatisfiable disjuncts contribute zero to the
explored count, even when feasibility visited many system states. -/

@[expose] public section

namespace GenericLasso.Interned.Outer.Cross
open Lasso Lasso.InternNat

abbrev Disjunct := NNF.FairDisjunct Nat

structure Task (σ : Type u) where
  succs : σ → Array σ
  starts : List σ
  marks : σ → σ → Std.HashSet Nat
  expand : σ → Array σ × Array (Std.HashSet Nat) × Array Nat
  count : Nat

namespace Task
variable {σ : Type u} (t : Task σ)

structure Valid : Prop where
  finite : FiniteReach t.starts t.succs
  coherent : ExpandCoherent t.succs t.marks t.expand
  bound : ∀ s v, ∀ m ∈ t.marks s v, m < t.count

/-- Finite reachability gives a closed domain for the proof. Keys and
rows are never enumerated by the running checker to establish this fact. -/
theorem Valid.keys {t : Task σ} (ok : t.Valid) :
    ∃ keys : List σ, keys.Nodup ∧ t.starts ⊆ keys ∧
      ∀ q ∈ keys, ∀ v ∈ (t.expand q).1, v ∈ keys := by
  classical
  obtain ⟨all,cover⟩ := ok.finite
  let vertices := (all.filter fun q => decide (Reachable t.starts t.succs q)).toFinSet
  have inside (q : σ) : q ∈ vertices.toList ↔ Reachable t.starts t.succs q := by
    simp [vertices, show q ∈ all ∧ Reachable t.starts t.succs q ↔ Reachable t.starts t.succs q from
      ⟨And.right, fun h => ⟨cover q h,h⟩⟩]
  refine ⟨vertices.toList,vertices.nodup_toList,fun q h => (inside q).mpr (.base h),?_⟩
  intro q hq v hv
  have edge : (t.expand q).1 = t.succs q := congrArg Prod.fst (ok.coherent q)
  rw [edge] at hv
  exact (inside v).mpr (.step ((inside q).mp hq) hv)

variable [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

def result : EmptinessResult σ := dijkstraCheck t.succs t.starts t.marks t.expand t.count

end Task

variable {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [Inhabited σ]
    (initial : List σ) (step : LSys.StepFn Nat σ) (d : Disjunct)

def feasible : Task (σ × Bool) :=
  ⟨latchSuccs (totalizeSucc (LSys.targets fun s => (step s).1))
      (sysKeptSuccsOfStep step d.1),
    latchInit initial d.1.isTrue,
    latchMarks (sysFairMarksOfStep step d.2) (sysFairMarksOfStep step d.2) d.2.length,
    latchExpand (sysFairExpandOfStep step d.2) (sysFairExpandROfStep step d.1 d.2) d.2.length,
    d.2.length + 1⟩

def product (a : TGBA Nat) : Task ((σ × Nat) × Bool) :=
  let n := a.numAcceptSets + d.2.length
  ⟨latchSuccs (TGBAProduct.getSuccessorsOfStep a step)
      (TGBAProduct.keptSuccsOfStep a step d.1.eval),
    latchInit (TGBAProduct.initialStates a initial) d.1.isTrue,
    latchMarks (TGBAProduct.edgeMarksFairOfStep a step d.2)
      (TGBAProduct.keptEdgeMarksFairOfStep a step d.1.eval d.2) n,
    latchExpand (TGBAProduct.expandFairOfStep a step d.2)
      (TGBAProduct.keptExpandFairOfStep a step d.1.eval d.2) n, n + 1⟩

variable [LawfulHashable σ]

omit [BEq σ] [Hashable σ] [LawfulBEq σ] [Inhabited σ] [LawfulHashable σ] in
theorem feasible_valid (fr : FiniteReach initial (LSys.targets fun s => (step s).1)) :
    (feasible initial step d).Valid := by
  let succs := fun s => (step s).1
  let label := fun s => (step s).2
  exact ⟨latch_finiteReach (sysKeptSuccs_sub d.1 succs label) d.1.isTrue
      (finiteReach_totalizeSucc initial (LSys.targets succs) fr),
    latchExpand_coherent (sysFairExpand_coherent d.2 succs label)
      (sysFairExpandR_coherent d.1 d.2 succs label) d.2.length,
    latchMarks_lt (sysFairMarks_lt d.2 succs label) (sysFairMarks_lt d.2 succs label)⟩

omit [Inhabited σ] in
theorem product_valid {kept : Formula Nat} {a : TGBA Nat}
    (translated : ltl3ba (kept.toNNF false) = some a)
    (fr : FiniteReach initial (LSys.targets fun s => (step s).1)) :
    (product initial step d a).Valid := by
  let succs := fun s => (step s).1
  let label := fun s => (step s).2
  exact ⟨latch_finiteReach (TGBAProduct.keptSuccs_sub a succs label d.1.eval) d.1.isTrue
      (modelCheckTGBA_finiteReach kept initial succs label fr translated),
    latchExpand_coherent (TGBAProduct.expandFair_coherent a succs label d.2)
      (TGBAProduct.keptExpandFair_coherent a succs label d.1.eval d.2) (a.numAcceptSets + d.2.length),
    fun s v m hm => modelCheckTGBADisjunct_marksBound kept succs label d.2 translated s v m d.1.eval hm⟩

def disjunct (a : TGBA Nat) : EmptinessResult ((σ × Nat) × Bool) :=
  match (feasible initial step d).result with
  | .empty _ => .empty 0
  | .nonEmpty .. => (product initial step d a).result

omit [LawfulHashable σ] in
theorem disjunct_exact {kept : Formula Nat} {a : TGBA Nat}
    (translated : ltl3ba (kept.toNNF false) = some a) :
    modelCheckTGBADisjunctFastOfStep kept d.1 d.2 initial step = disjunct initial step d a := by
  unfold modelCheckTGBADisjunctFastOfStep modelCheckTGBADisjunctOfStep
  rw [translated]
  unfold disjunct disjunctFeasibleOfStep
  change (if (match (feasible initial step d).result with
        | .empty _ => false | .nonEmpty .. => true)
      then (product initial step d a).result else .empty 0) = _
  cases (feasible initial step d).result <;> rfl

def plan (φ : Formula Nat) : Formula Nat × List Disjunct :=
  let split := hoistFairness (φ.toNNF false).splitConj
  let rest := rehoist split.2
  (keptProperty rest.2, NNF.crossAllDNF (split.1 ++ rest.1))

omit [LawfulHashable σ] in
theorem checkFair_of_cross {φ : Formula Nat} {edge : Nat → Bool} {a : TGBA Nat}
    (route : pruneApplicableNat edge φ = false)
    (translated : ltl3ba ((plan φ).1.toNNF false) = some a) :
    checkFair φ initial step edge =
      (checkDisjuncts (fun d => disjunct initial step d a) (plan φ).2).map Prod.fst := by
  unfold checkFair
  rw [ite_eq_right (by simp [route])]
  have same : (fun d : Disjunct => disjunct initial step d a) =
      fun d => modelCheckTGBADisjunctFastOfStep (plan φ).1 d.1 d.2 initial step :=
    funext fun d => (disjunct_exact initial step d translated).symm
  rw [same]
  rfl

end GenericLasso.Interned.Outer.Cross
