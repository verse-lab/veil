module

public import Monitor
public import Omega
public import Protocol

/-!
A verified reduction from the product with the negated temporal property
to a reachability problem. No discovery, successor or property table is
an input to the machine. Only the initial keys are supplied by the caller.
-/

@[expose] public section

namespace GenericLasso.Fast
open GenericLace.Native Lasso Veil.LivenessMC

variable {α ρ σ κ : Type}

structure Graph (α : Type) where
  roots : List α
  succ : α → Array α
  marks : α → α → Std.HashSet Nat
  required : Nat

def Graph.hasCycle (g : Graph α) :=
  Nonempty (TAcceptingCycle g.roots g.succ g.marks g.required)

/-- Take a stem step, or start tracking the cycle on this very edge. -/
def Graph.children (g : Graph α) : Phase α → List (Phase α)
  | .prefix x => (g.succ x).toList.flatMap fun y =>
      [.prefix y, .track x y (fun i => i ∈ g.marks x y)]
  | .track z x seen => (g.succ x).toList.map fun y =>
      .track z y (fun i => seen i ∨ i ∈ g.marks x y)

theorem Graph.mem_children (g : Graph α) (s t : Phase α) :
    t ∈ g.children s ↔ Move g.succ g.marks s t := by
  constructor
  · cases s with
    | «prefix» x =>
      simp only [children, List.mem_flatMap, Array.mem_toList_iff, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro ⟨y, edge, rfl | rfl⟩
      · exact .skip edge
      · exact .save edge
    | track z x seen =>
      simp only [children, List.mem_map, Array.mem_toList_iff]
      rintro ⟨y, edge, rfl⟩
      exact .advance edge
  · intro step
    cases step with
    | skip e => exact List.mem_flatMap.mpr ⟨_, Array.mem_toList_iff.mpr e, .head _⟩
    | save e => exact List.mem_flatMap.mpr ⟨_, Array.mem_toList_iff.mpr e, .tail _ (.head _)⟩
    | advance e => exact List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr e, rfl⟩

/-- A local proof about one product expansion. A phase need only store
enough information to decide acceptance and generate the next keys. -/
structure Implements (g : Graph α) (pack : Phase α → W) (initial : List W) (rows : Rows) : Prop where
  roots : initial = g.roots.map (fun x => pack (.prefix x))
  failure : ∀ s, Visits g.roots g.succ g.marks s →
    Accept g.required s → rows (pack s) = none
  expand : ∀ s, Visits g.roots g.succ g.marks s →
    ¬Accept g.required s → rows (pack s) = some ((g.children s).map pack)

/-- The graph can come from the general LTL translation or from a proved
specialization of a formula. It is only used in the proof. -/
def Compiles (m : LassoSpec.Model ρ σ κ) (p : LivenessProperty ρ σ κ)
    (initial : List W) (rows : Rows) : Prop :=
  ∃ (α : Type) (g : Graph α) (pack : Phase α → W),
    (m.ViolatingRun p ↔ g.hasCycle) ∧ Implements g pack initial rows

abbrev Finite (m : LassoSpec.Model ρ σ κ) :=
  FiniteReach m.restricted.initStates (sysSucc m.restricted)

/-- Use Lasso's verified translation of the entire negated LTL formula.
All fairness, edge and enabled atoms are part of this product. -/
def product (m : LassoSpec.Model ρ σ κ) (p : LivenessProperty ρ σ κ) : Graph (σ × Nat) :=
  let a := LassoSpec.automaton p
  ⟨TGBAProduct.initialStates a m.restricted.initStates, m.productSucc p a,
    m.productMarks p a, a.numAcceptSets⟩

theorem compile_product {m : LassoSpec.Model ρ σ κ} {p : LivenessProperty ρ σ κ}
    {initial : List W} {rows : Rows} (fr : Finite m) (pack : Phase (σ × Nat) → W)
    (h : Implements (product m p) pack initial rows) : Compiles m p initial rows :=
  ⟨_, product m p, pack, m.violatingRun_iff p fr (LassoSpec.automaton_spec p), h⟩

/-- Each named property uses the same binary and its own initial keys. -/
structure Task (m : LassoSpec.Model ρ σ κ) (keys : List W) (roots : Lean.Name → List W)
    (rows : Rows) : Prop where
  finite : Finite m
  assumptions : m.params.violatedAssumptions m.theoryValue = []
  valid : Valid keys rows
  size : keys.length < 2^40
  aligned : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40
  member : ∀ p ∈ m.properties, roots p.name ⊆ keys
  small : ∀ p ∈ m.properties, (roots p.name).length < 2^24
  properties : ∀ p ∈ m.properties, Compiles m p (roots p.name) rows

end GenericLasso.Fast
