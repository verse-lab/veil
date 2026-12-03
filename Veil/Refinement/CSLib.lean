/-
Copyright (c) 2025–2026 Fabrizio Montesi. All rights reserved.
Copyright (c) 2025 Ching-Tsun Chou. All rights reserved.
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
The definitions in this file are ported from CSLib v4.35.0, commit
`5b56df99362532c46e1175381fbbdd755bd56030`. The sources are
`Cslib/Foundations/Semantics/LTS/{Basic,Relation,HasTau,Simulation,OmegaExecution}.lean`
and `Cslib/Foundations/Data/OmegaSequence/Defs.lean`.
The relation closures and composition come from Mathlib's `Logic/Relation.lean`
at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The port uses a Veil namespace and Lean's `CoeFun` in place of Mathlib's
`FunLike`. It omits the upstream `grind`, `mk_iff`, `refl`, and `trans` attributes.
-/

@[expose] public section
namespace Veil.CSLib
universe u v w

namespace Relation

variable {α : Type u} {β : Type v} {γ : Type w}

def Comp (r : α → β → Prop) (p : β → γ → Prop) (a : α) (c : γ) : Prop :=
  ∃ b, r a b ∧ p b c

inductive ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c

inductive ReflGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflGen r a a
  | single {b : α} : r a b → ReflGen r a b

namespace ReflTransGen
variable {r : α → α → Prop} {a b c : α}
theorem trans (hab : ReflTransGen r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with
  | refl => assumption
  | tail _ hcd hac => exact hac.tail hcd

theorem single (hab : r a b) : ReflTransGen r a b :=
  refl.tail hab

theorem head (hab : r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with
  | refl => exact refl.tail hab
  | tail _ hcd hac => exact hac.tail hcd

end ReflTransGen
end Relation

/-- An `ωSequence α` is an infinite sequence of elements of `α`. -/
structure ωSequence (α : Type u) where
  /-- The function that defines this infinite sequence. -/
  get : Nat → α

instance : CoeFun (ωSequence α) (fun _ => Nat → α) := ⟨ωSequence.get⟩

instance : Coe (Nat → α) (ωSequence α) where
  coe f := ⟨f⟩

/--
A Labelled Transition System (LTS) for a type of states (`State`) and a type of transition
labels (`Label`) consists of a labelled transition relation (`Tr`).
-/
@[ext]
structure LTS (State : Type u) (Label : Type v) where
  /-- The transition relation. -/
  Tr : State → Label → State → Prop

/-- A type of transition labels that includes a special 'internal' transition `τ`. -/
class HasTau (Label : Type v) where
  /-- The internal transition label, also known as τ. -/
  τ : Label

namespace LTS

section MultiStep

variable {State : Type u} {Label : Type v} (lts : LTS State Label)

inductive MTr (lts : LTS State Label) : State → List Label → State → Prop where
  | refl {s : State} : lts.MTr s [] s
  | stepL {s1 : State} {μ : Label} {s2 : State} {μs : List Label} {s3 : State} :
    lts.Tr s1 μ s2 → lts.MTr s2 μs s3 →
    lts.MTr s1 (μ :: μs) s3

/-- Any transition is also a multistep transition. -/
theorem MTr.single {s1 : State} {μ : Label} {s2 : State} :
  lts.Tr s1 μ s2 → lts.MTr s1 [μ] s2 := by
  intro h
  apply MTr.stepL
  · exact h
  · apply MTr.refl

/-- Any multistep transition can be extended by adding a transition. -/
theorem MTr.stepR {s1 : State} {μs : List Label} {s2 : State} {μ : Label} {s3 : State} :
  lts.MTr s1 μs s2 → lts.Tr s2 μ s3 → lts.MTr s1 (μs ++ [μ]) s3 := by
  intro h1 h2
  induction h1
  case refl s1' => exact MTr.single lts h2
  case stepL s1' μ' s2' μs' s3' h1' h3 ih =>
    apply MTr.stepL
    · exact h1'
    · apply ih h2

/-- Multistep transitions can be composed. -/
theorem MTr.comp {s1 : State} {μs1 : List Label} {s2 : State} {μs2 : List Label} {s3 : State} :
  lts.MTr s1 μs1 s2 → lts.MTr s2 μs2 s3 →
  lts.MTr s1 (μs1 ++ μs2) s3 := by
  intro h1 h2
  induction h1
  case refl => assumption
  case stepL s1 μ s' μs1' s'' h1' h3 ih  =>
    apply MTr.stepL
    · exact h1'
    · apply ih h2

/-- A state `s1` can reach a state `s2` if there exists a multistep transition from
`s1` to `s2`. -/
def CanReach (s1 s2 : State) : Prop :=
  ∃ μs, lts.MTr s1 μs s2

/-- Any state can reach itself. -/
theorem CanReach.refl (s : State) : lts.CanReach s s := by
  exists []
  apply MTr.refl

end MultiStep

section ToRelation

variable {State : Type u} {Label : Type v}

/-- Returns the relation that relates all states `s1` and `s2` via a fixed transition label `μ`. -/
def Tr.toRelation (lts : LTS State Label) (μ : Label) : State → State → Prop :=
  fun s1 s2 => lts.Tr s1 μ s2

end ToRelation

/-- Saturated τ-transition relation. -/
def τSTr [HasTau Label] (lts : LTS State Label) : State → State → Prop :=
  Relation.ReflTransGen (Tr.toRelation lts HasTau.τ)

theorem τSTr.refl [HasTau Label] {lts : LTS State Label} : lts.τSTr s s :=
  Relation.ReflTransGen.refl

/-- Saturated transition relation. -/
inductive STr [HasTau Label] (lts : LTS State Label) : State → Label → State → Prop where
  | refl : lts.STr s HasTau.τ s
  | tr : lts.τSTr s1 s2 → lts.Tr s2 μ s3 → lts.τSTr s3 s4 → lts.STr s1 μ s4

/-- The `LTS` obtained by saturating the transition relation in `lts`. -/
def saturate [HasTau Label] (lts : LTS State Label) : LTS State Label where
  Tr := lts.STr

theorem saturate_tr_sTr [HasTau Label] {lts : LTS State Label} :
  lts.saturate.Tr = lts.STr := by rfl

/-- Any transition is also a saturated transition. -/
theorem STr.single [HasTau Label] {lts : LTS State Label} :
    lts.Tr s μ s' → lts.STr s μ s' := by
  intro h
  apply STr.tr .refl h .refl

/-- STr transitions labeled by HasTau.τ are exactly the τSTr transitions. -/
theorem sTr_τSTr_iff [HasTau Label] (lts : LTS State Label) :
    lts.STr s HasTau.τ s' ↔ lts.τSTr s s' := by
  apply Iff.intro <;> intro h
  case mp =>
    cases h
    case refl => exact .refl
    case tr _ _ h1 h2 h3 =>
      exact (.trans h1 (.head h2 h3))
  case mpr =>
    cases h
    case refl => exact STr.refl
    case tail _ h1 h2 => exact STr.tr h1 h2 .refl

/-- A relation is a simulation if, whenever it relates two states in an lts,
any transition originating from the first state is mimicked by a transition from the second state
and the reached derivatives are themselves related. -/
def IsSimulation (lts₁ : LTS State₁ Label) (lts₂ : LTS State₂ Label) (r : State₁ → State₂ → Prop) :
    Prop :=
  ∀ ⦃s₁ s₂⦄, r s₁ s₂ → ∀ μ s₁', lts₁.Tr s₁ μ s₁' → ∃ s₂', lts₂.Tr s₂ μ s₂' ∧ r s₁' s₂'

/-- The composition of two simulations is a simulation. -/
theorem IsSimulation.comp
    (r1 : State₁ → State₂ → Prop)
    (r2 : State₂ → State₃ → Prop)
    (h1 : IsSimulation lts₁ lts₂ r1) (h2 : IsSimulation lts₂ lts₃ r2) :
    IsSimulation lts₁ lts₃ (Relation.Comp r1 r2) := by
  intro s₁ s2 hrc μ s₁' htr
  rcases hrc with ⟨sb, hr1, hr2⟩
  obtain ⟨s₁'', h1'tr, h1'⟩ := h1 hr1 μ s₁' htr
  obtain ⟨s2'', h2'tr, h2'⟩ := h2 hr2 μ s₁'' h1'tr
  exact ⟨s2'', h2'tr, s₁'', h1', h2'⟩

/-- An infinite execution separates the states and the labels into two ω-sequences. -/
def OmegaExecution (lts : LTS State Label)
    (ss : ωSequence State) (μs : ωSequence Label) : Prop :=
  ∀ i, lts.Tr (ss i) (μs i) (ss (i + 1))

end LTS
end Veil.CSLib
