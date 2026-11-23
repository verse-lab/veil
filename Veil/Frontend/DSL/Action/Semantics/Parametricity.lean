module

public import Veil.Frontend.DSL.Action.Semantics.Capabilities
public import Tapas

@[expose] public section

/-!
# Representation independence of actions, by parametricity

`act.do` is a program `NonDetT m α` over an abstract monad `m` with the capabilities of
`Semantics/Capabilities.lean`. Tapas's `derive_parametric` proves that it is related to itself,
`NonDetT.Rel R (act.do … (m := m) …) (act.do … (m := m') …)`, at any two interpretations of `m`
whose capabilities are related by `R`. This file supplies the pieces of that argument that do not
depend on a module:

- the relator `NonDetT.Rel`, and the translation rules for `bind`, the choices of `NonDetT`, and
  the statements of `Capabilities.lean`;
- the relation `WpRel` between two instantiations of `m` at `VeilExecM`: equal weakest
  preconditions for the postconditions that only see the theory and the abstraction of the
  module's state;
- `NonDetT.Rel.wp_eq`, which lifts `WpRel` from the capabilities to whole actions, and its
  consequence for the derived transition relations, `NonDetT.Rel.toTransitionDerived`.

A module supplies the proofs that its capabilities are related by `WpRel`; for the state, this is
`Veil.MonadFields.rel_of_commute` applied to the fact that abstracting the state commutes with
writing a field.
-/

open Tapas.LogicalRelation Tapas.Parametricity

/-! ## The relator of `NonDetT` -/

/-- Trees of the same shape whose `vis` payloads are related by `R`. -/
inductive NonDetT.Rel {m m' : Type → Type} (R : ∀ ⦃α⦄, m α → m' α → Prop) :
    ∀ {α : Type}, NonDetT m α → NonDetT m' α → Prop
  | pure {α} (a : α) : Rel R (.pure a) (.pure a)
  | vis {α β} {x : m β} {x' : m' β} {f : β → NonDetT m α} {f' : β → NonDetT m' α} :
      R x x' → (∀ b, Rel R (f b) (f' b)) → Rel R (.vis x f) (.vis x' f')
  | pickCont {α} (τ : Type) (p : τ → Prop) {f : τ → NonDetT m α} {f' : τ → NonDetT m' α} :
      (∀ t, Rel R (f t) (f' t)) → Rel R (.pickCont τ p f) (.pickCont τ p f')

attribute [relator] NonDetT.Rel

namespace NonDetT.Rel

variable {m m' : Type → Type} {R : ∀ ⦃α⦄, m α → m' α → Prop}

/-! ### Translation rules

Constructors are handled by the constructors of `Rel`, and `liftM` reduces to `vis`. The rules
below cover the definitions proof search does not unfold. -/

@[parametric] theorem bind_rel {α β : Type} {x : NonDetT m α} {x' : NonDetT m' α}
    {f : α → NonDetT m β} {f' : α → NonDetT m' β}
    (hx : Rel R x x') (hf : ∀ a, Rel R (f a) (f' a)) : Rel R (x.bind f) (x'.bind f') := by
  induction hx with
  | pure a => exact hf a
  | vis hx _ ih => exact .vis hx fun b => ih b
  | pickCont τ p _ ih => exact .pickCont τ p fun t => ih t

@[parametric] theorem pick_rel (τ : Type) :
    Rel R (NonDetT.pick τ : NonDetT m τ) (NonDetT.pick τ : NonDetT m' τ) :=
  .pickCont _ _ fun t => .pure t
/-
@[parametric] theorem pickSuchThat_rel (τ : Type) (p : τ → Prop) :
    Rel R (NonDetT.pickSuchThat τ p : NonDetT m τ) (NonDetT.pickSuchThat τ p : NonDetT m' τ) :=
  .pickCont _ _ fun t => .pure t
-/
@[parametric] theorem assume_rel (p : Prop) :
    Rel R (NonDetT.assume p : NonDetT m PUnit) (NonDetT.assume p : NonDetT m' PUnit) :=
  .pickCont _ _ fun _ => .pure _

end NonDetT.Rel

namespace Veil

derive_effect_rel MonadLocal
derive_effect_rel MonadFields
derive_effect_rel MonadAssert

section Rules

variable {m m' : Type → Type} {R : ∀ ⦃α⦄, m α → m' α → Prop}

@[parametric] theorem VeilM.pickSuchThat_rel (τ : Type) (p : τ → Prop) [∀ x, Decidable (p x)]
    (name : Option String) :
    NonDetT.Rel R (VeilM.pickSuchThat (n := m) τ p name) (VeilM.pickSuchThat (n := m') τ p name) :=
  .pickCont _ _ fun t => .pure t

@[parametric] theorem VeilM.pickSubtype_rel (τ : Type) (p : τ → Prop) [∀ x, Decidable (p x)]
    (name : Option String) :
    NonDetT.Rel R (VeilM.pickSubtype (n := m) τ p name) (VeilM.pickSubtype (n := m') τ p name) :=
  .pickCont _ _ fun t => .pure t

variable [MonadAssert m] [MonadAssert m']

@[parametric] theorem assertOp_rel (h : MonadAssert.Rel R) (p : Prop) [Decidable p] (ex : ExId) :
    NonDetT.Rel R (assertOp (m := m) p ex) (assertOp (m := m') p ex) :=
  .vis (h.assert p ex) fun _ => .pure _

@[parametric] theorem assertSubtypeOp_rel (h : MonadAssert.Rel R) (p : Prop) [Decidable p] (ex : ExId) :
    NonDetT.Rel R (assertSubtypeOp (m := m) p ex) (assertSubtypeOp (m := m') p ex) :=
  .vis (h.assertSubtype p ex) fun _ => .pure _

@[parametric] theorem requireOp_rel (h : MonadAssert.Rel R) (mode : Mode) (p : Prop) [Decidable p]
    (ex : ExId) : NonDetT.Rel R (requireOp (m := m) mode p ex) (requireOp (m := m') mode p ex) := by
  cases mode
  · exact assertOp_rel h p ex
  · exact .pickCont _ _ fun t => .pure t

@[parametric] theorem requireSubtypeOp_rel (h : MonadAssert.Rel R) (mode : Mode) (p : Prop)
    [Decidable p] (ex : ExId) :
    NonDetT.Rel R (requireSubtypeOp (m := m) mode p ex) (requireSubtypeOp (m := m') mode p ex) := by
  cases mode
  · exact assertSubtypeOp_rel h p ex
  · exact .pickCont _ _ fun t => .pure t

end Rules

/-! ## Weakest preconditions through an abstraction -/

section WP

open Loom.Order
open scoped Loom.Order
open PartialCorrectness DemonicChoice

variable (hd : ExId → Prop) [IsHandler hd]
variable {mode : Mode} {ρ σ ρa σa Sc : Type} [IsSubReaderOf ρa ρ] [IsSubStateOf Sc σ]

/-- Two computations, over the environments `(ρ, σ)` and `(ρa, σa)`, with the same weakest
precondition for every postcondition that only sees the theory `readFrom r` and the abstraction
`abs (getFrom s)` of the state. -/
def WpRel (abs : Sc → σa) : ∀ ⦃α : Type⦄, VeilExecM mode ρ σ α → VeilExecM mode ρa σa α → Prop :=
  fun _ x y => ∀ (post : RProp _ ρa σa) (r : ρ) (s : σ),
    wp x (fun a r' s' => post a (readFrom r') (abs (getFrom s'))) r s =
      wp y post (readFrom r) (abs (getFrom s))

/-- Related actions have the same weakest preconditions for the postconditions that only see the
theory and the abstraction of the state. -/
theorem NonDetT.Rel.wp_eq {abs : Sc → σa} {α : Type} {t : VeilM mode ρ σ α} {t' : VeilM mode ρa σa α}
    (h : NonDetT.Rel (WpRel hd abs) t t') (post : RProp α ρa σa) (r : ρ) (s : σ) :
    wp t (fun a r' s' => post a (readFrom r') (abs (getFrom s'))) r s =
      wp t' post (readFrom r) (abs (getFrom s)) := by
  induction h generalizing r s with
  | pure a => simp only [NonDetT.wp_pure]
  | vis hx hf ih =>
    rename_i f f'
    simp only [NonDetT.wp_vis]
    have : (fun b => wp (f b) fun a r' s' => post a (readFrom r') (abs (getFrom s'))) =
        fun b r' s' => wp (f' b) post (readFrom r') (abs (getFrom s')) :=
      funext fun b => funext fun r' => funext fun s' => ih b r' s'
    rw [this]
    exact hx (fun b => wp (f' b) post) r s
  | pickCont τ p _ ih =>
    simp [NonDetT.wp_pickCont, loomLogicSimp, ih]

/-- The equation of `wp_local_eq`: for related actions, a postcondition that factors through the
abstraction of the state. -/
theorem NonDetT.Rel.wp_eq_of_factor {abs : Sc → σa} {α : Type} {t : VeilM mode ρ σ α}
    {t' : VeilM mode ρa σa α} (h : NonDetT.Rel (WpRel hd abs) t t') (post : RProp α ρ σ)
    (postA : RProp α ρa σa) (hpost : ∀ a r s, post a r s = postA a (readFrom r) (abs (getFrom s)))
    (r : ρ) (s : σ) : wp t post r s = wp t' postA (readFrom r) (abs (getFrom s)) := by
  have : post = fun a r' s' => postA a (readFrom r') (abs (getFrom s')) :=
    funext fun a => funext fun r' => funext fun s' => hpost a r' s'
  subst this
  exact NonDetT.Rel.wp_eq hd h postA r s

end WP

section Transition

open Loom.Order
open scoped Loom.Order
open PartialCorrectness DemonicChoice ExceptionAsSuccess

variable {mode : Mode} {ρ σ ρa σa Sc : Type} [IsSubReaderOf ρa ρ] [IsSubStateOf Sc σ]

/-- The transitions of related actions, through the abstraction of the state. -/
theorem NonDetT.Rel.toTransitionDerived {abs : Sc → σa} {α : Type} {t : VeilM mode ρ σ α}
    {t' : VeilM mode ρa σa α} (h : NonDetT.Rel (WpRel (fun _ => True) abs) t t')
    (r₀ : ρ) (s₀ s₁ : σ) :
    t.toTransitionDerived r₀ s₀ s₁ →
      t'.toTransitionDerived (readFrom r₀) (abs (getFrom s₀)) (abs (getFrom s₁)) := by
  unfold VeilM.toTransitionDerived VeilSpecM.toTransitionDerived
  simp only [Loom.Cont.inv, Loom.Order.compl]
  intro ht ht'
  apply ht
  -- The postcondition seen by `t'` is a weakening of the one of `t`, through the abstraction.
  have hwp := NonDetT.Rel.wp_eq (fun _ => True) h
    (fun _ th st => ¬(th = readFrom r₀ ∧ st = abs (getFrom s₁))) r₀ s₀
  rw [← hwp] at ht'
  refine wp_cons t _ _ ?_ r₀ s₀ ht'
  intro a r s hne heq
  exact hne ⟨by rw [heq.1], by rw [heq.2]⟩

/-- The statement of `tr_abstract`, for related actions whose derived transitions are `tr` and
`tr'`. -/
theorem NonDetT.Rel.tr_abstract {abs : Sc → σa} {α : Type} {t : VeilM mode ρ σ α}
    {t' : VeilM mode ρa σa α} (h : NonDetT.Rel (WpRel (fun _ => True) abs) t t')
    {tr : Transition ρ σ} {tr' : Transition ρa σa}
    (htr : t.toTransitionDerived = tr) (htr' : t'.toTransitionDerived = tr') (r₀ : ρ) (s₀ s₁ : σ) :
    tr r₀ s₀ s₁ → tr' (readFrom r₀) (abs (getFrom s₀)) (abs (getFrom s₁)) := by
  subst htr htr'
  exact NonDetT.Rel.toTransitionDerived h r₀ s₀ s₁

end Transition

/-! ## Relating the capabilities at `VeilExecM` -/

section Capabilities

open Loom.Order
open scoped Loom.Order
open PartialCorrectness DemonicChoice

variable (hd : ExId → Prop) [IsHandler hd]
variable {mode : Mode} {ρ σ ρa Sc : Type} [IsSubReaderOf ρa ρ] [IsSubStateOf Sc σ]

/-- Reading the theory is the same in both environments. -/
theorem MonadReaderOf.rel_wp {Sa : Type} (abs : Sc → Sa) :
    MonadReaderOf.Rel (ρ := ρa) (WpRel hd (mode := mode) (ρ := ρ) (σ := σ) (ρa := ρa) (σa := Sa) abs) :=
  MonadReaderOf.Rel.mk _ fun _ _ _ => rfl

/-- Reading the theory through `MonadReader`, the reader capability of parametric actions. -/
theorem MonadReader.rel_wp {Sa : Type} (abs : Sc → Sa) :
    MonadReader.Rel (ρ := ρa) (WpRel hd (mode := mode) (ρ := ρ) (σ := σ) (ρa := ρa) (σa := Sa) abs) :=
  MonadReader.Rel.mk _ fun _ _ _ => rfl

/-- Assertions are the same in both environments. -/
theorem MonadAssert.rel_wp {σa : Type} (abs : Sc → σa) :
    MonadAssert.Rel (WpRel hd (mode := mode) (ρ := ρ) (σ := σ) (ρa := ρa) abs) :=
  MonadAssert.Rel.mk _
    (fun p _ ex post r s => by
      exact (VeilExecM.wp_assert hd (m := .internal) p ex _ r s).trans
        (VeilExecM.wp_assert hd (m := .internal) p ex post _ _).symm)
    (fun p _ ex post r s => by
      exact (VeilExecM.wp_assertSubtype hd (m := .internal) p ex _ r s).trans
        (VeilExecM.wp_assertSubtype hd (m := .internal) p ex post _ _).symm)

/-- Reading the state: the abstract side reads the abstraction itself, unchanged. -/
theorem MonadLocal.rel_wp {Sa : Type} (abs : Sc → Sa) (absA : Sa → Sa) (h : ∀ s, absA s = s) :
    @MonadLocal.Rel Sa _ _ (WpRel hd (mode := mode) (ρ := ρ) (σ := σ) (ρa := ρa) abs)
      (VeilExecM.monadLocal abs) (VeilExecM.monadLocal (σ := Sa) absA) := by
  refine @MonadLocal.Rel.mk _ _ _ _ (VeilExecM.monadLocal abs) (VeilExecM.monadLocal (σ := Sa) absA) ?_
  intro post r s
  show post (abs (getFrom s)) (readFrom r) (abs (getFrom s)) =
    post (absA (abs (getFrom s))) (readFrom r) (abs (getFrom s))
  rw [h]

/-- Writing a field: the abstract side writes the abstraction, which commutes with writing. -/
theorem MonadFields.rel_of_commute {Sa L : Type} {Dom : L → List Type} {Cod : L → Type}
    (abs : Sc → Sa)
    (set : (f : L) → FieldUpdatePat (Dom f) → CanonicalField (Dom f) (Cod f) → Sc → Sc)
    (setA : (f : L) → FieldUpdatePat (Dom f) → CanonicalField (Dom f) (Cod f) → Sa → Sa)
    (h : ∀ f pat v st, abs (set f pat v st) = setA f pat v (abs st)) :
    @MonadFields.Rel L Dom Cod _ _ (WpRel hd (mode := mode) (ρ := ρ) (σ := σ) (ρa := ρa) abs)
      (VeilExecM.monadFields set) (VeilExecM.monadFields (σ := Sa) setA) := by
  refine @MonadFields.Rel.mk _ _ _ _ _ _ (VeilExecM.monadFields set)
    (VeilExecM.monadFields (σ := Sa) setA) ?_
  intro f pat v post r s
  show post .unit (readFrom r) (abs (getFrom (setIn (set f pat v (getFrom s)) s))) =
    post .unit (readFrom r) (setA f pat v (abs (getFrom s)))
  rw [IsSubStateOf.getFrom_setIn_idempotent, h]

end Capabilities

end Veil
