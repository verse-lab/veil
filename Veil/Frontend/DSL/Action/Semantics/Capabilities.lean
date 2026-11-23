module

public import Veil.Frontend.DSL.Action.Semantics.WP
public import Veil.Frontend.DSL.State.Interface

@[expose] public section

/-!
# Actions over an abstract monad

An action is elaborated once, as a program `act.do` of type `NonDetT m α` for an abstract monad
`m`. Its choices are those of `NonDetT` itself, and
everything else it does goes through the following capabilities of `m`:

- reading the background theory, `MonadReader Theory m`; its `outParam` lets a call infer the
  module's parameters from `m`;
- reading the module's mutable state in canonical form, `MonadLocal`;
- writing one mutable field, with an update pattern and a value in canonical form, `MonadFields`;
- failing an assertion, `MonadAssert`.

The concrete state representation `χ` appears only in the capability instances
`VeilExecM.monadLocal` and `VeilExecM.monadFields` at `VeilExecM`. When instantiated at `VeilExecM`,
`act.do` receives these instances as capability arguments. That the meaning of an action does not
depend on `χ` is then a parametricity property of `act.do` (`Semantics/Parametricity.lean`).

The instances at `VeilExecM` are stated for the monad `VeilExecM` stands for, which does not
mention the mode: an instance is then the same term whichever mode it is used at.
-/

namespace Veil

/-! ## Capabilities -/

/-- Capability for reading a module's mutable state in canonical form `Sa`. -/
class MonadLocal (Sa : Type) (m : Type → Type) where
  /-- Read the module's mutable state in canonical form `Sa`. -/
  getLocal : m Sa

/-- Capability for updating a module's mutable fields using canonical values. -/
class MonadFields (L : Type) (Dom : L → List Type) (Cod : L → Type) (m : Type → Type) where
  /-- `setField f pat v` overwrites the entries of `f` matched by `pat` with the corresponding
  entries of `v`. -/
  setField : (f : L) → FieldUpdatePat (Dom f) → CanonicalField (Dom f) (Cod f) → m PUnit

/-- Capability for checking assertions and reporting failures. -/
class MonadAssert (m : Type → Type) where
  /-- Throw the exception `ex` unless `p` holds. -/
  assert : (p : Prop) → [Decidable p] → ExId → m PUnit
  /-- Return a value carrying a proof of `p`, or throw the exception `ex` if `p` does not hold. -/
  assertSubtype : (p : Prop) → [Decidable p] → ExId → m (NonDetT.Holds p)

/-! ## Statements

The statements of an action that go through a capability. The mode of the action is an ordinary
argument here, since the monad does not carry it. -/

section Statements

variable {m : Type → Type}

/-- Semantics of `assert p`: check `p` and report a failed assertion as `ex`. -/
def assertOp [MonadAssert m] (p : Prop) [Decidable p] (ex : ExId) : NonDetT m Unit :=
  liftM (MonadAssert.assert (m := m) p ex)

/-- Semantics of `assert h : p`: check `p` and return a value carrying its proof.
Report a failed assertion as `ex`. -/
def assertSubtypeOp [MonadAssert m] (p : Prop) [Decidable p] (ex : ExId) :
    NonDetT m (NonDetT.Holds p) :=
  liftM (MonadAssert.assertSubtype (m := m) p ex)

/-- Semantics of `require p`: check `p` in internal mode and assume it in external mode. -/
def requireOp [MonadAssert m] (mode : Mode) (p : Prop) [Decidable p] (ex : ExId) : NonDetT m Unit :=
  match mode with
  | .internal => assertOp p ex
  | .external => VeilM.assume p

/-- Semantics of `require h : p`: check `p` in internal mode and assume it in external mode.
Return a value carrying a proof of `p` in either mode. -/
def requireSubtypeOp [MonadAssert m] (mode : Mode) (p : Prop) [Decidable p] (ex : ExId) :
    NonDetT m (NonDetT.Holds p) :=
  match mode with
  | .internal => assertSubtypeOp p ex
  | .external => VeilM.assumeSubtype p

/-! An action is only ever used at a constructor of `Mode`, where `require` is one of the other
statements. -/

theorem requireOp_internal [MonadAssert m] (p : Prop) [Decidable p] (ex : ExId) :
    requireOp (m := m) .internal p ex = assertOp p ex := rfl

theorem requireOp_external [MonadAssert m] (p : Prop) [Decidable p] (ex : ExId) :
    requireOp (m := m) .external p ex = VeilM.assume p := rfl

theorem requireSubtypeOp_internal [MonadAssert m] (p : Prop) [Decidable p] (ex : ExId) :
    requireSubtypeOp (m := m) .internal p ex = assertSubtypeOp p ex := rfl

theorem requireSubtypeOp_external [MonadAssert m] (p : Prop) [Decidable p] (ex : ExId) :
    requireSubtypeOp (m := m) .external p ex = VeilM.assumeSubtype p := rfl

end Statements

/-! ## The capabilities at `VeilExecM` -/

section VeilExecM

variable {ρ σ : Type}

-- NOTE: This can also be obtained through lifting, but anyway
instance instMonadAssertVeilExecM : MonadAssert (ReaderT ρ (ExceptT ExId (StateT σ DivM))) where
  assert p _ ex := VeilExecM.assert (m := .internal) p ex
  assertSubtype p _ ex := VeilExecM.assertSubtype (m := .internal) p ex

/-- Provide `MonadLocal` for `VeilExecM` by reading the module's sub-state `Sc` from `σ` and
converting it to canonical form `Sa` with `abs`. -/
@[instance_reducible]
def VeilExecM.monadLocal {Sc Sa : Type} [IsSubStateOf Sc σ] (abs : Sc → Sa) :
    MonadLocal Sa (ReaderT ρ (ExceptT ExId (StateT σ DivM))) where
  getLocal := abs <$> getThe Sc

/-- Provide `MonadFields` for `VeilExecM` by applying `set` to the module's sub-state `Sc`
within `σ`. -/
@[instance_reducible]
def VeilExecM.monadFields {Sc L : Type} {Dom : L → List Type} {Cod : L → Type} [IsSubStateOf Sc σ]
    -- NOTE: `Sc` is abstract here. The module generator knows the `State` structure and
    -- its fields when it supplies `set`, so it can use `{ st with ... }` to update a field.
    (set : (f : L) → FieldUpdatePat (Dom f) → CanonicalField (Dom f) (Cod f) → Sc → Sc) :
    MonadFields L Dom Cod (ReaderT ρ (ExceptT ExId (StateT σ DivM))) where
  setField f pat v := modifyThe Sc (set f pat v)

end VeilExecM

/-! ## Weakest preconditions -/

section WP

open Loom.Order
open scoped Loom.Order
open PartialCorrectness DemonicChoice

variable (hd : ExId -> Prop) [IsHandler hd]
variable {m : Mode} {ρ σ α : Type}

@[wpSimp ↓]
theorem VeilM.wp_assertOp (p : Prop) {_ : Decidable p} (ex : ExId)
    (post : RProp Unit ρ σ) (r : ρ) (s : σ) :
    wp (assertOp p ex : VeilM m ρ σ Unit) post r s = if p then post () r s else hd ex :=
  VeilM.wp_assert hd p ex post r s

@[wpSimp ↓]
theorem VeilM.wp_assertSubtypeOp (p : Prop) {_ : Decidable p} (ex : ExId)
    (post : RProp (NonDetT.Holds p) ρ σ) (r : ρ) (s : σ) :
    wp (assertSubtypeOp p ex : VeilM m ρ σ (NonDetT.Holds p)) post r s =
      if h : p then post ⟨.unit, h⟩ r s else hd ex :=
  VeilM.wp_assertSubtype hd p ex post r s

@[wpSimp ↓]
theorem VeilM.wp_getLocal {Sc Sa : Type} [IsSubStateOf Sc σ] (abs : Sc → Sa)
    (post : RProp Sa ρ σ) (r : ρ) (s : σ) :
    wp (liftM (@MonadLocal.getLocal Sa _ (VeilExecM.monadLocal (ρ := ρ) (σ := σ) abs)) : VeilM m ρ σ Sa)
      post r s = post (abs (getFrom s)) r s := by
  rfl

/-- Reading the theory in a parametric action: at its monad, then lifted (`elabTheoryOpen`). -/
@[wpSimp ↓]
theorem VeilM.wp_liftRead {ρₛ : Type} {_ : IsSubReaderOf ρₛ ρ} (post : RProp ρₛ ρ σ) (r : ρ) (s : σ) :
    wp (liftM (MonadReader.read : VeilExecM m ρ σ ρₛ) : VeilM m ρ σ ρₛ) post r s =
      post (readFrom r) r s := by rfl

@[wpSimp ↓]
theorem VeilM.wp_setField {Sc L : Type} {Dom : L → List Type} {Cod : L → Type} [IsSubStateOf Sc σ]
    (set : (f : L) → FieldUpdatePat (Dom f) → CanonicalField (Dom f) (Cod f) → Sc → Sc)
    (f : L) (pat : FieldUpdatePat (Dom f)) (v : CanonicalField (Dom f) (Cod f))
    (post : RProp PUnit ρ σ) (r : ρ) (s : σ) :
    wp (liftM (@MonadFields.setField L Dom Cod _ (VeilExecM.monadFields (ρ := ρ) (σ := σ) set) f pat v) :
        VeilM m ρ σ PUnit) post r s =
      post .unit r (setIn (set f pat v (getFrom s)) s) := by
  rfl

end WP

end Veil
