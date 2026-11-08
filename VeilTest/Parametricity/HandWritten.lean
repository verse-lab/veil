module

public import Veil
public import Veil.Frontend.DSL.Action.Semantics.Parametricity

set_option linter.unusedVariables false

veil module HandWritten

type node
relation r : node → node → Bool
individual x : node
immutable function f : node → Nat

#gen_state

/-! Per-module infrastructure, by hand: the abstraction of the state and writing a field. -/

section
variable {node : Type} {χ : State.Label → Type}
  [χ_rep : ∀ f, FieldRepresentation (State.Label.toDomain node f) (State.Label.toCodomain node f) (χ f)]

def State.abstract (st : State χ) : State (FieldAbstractType node) :=
  { r := (χ_rep State.Label.r).get st.r, x := (χ_rep State.Label.x).get st.x }

def State.setField (f : State.Label) (pat : FieldUpdatePat (State.Label.toDomain node f))
    (v : CanonicalField (State.Label.toDomain node f) (State.Label.toCodomain node f))
    (st : State χ) : State χ :=
  match f, pat, v with
  | .r, pat, v => { st with r := (χ_rep State.Label.r).setSingle pat v st.r }
  | .x, pat, v => { st with x := (χ_rep State.Label.x).setSingle pat v st.x }

end

theorem State.abstract_abstract {node : Type} [DecidableEq node] (st : State (FieldAbstractType node)) :
    State.abstract (χ_rep := instAbstractFieldRepresentation node) st = st := rfl

theorem State.abstract_setField {node : Type} [DecidableEq node] {χ : State.Label → Type}
    [χ_rep : ∀ f, FieldRepresentation (State.Label.toDomain node f) (State.Label.toCodomain node f) (χ f)]
    [χ_rep_lawful : ∀ f, LawfulFieldRepresentation (State.Label.toDomain node f) (State.Label.toCodomain node f) (χ f) (χ_rep f)]
    (f : State.Label) (pat : FieldUpdatePat (State.Label.toDomain node f))
    (v : CanonicalField (State.Label.toDomain node f) (State.Label.toCodomain node f)) (st : State χ) :
    State.abstract (State.setField f pat v st) =
      State.setField (χ_rep := instAbstractFieldRepresentation node) f pat v (State.abstract st) := by
  cases f
  · simp only [State.abstract, State.setField]
    rw [(χ_rep_lawful State.Label.r).get_setSingle (inferInstance, inferInstance, ())]
    rfl
  · simp only [State.abstract, State.setField]
    rw [(χ_rep_lawful State.Label.x).get_setSingle ()]
    rfl

/-! An action, written generically by hand. -/

def act.do (mode : Mode) {node : Type} [DecidableEq node] [Inhabited node] {m : Type → Type}
    [MonadReaderOf (Theory node) m] [MonadLocal (State (FieldAbstractType node)) m]
    [MonadFields State.Label (State.Label.toDomain node) (State.Label.toCodomain node) m] [MonadAssert m]
    (n k : node) : NonDetT m Unit := do
  let th ← (read : NonDetT m (Theory node))
  let st ← liftM (MonadLocal.getLocal (m := m) (Sa := State (FieldAbstractType node)))
  requireOp mode (st.r n k = true) 1
  let st ← liftM (MonadLocal.getLocal (m := m) (Sa := State (FieldAbstractType node)))
  let pat : FieldUpdatePat (State.Label.toDomain node State.Label.r) := (some n, some k, ())
  let v : CanonicalField (State.Label.toDomain node State.Label.r) (State.Label.toCodomain node State.Label.r) :=
    fun _ _ => false
  liftM (MonadFields.setField (m := m) (L := State.Label) (Dom := State.Label.toDomain node)
    (Cod := State.Label.toCodomain node) State.Label.r pat v)
  let st ← liftM (MonadLocal.getLocal (m := m) (Sa := State (FieldAbstractType node)))
  if th.f n > 3 then
    let y ← VeilM.pickSuchThat node (fun y => st.r y n = false)
    let pat : FieldUpdatePat (State.Label.toDomain node State.Label.x) := ()
    let v : CanonicalField (State.Label.toDomain node State.Label.x) (State.Label.toCodomain node State.Label.x) := y
    liftM (MonadFields.setField (m := m) (L := State.Label) (Dom := State.Label.toDomain node)
      (Cod := State.Label.toCodomain node) State.Label.x pat v)
  let st ← liftM (MonadLocal.getLocal (m := m) (Sa := State (FieldAbstractType node)))
  assertOp (st.x = n ∨ th.f n > 3) 2

open Tapas.Parametricity in
derive_parametric act.do (repr := m)

/--
info: 'HandWritten.act.do.parametric' does not depend on any axioms
-/
#guard_msgs in
#print axioms act.do.parametric

/-! Instantiate at a concrete and the abstract environment, and get the WP equation. -/

open PartialCorrectness DemonicChoice in
example {node : Type} [DecidableEq node] [Inhabited node] {ρ σ : Type} {χ : State.Label → Type}
    [χ_rep : ∀ f, FieldRepresentation (State.Label.toDomain node f) (State.Label.toCodomain node f) (χ f)]
    [χ_rep_lawful : ∀ f, LawfulFieldRepresentation (State.Label.toDomain node f) (State.Label.toCodomain node f) (χ f) (χ_rep f)]
    [σ_sub : IsSubStateOf (State χ) σ] [ρ_sub : IsSubReaderOf (Theory node) ρ]
    (hd : Int → Prop) [IsHandler hd] (n k : node)
    (post : RProp Unit (Theory node) (State (FieldAbstractType node))) (r : ρ) (s : σ) :
    wp (@act.do .external node _ _ (VeilExecM .external ρ σ) _
          (VeilExecM.monadLocal (State.abstract (χ_rep := χ_rep)))
          (VeilExecM.monadFields (State.setField (χ_rep := χ_rep))) _ n k)
        (fun a r' s' => post a (readFrom r') (State.abstract (getFrom s'))) r s =
      wp (@act.do .external node _ _ (VeilExecM .external (Theory node) (State (FieldAbstractType node))) _
          (VeilExecM.monadLocal (State.abstract (χ_rep := instAbstractFieldRepresentation node)))
          (VeilExecM.monadFields (State.setField (χ_rep := instAbstractFieldRepresentation node))) _ n k)
        post (readFrom r) (State.abstract (getFrom s)) := by
  apply NonDetT.Rel.wp_eq hd
  exact @act.do.parametric .external node _ _ _ _ (WpRel hd (State.abstract (χ_rep := χ_rep)))
    _ _ (MonadReaderOf.rel_wp hd _)
    (VeilExecM.monadLocal (State.abstract (χ_rep := χ_rep)))
    (VeilExecM.monadLocal (State.abstract (χ_rep := instAbstractFieldRepresentation node)))
    (MonadLocal.rel_wp hd _ _ State.abstract_abstract)
    (VeilExecM.monadFields (State.setField (χ_rep := χ_rep)))
    (VeilExecM.monadFields (State.setField (χ_rep := instAbstractFieldRepresentation node)))
    (MonadFields.rel_of_commute hd _ _ _ State.abstract_setField)
    _ _ (MonadAssert.rel_wp hd _) n k

end HandWritten
