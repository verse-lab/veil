module

public import Veil
public import Veil.Frontend.DSL.Action.Semantics.Capabilities

/-! # Per-module infrastructure of parametric actions -/

set_option veil.parametricActions true
set_option linter.unusedVariables false

/-! ## Relations, functions and individuals, mutable and immutable -/

veil module Shapes

type node
type value

relation r : node → node → Bool
relation r3 : node → value → node → Bool
relation q (n : node) (v : value)
function f : node → value
function g : node → node → Nat
individual leader : node
individual flag : Bool
individual X : Bool
immutable relation adj : node → node → Bool
immutable function weight : node → Nat

#gen_state

section
open Veil

variable {node value : Type} {ρ σ : Type} {χ : State.Label → Type}
  [χ_rep : ∀ l, FieldRepresentation (State.Label.toDomain node value l)
    (State.Label.toCodomain node value l) (χ l)]
  [IsSubStateOf (State χ) σ]

/-- It writes the field of the label through its representation, and no other field. -/
example (pat : FieldUpdatePat (State.Label.toDomain node value .r3))
    (v : CanonicalField (State.Label.toDomain node value .r3)
      (State.Label.toCodomain node value .r3)) (st : State χ) :
    State.__veil_setField .r3 pat v st = { st with r3 := (χ_rep .r3).setSingle pat v st.r3 } :=
  rfl

example (pat : FieldUpdatePat (State.Label.toDomain node value .leader))
    (v : CanonicalField (State.Label.toDomain node value .leader)
      (State.Label.toCodomain node value .leader)) (st : State χ) :
    State.__veil_setField .leader pat v st =
      { st with leader := (χ_rep .leader).setSingle pat v st.leader } :=
  rfl

/-- Instance synthesis finds the state capabilities at the concrete environment. -/
example (mode : Mode) :
    (inferInstance : MonadLocal (State (FieldAbstractType node value)) (VeilExecM mode ρ σ)) =
      VeilExecM.monadLocal (State.__veil_abstract (χ_rep := χ_rep)) := rfl

example (mode : Mode) :
    (inferInstance : MonadFields State.Label (State.Label.toDomain node value)
      (State.Label.toCodomain node value) (VeilExecM mode ρ σ)) =
      VeilExecM.monadFields (State.__veil_setField (χ_rep := χ_rep)) := rfl

end

/-- … and at the canonical one. -/
example {node value : Type} [DecidableEq node] [DecidableEq value] (mode : Mode) :
    MonadLocal (State (FieldAbstractType node value))
      (VeilExecM mode (Theory node value) (State (FieldAbstractType node value))) := inferInstance

end Shapes

/-! ## User parameters and `instantiate` assumptions -/

veil module WithParams

type node
param n : Nat
type color
param m : Fin (n + 1)

instantiate tot : TotalOrder node

function counter : node → Nat
relation palette : node → color → Fin (n + 1) → Bool
individual chosen : Fin (n + 1)

#gen_state

section
open Veil

variable {node : Type} {n : Nat} {color : Type} {m : Fin (n + 1)} {ρ σ : Type}
  {χ : State.Label → Type}
  [χ_rep : ∀ l, FieldRepresentation (State.Label.toDomain node n color m l)
    (State.Label.toCodomain node n color m l) (χ l)]
  [IsSubStateOf (State χ) σ]

example (pat : FieldUpdatePat (State.Label.toDomain node n color m .palette))
    (v : CanonicalField (State.Label.toDomain node n color m .palette)
      (State.Label.toCodomain node n color m .palette)) (st : State χ) :
    State.__veil_setField .palette pat v st =
      { st with palette := (χ_rep .palette).setSingle pat v st.palette } :=
  rfl

example (mode : Mode) :
    (inferInstance : MonadLocal (State (FieldAbstractType node n color m)) (VeilExecM mode ρ σ)) =
      VeilExecM.monadLocal (State.__veil_abstract (χ_rep := χ_rep)) := rfl

example (mode : Mode) :
    (inferInstance : MonadFields State.Label (State.Label.toDomain node n color m)
      (State.Label.toCodomain node n color m) (VeilExecM mode ρ σ)) =
      VeilExecM.monadFields (State.__veil_setField (χ_rep := χ_rep)) := rfl

end

end WithParams

/-! ## Enumerations -/

veil module WithEnum

enum phase = {idle, busy, done}
type node

individual p : phase
function status : node → phase
relation at_phase : node → phase → Bool

#gen_state

#guard_msgs (drop info) in
#check @State.__veil_setField

#guard_msgs (drop info) in
#check @State.__veil_monadLocal

#guard_msgs (drop info) in
#check @State.__veil_monadFields

end WithEnum

/-! ## No sorts -/

veil module NoSorts

set_option veil.warnHybridFields false

individual counter : Nat
relation seen : Nat → Bool
function last : Nat → Nat

#gen_state

#guard_msgs (drop info) in
#check @State.__veil_setField

#guard_msgs (drop info) in
#check @State.__veil_monadLocal

#guard_msgs (drop info) in
#check @State.__veil_monadFields

end NoSorts

/-! ## No mutable state -/

veil module NoMutable

type node
immutable relation adj : node → node → Bool
immutable individual root : node

#gen_state

#guard_msgs (drop info) in
#check @State.__veil_setField

#guard_msgs (drop info) in
#check @State.__veil_monadLocal

#guard_msgs (drop info) in
#check @State.__veil_monadFields

end NoMutable

/-! ## A field named `none` -/

veil module FieldNamedNone

type value
individual none : value
relation r (n : value) (m : value)

#gen_state

#guard_msgs (drop info) in
#check @State.__veil_setField

#guard_msgs (drop info) in
#check @State.__veil_monadLocal

#guard_msgs (drop info) in
#check @State.__veil_monadFields

end FieldNamedNone

/-! ## Sorts named like the binders of the generated definition -/

veil module BinderNames

type v
type pat
type f

relation r : v → pat → Bool
function g : f → v
individual x : pat

#gen_state

#guard_msgs (drop info) in
#check @State.__veil_setField

#guard_msgs (drop info) in
#check @State.__veil_monadLocal

#guard_msgs (drop info) in
#check @State.__veil_monadFields

end BinderNames
