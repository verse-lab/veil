module

public import Veil

/-! # The abstraction of a module's state

`#gen_state` defines `State.__veil_abstract`, which reads each mutable field of a concrete state
through the field representation `χ_rep`. -/

set_option linter.unusedVariables false

veil module StateAbstraction

type node
param n : Nat

relation r : node → Fin (n + 1) → Bool
function f : node → node
individual x : node
immutable function w : node → Nat

#gen_state

/-- It reads each mutable field through its representation. -/
example {node : Type} {n : Nat} {χ : State.Label → Type}
    [χ_rep : ∀ l, FieldRepresentation (State.Label.toDomain node n l)
      (State.Label.toCodomain node n l) (χ l)]
    (st : State χ) :
    State.__veil_abstract st =
      { r := (χ_rep .r).get st.r, f := (χ_rep .f).get st.f, x := (χ_rep .x).get st.x } := rfl

/-- At the canonical representation, it is the identity. -/
example {node : Type} [DecidableEq node] {n : Nat} (st : State (FieldAbstractType node n)) :
    State.__veil_abstract (χ_rep := instAbstractFieldRepresentation node n) st = st := rfl

end StateAbstraction

veil module NoMutableState

type node
immutable relation adj : node → node → Bool

#gen_state

example {node : Type} {χ : State.Label → Type}
    [χ_rep : ∀ l, FieldRepresentation (State.Label.toDomain node l)
      (State.Label.toCodomain node l) (χ l)]
    (st : State χ) : State.__veil_abstract (χ_rep := χ_rep) st = {} := rfl

end NoMutableState
