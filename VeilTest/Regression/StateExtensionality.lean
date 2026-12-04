module

public import Veil
meta import Lean

veil module StateExtensionality

individual flag : Bool
individual count : Nat
#gen_state

-- Both extensionality theorems reuse constructor injectivity for generated states.
open Lean Elab Command in
run_cmd liftTermElabM do
  for name in [``State.ext, ``State.ext_iff] do
    let some proof := (← getConstInfo name).value? (allowOpaque := true)
      | throwError "{name} is missing its proof"
    unless proof.getUsedConstants.contains ``State.mk.injEq do
      throwError "{name} did not use constructor injectivity"

example {χ : State.Label → Type} {a b : State χ}
    (hf : a.flag = b.flag) (hc : a.count = b.count) : a = b := by
  ext
  · exact hf
  · exact hc

example {χ : State.Label → Type} {a b : State χ} :
    a = b ↔ a.flag = b.flag ∧ a.count = b.count := State.ext_iff

end StateExtensionality

veil module EmptyStateExtensionality
#gen_state

example {χ : State.Label → Type} (a b : State χ) : a = b := by ext

end EmptyStateExtensionality
