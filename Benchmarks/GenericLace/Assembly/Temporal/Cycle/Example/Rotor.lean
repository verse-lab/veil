import Veil

/-! The phase alternates forever. Either setting of ready can be initial.
The phase must become high, but it can keep cycling with ready false. -/

set_option veil.deferVCGeneration true

veil module Rotor
individual phase : Bool
individual ready : Bool
#gen_state
after_init {
  phase := false
  let r ← pick Bool
  ready := r
}
action tick { phase := !phase }

temporal (only := check) [high] ◇ ⌜ phase ⌝
temporal (only := check) [readyHigh] ◇ ⌜ ready ∧ phase ⌝
#gen_spec
#temporal_check assembly {}
end Rotor
