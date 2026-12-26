import Veil

/-! Fairness distinguishes the toggle from the idle action. Without it
a run can keep the bit false by taking only idle steps. -/

set_option veil.deferVCGeneration true

veil module Pulse
individual bit : Bool
#gen_state
after_init { bit := false }
action toggle { bit := !bit }
action idle { bit := bit }

temporal (only := check) [eventuallyFair] 𝒲ℱ toggle → ◇ ⌜ bit ⌝
temporal (only := check) [eventuallyBit] ◇ ⌜ bit ⌝
#gen_spec
#temporal_check assembly {}
end Pulse
