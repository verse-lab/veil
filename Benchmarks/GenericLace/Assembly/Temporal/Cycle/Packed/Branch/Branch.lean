import Veil

/-! The bit can toggle or stay put. Staying put forever witnesses failure. -/

set_option veil.deferVCGeneration true

veil module Branch
individual bit : Bool
#gen_state
after_init { bit := false }
action toggle { bit := !bit }
action idle { bit := bit }

temporal (only := check) [eventuallyBit] ◇ ⌜ bit ⌝
#gen_spec
#temporal_check assembly {}
end Branch
