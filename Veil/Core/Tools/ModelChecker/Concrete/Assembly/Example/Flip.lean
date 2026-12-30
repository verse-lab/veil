import Veil

/-! One expansion discovers the state with `bit = true`. The next expansion
reports a violation of `clear` with a one-step trace labelled `toggle`. -/

set_option veil.deferVCGeneration true

veil module Flip

individual bit : Bool

#gen_state

after_init { bit := false }

action toggle { bit := !bit }

safety [clear] bit = false

#gen_spec
#model_check assembly {}

end Flip
