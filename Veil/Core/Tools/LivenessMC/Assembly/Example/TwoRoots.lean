module

public import Veil

/-! A different owner can reuse Pulse's exact action binary and proofs.
Both bit values are initial. Only the true one violates the property. -/

set_option veil.deferVCGeneration true

veil module TwoRoots
individual bit : Bool
#gen_state
after_init {
  let b ← pick Bool
  bit := b
}
action toggle { bit := !bit }
action idle { bit := bit }
temporal (only := check) [startsFalse] ⌜ ¬ bit ⌝
#gen_spec
#temporal_check [startsFalse] assembly {} as both

#guard both.system.initStates.length == 2
#guard match both.check with
  | .ok [(`startsFalse, .nonEmpty stem loop)] =>
      ((stem ++ loop).head?.map (·.bit)) == some true
  | _ => false
end TwoRoots
