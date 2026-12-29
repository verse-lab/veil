module

public import Veil

veil module GroupedTemporalNarrowing

individual x : Nat
after_init { x := 0 }

open Lean in
local macro "idle_actions" : command => do
  let cmds ← (Array.range 299).mapM fun i => do
    let name := mkIdent (.mkSimple s!"idle{i}")
    `(command| action $name:ident { pure () })
  return ⟨mkNullNode (cmds.map (·.raw))⟩

idle_actions
action advance (n : Fin 3) { x := x + n.val }

temporal (only := verify) [monotone] ∀ k : Nat, □ (⌜ k ≤ x ⌝ → ◯ ⌜ k ≤ x ⌝)
temporal (only := verify) [unchangedWithoutAdvance]
  ∀ k : Nat, □ ((⌜ x = k ⌝ ∧ ¬ ⟨advance⟩) → ◯ ⌜ x = k ⌝)
#gen_spec

prove_temporal_by [monotone]
  tclear hInit hInv
  tintro k
  tmonotone
  unveil_temporal
  grind

-- This proof requires removing the final, parameterized action.
prove_temporal_by [unchangedWithoutAdvance]
  tclear hInit hInv
  tintro k
  tmonotone
  unveil_temporal
  grind

end GroupedTemporalNarrowing
