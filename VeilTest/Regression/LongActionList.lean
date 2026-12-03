module

public import Veil

/-! Generating and narrowing `Next.tr_abstract` with a list long enough for
Lean to elaborate it in `let`-bound chunks. -/

veil module LongActionList

individual flag : Bool

after_init { flag := false }

action a1 { flag := !flag }
action a2 { flag := !flag }
action a3 { flag := !flag }
action a4 { flag := !flag }
action a5 { flag := !flag }
action a6 { flag := !flag }
action a7 { flag := !flag }
action a8 { flag := !flag }
action a9 { flag := !flag }
action a10 { flag := !flag }
action a11 { flag := !flag }
action a12 { flag := !flag }
action a13 { flag := !flag }
action a14 { flag := !flag }
action a15 { flag := !flag }
action a16 { flag := !flag }
action a17 { flag := !flag }
action a18 { flag := !flag }
action a19 { flag := !flag }
action a20 { flag := !flag }
action a21 { flag := !flag }
action a22 { flag := !flag }
action a23 { flag := !flag }
action a24 { flag := !flag }
action a25 { flag := !flag }
action a26 { flag := !flag }
action a27 { flag := !flag }
action a28 { flag := !flag }
action a29 { flag := !flag }
action a30 { flag := !flag }
action a31 { flag := !flag }
action a32 { flag := !flag }
action a33 { flag := !flag }
action a34 { flag := !flag }
action a35 { flag := !flag }

invariant flag ∨ ¬ flag

#guard_msgs in
#gen_spec

-- With no excluded actions, narrowing must pass all 35 indices to `Next.tr_abstract`.
example (th : ρ) (s₀ s₁ : σ) (h : (veil_term% NextStep) s₀ s₁) : True := by
  __liveness_narrow_action
  guard_hyp h :~ _ ∨ _
  trivial

end LongActionList

open Lean Elab Command in
private meta def addToggleActions (count : Nat) : CommandElabM Unit := do
  let flag := mkIdent `flag
  for i in [:count] do
    let name := mkIdent (Name.mkSimple s!"a{i + 1}")
    elabCommand (← `(command| action $name:ident { $flag:ident := !$flag:ident }))

veil module LongActionList64

individual flag : Bool
after_init { flag := false }
run_cmd addToggleActions 64
invariant flag ∨ ¬ flag

#guard_msgs in
#gen_spec

example (th : ρ) (s₀ s₁ : σ) (h : (veil_term% NextStep) s₀ s₁) : True := by
  __liveness_narrow_action
  guard_hyp h :~ _ ∨ _
  trivial

end LongActionList64

veil module LongActionList128

individual flag : Bool
after_init { flag := false }
run_cmd addToggleActions 128
invariant flag ∨ ¬ flag

#guard_msgs in
#gen_spec

example (th : ρ) (s₀ s₁ : σ) (h : (veil_term% NextStep) s₀ s₁) : True := by
  __liveness_narrow_action
  guard_hyp h :~ _ ∨ _
  trivial

end LongActionList128

veil module LongActionListWithParams64

individual flag : Bool
after_init { flag := false }

run_cmd do
  let flag := Lean.mkIdent `flag
  for i in [:64] do
    let name := Lean.mkIdent (Lean.Name.mkSimple s!"a{i + 1}")
    Lean.Elab.Command.elabCommand
      (← `(command| action $name:ident (bit : Bool) { $flag:ident := bit }))

invariant flag ∨ ¬ flag

-- Each action contributes an existential branch to the generated Label.cases.
#guard_msgs in
#gen_spec

end LongActionListWithParams64
