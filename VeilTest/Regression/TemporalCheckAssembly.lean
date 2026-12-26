module

public import Veil

/-! The temporal command must capture the same properties, state constraints
and labelled transitions as a default Lasso check. -/

set_option veil.deferVCGeneration true
set_option veil.assembly.proofOnly true
set_option veil.assembly.workspaceDir ""

veil module TemporalAssembly
type node
individual bit : Bool
immutable individual allowed : Bool

assumption [permitted] allowed = true
after_init { bit := false }
action toggle { bit := !bit }
action idle { bit := bit }
action idleAgain { bit := bit }
state_constraint [clear] ¬ bit
temporal (only := check) [steps] □ (⟨idle⟩ ∨ ⟨idleAgain⟩)
temporal (only := check) [notEnabled] □ ¬ Enabled toggle
temporal (only := check) [eventual] ◇ ⌜ bit ⌝
temporal [trivial] □ ⊤
#gen_spec

/-- Properties in declaration order: steps, notEnabled, eventual -/
#guard_msgs (substring := true) in
#temporal_check [eventual] [notEnabled] [steps] assembly { node := Fin 2 } { allowed := true }

#guard temporalAssemblyModel.properties.map (·.name) == [`steps, `notEnabled, `eventual]
/-- TemporalAssembly.cycleModel' --product -/
#guard_msgs (substring := true) in
#temporal_check [eventual] assembly { node := Fin 2 } { allowed := true } as cycleModel
#guard cycleModel.properties.map (·.name) == [`eventual]
#guard match temporalAssemblyModel.successors ⟨false⟩ with
  | [(.idle, ⟨false⟩), (.idleAgain, ⟨false⟩)] => true
  | _ => false

#guard match temporalAssemblyModel.check with
  | .ok [(_, .empty _), (_, .empty _), (`eventual, .nonEmpty stem loop)] =>
    !loop.isEmpty && (stem ++ loop).all fun s => !s.bit
  | _ => false

/-- Temporal assembly proof task for TemporalAssembly.rejected -/
#guard_msgs (substring := true) in
#temporal_check assembly { node := Fin 3 } { allowed := false } as rejected
#guard rejected.properties.length == 4
#guard match rejected.check with
  | .error [`permitted] => true
  | _ => false

/-- error: `steps` is named twice. -/
#guard_msgs (substring := true) in
#temporal_check [steps] [steps] assembly { node := Fin 2 } { allowed := true }

/-- error: The declaration 'TemporalAssembly.rejected' already exists. -/
#guard_msgs (substring := true) in
#temporal_check assembly { node := Fin 2 } { allowed := true } as rejected

/-- error: Temporal assembly uses the linear-space SCC checker. -/
#guard_msgs (substring := true) in
#temporal_check assembly { node := Fin 2 } { allowed := true } (route := .prune)
end TemporalAssembly

veil module TemporalDeadEnd
individual done : Bool
after_init { done := false }
action finish { done := true }
state_constraint [initOnly] ¬ done
temporal [eventual] ◇ ⌜ done ⌝
temporal [later] □ ⊤
#gen_spec
/-- Actions: finish -/
#guard_msgs (substring := true) in
#temporal_check assembly {} as captured
#guard (captured.successors ⟨false⟩).isEmpty
#guard match captured.checkWith (fun _ => []) with
  | .ok [(`eventual, .nonEmpty _ loop)] => !loop.isEmpty && loop.all fun s => !s.done
  | _ => false
end TemporalDeadEnd
