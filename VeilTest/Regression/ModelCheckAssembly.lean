module

public import Veil

/-! Generating the assembly proof task captures the same concrete instantiation,
theory, ordered initial states and transitions as sequential model checking. -/

set_option veil.deferVCGeneration true
set_option veil.assembly.proofOnly true
set_option veil.assembly.workspaceDir ""

veil module AssemblyTask
type node
individual b : Bool
immutable individual enabled : Bool
#gen_state
after_init {
  assume enabled = true
  let a <- pick Bool
  b := a && !a
}
action toggle { b := !b }
safety [clear] b = false
#gen_spec

/-- MatchesLace AssemblyTask.assemblyModel initial.length -/
#guard_msgs (substring := true) in
#model_check assembly { node := Fin 3 } { enabled := true }

/-- info: Assembly proof task for AssemblyTask.emptyInstance -/
#guard_msgs (substring := true) in
#model_check assembly { node := Fin 2 } { enabled := false } as emptyInstance

#guard assemblyModel.theoryValue.enabled
#guard !emptyInstance.theoryValue.enabled
#guard emptyInstance.system.initStates.isEmpty
#guard assemblyModel.system.initStates.map (·.b) == [false, false]
#guard match assemblyModel.system.initStates with
  | s :: _ =>
    let tr := assemblyModel.system.tr assemblyModel.theoryValue s
    tr.successes.map (·.2.b) == [true]
  | _ => false

/-- error: Assembly targets use sequential Lace with Nat fingerprints and no depth limit. -/
#guard_msgs (substring := true) in
#model_check assembly { node := Fin 3 } { enabled := true } (maxDepth := 3)

/-- error: The declaration 'AssemblyTask.assemblyModel' already exists. -/
#guard_msgs (substring := true) in
#model_check assembly { node := Fin 2 } { enabled := false }

end AssemblyTask

veil module AssemblyDefault
individual b : Bool
#gen_state
after_init { b := false }
action toggle { b := !b }
safety [clear] b = false
#gen_spec
/-- Actions in declaration order: toggle -/
#guard_msgs (substring := true) in
#model_check assembly {} as captured
#guard captured.system.initStates.length == 1
end AssemblyDefault
