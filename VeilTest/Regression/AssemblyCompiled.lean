module

public import Veil
import Veil.Core.Tools.LivenessMC.Assembly.Records

/-!
Run with `lake build VeilTest.Regression.AssemblyCompiled`.
Each command uses the default compiled model provider. A trace must preserve
the concrete model values even when the engine internally uses integer keys.
-/

set_option veil.deferVCGeneration true
set_option veil.assembly.workspaceDir ".lake/assembly-smoke"

-- A dropped compiler rule would silently run the reference expansion and
-- still pass every verdict and witness comparison below.
open Veil.LivenessMC.Assembly Rows in
run_meta do
  let rule := ``pruningRow_eq
  unless Lean.Compiler.hasCSimpAttribute (← Lean.getEnv) rule do
    throwError "The verified Lasso expansion is no longer enabled"
  for name in [rule, ``marksToBitmask_eq, ``packedRequest_eq, ``Records.empty_agrees,
      ``Records.Agrees.intern, ``Records.location_injective, ``Records.location_stable] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom in {name}: {axiomName}"

veil module AssemblySmoke

abbrev Slot := Fin 2
individual active : Bool
individual owner : Option Slot
relation seen : Slot → Bool

#gen_state

after_init {
  let start ← pick Bool
  let duplicate ← pick Bool
  active := start && (duplicate || !duplicate)
  owner := none
  seen S := false
}

action claim (s : Slot) {
  require active
  seen s := true
  owner := some s
}

action idle { active := active }

-- Every release would violate the constraint. It must not be enabled in
-- the temporal product or generate an extra reachable state in Lace.
action release {
  require owner ≠ none
  active := false
}

state_constraint [activeOwner] owner ≠ none → active
safety [recorded] ∀ s, owner = some s → seen s

temporal (only := check) [restricted] □ ¬ Enabled release
temporal (only := check) [fairProgress] 𝒲ℱ claim → □ (⌜ active ⌝ → ◇ ⌜ owner ≠ none ⌝)
#gen_spec

-- Two disconnected initial states, each reached by two choices. Only the
-- active component has successors other than itself.
/-- No violation (explored 6 states) -/
#guard_msgs (substring := true) in
#model_check assembly {}
#guard assemblyModel.system.initStates.length == 4

/-- No liveness violation (checked 2 properties -/
#guard_msgs (substring := true) in
#temporal_check assembly {}
#guard temporalAssemblyModel.properties.map (·.name) == [`restricted, `fairProgress]

end AssemblySmoke

veil module AssemblyNegative

type node
individual owner : Option node

#gen_state

after_init { owner := none }
action choose {
  let n ← pick node
  owner := some n
}
safety [unowned] owner = none
temporal (only := check) [eventual] ◇ ⌜ owner ≠ none ⌝
temporal (only := check) [alwaysUnowned] □ ⌜ owner = none ⌝
#gen_spec

/-- safety_failure (violates: unowned) -/
#guard_msgs (substring := true) in
#model_check assembly { node := Fin 2 } as safetyCase

-- Property selection follows declaration order. The first property holds,
-- then the second fails with a stem reaching an owner and a nonempty loop.
/-- liveness_failure (violates: alwaysUnowned) -/
#guard_msgs (substring := true) in
#temporal_check [alwaysUnowned] [eventual] assembly { node := Fin 2 } as temporalCase
#guard temporalCase.properties.map (·.name) == [`eventual, `alwaysUnowned]

end AssemblyNegative

-- A two-edge closed walk must start the repeating part at the last
-- stem state. Passing the closed walk directly would skip that state.
veil module AssemblyAlternating
individual bit : Bool
#gen_state
after_init { bit := false }
action toggle { bit := !bit }
temporal (only := check) [never] ◇ ⌜ bit ∧ ¬ bit ⌝
#gen_spec
/--
  Loop (repeats):
    State 0:
      bit = false
    State 1:
      bit = true
-/
#guard_msgs (substring := true) in
#temporal_check assembly {}
end AssemblyAlternating

-- Stuttering makes the feasibility pass succeed. The edge atom in the
-- fairness region then requires Dijkstra's product search.
veil module AssemblyCross
individual bit : Bool
#gen_state
after_init { bit := false }
action toggle { bit := !bit }
action idle { pure () }
temporal (only := check) [infinitelyOften] 𝒲ℱ toggle → □ ◇ ⟨toggle⟩
#gen_spec

/-- explored 4 product states -/
#guard_msgs (substring := true) in
#temporal_check assembly {} as crossing
#guard crossing.properties.all fun p => !Lasso.InternNat.pruneApplicableNat p.isEdgeAtom p.φ
#guard match crossing.check with
  | .ok [(_, .empty 4)] => true
  | _ => false
end AssemblyCross

run_cmd do
  for (model, owner) in [("AssemblySmoke.assemblyModel", "LaceTarget.lean"),
                          ("AssemblySmoke.temporalAssemblyModel-interned", "LassoTarget.lean")] do
    let task := System.FilePath.mk ".lake/assembly-smoke" / model
    for file in ["AGENT.md", owner, "Common.lean", "X64/Check.lean", "Arm64/Check.lean",
                 "X64/Actions.s", "Arm64/Actions.s", "X64/Proof.lean", "Arm64/Proof.lean"] do
      unless ← (task / file).pathExists do
        throwError "Missing assembly proof file {task / file}"
