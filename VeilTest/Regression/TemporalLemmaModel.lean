module

public import Veil

set_option veil.deferVCGeneration true

veil module TemporalLemmaModel

enum Phase = { Idle, Busy }
immutable individual lower : Nat
individual count : Nat
individual phase : Phase
after_init { count := 0; phase := Idle }
action inc { count := count + 1 }

temporal (only := verify) [zeroInitially] ⌜ count = 0 ⌝
temporal (only := verify) [copied] ⌜ count = 0 ⌝
#gen_spec

veil_temporal_lemma keepValue (n : Nat) : ⌜ count = n ⌝ |-tl- ⌜ count = n ⌝ := by
  tstart h
  tassumption

veil_temporal_lemma initiallyZero :
    (Lentil.state_pred (veil_term% Init)) |-tl- ⌜ count = 0 ⌝ := by
  tstart hInit
  unveil_temporal
  grind

prove_temporal_by [zeroInitially]
  tclear hInv hNext
  thave_veil_temporal_lemma h := initiallyZero hInit
  tassumption

prove_temporal_by [copied]
  thave_veil_temporal_lemma h := zeroInitially
  tclear hInit hNext hInv
  thave_veil_temporal_lemma h' := keepValue 0 h
  tclear h
  tassumption

veil_temporal_lemma incStep (n : Nat) :
  (⌜ count = lower + n ∧ phase = Idle ⌝ ∧ ⟨inc⟩) |-tl- ◯ ⌜ count = lower + n + 1 ⌝

veil_temporal_lemma useStep (n : Nat) :
  (⌜ count = lower + n ∧ phase = Idle ⌝ ∧ ⟨inc⟩) |-tl- ◯ ⌜ count = lower + n + 1 ⌝

-- Exporting the two statements supplies no proof of either one.
run_cmd do
  let env ← Lean.getEnv
  unless env.contains `TemporalLemmaModel.incStep.ProofObligation &&
      !env.contains `TemporalLemmaModel.incStep && !env.contains `TemporalLemmaModel.useStep do
    throwError "expected an open temporal lemma"

-- A later command in the scope of the model supplies each proof.
prove_veil_temporal_lemma incStep := by
  tstart hCount hInc
  thave h : ⌜ count = lower + n ∧ phase = Idle ⌝ by tassumption
  tclear hCount
  unveil_temporal
  grind

prove_veil_temporal_lemma useStep := by
  tstart hCount hInc
  thave_veil_temporal_lemma h := incStep n ⟨hCount, hInc⟩
  tassumption

-- The closed proposition can also be used as the type of an ordinary Lean theorem.
example : useStep.ProofObligation := @useStep

run_cmd do
  for name in [``incStep, ``useStep, ``copied._proof] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

veil_temporal_lemma openStep : ⌜ count = 0 ⌝ |-tl- ⌜ count = 0 ⌝

-- Keep this test model available for a later command that restores its context.
run_cmd do
  let mod ← Veil.getCurrentModule
  let env ← Veil.globalEnv.get
  Veil.globalEnv.add { env with modules := env.modules.insert mod.name mod }

end TemporalLemmaModel

-- Veil declares a temporal lemma only in the scope of a model.
/-- error: veil_temporal_lemma must be in the scope of a Veil module -/
#guard_msgs in
veil_temporal_lemma outside : ⌜ True ⌝ |-tl- ⌜ True ⌝

-- Veil proves a temporal lemma only in the scope of the model that declared it.
/--
error: prove_veil_temporal_lemma must be in the scope of the Veil module that declared `TemporalLemmaModel.openStep`
-/
#guard_msgs in
prove_veil_temporal_lemma TemporalLemmaModel.openStep := by
  tstart h
  tassumption

veil module TemporalLemmaOtherModel
individual flag : Bool
after_init { flag := false }
action flip { flag := !flag }
invariant [boolean] flag = true ∨ flag = false
#gen_spec

/--
error: `TemporalLemmaModel.openStep` is not a temporal lemma of the Veil module `TemporalLemmaOtherModel`: prove it in the scope of the module that declared it
-/
#guard_msgs in
prove_veil_temporal_lemma TemporalLemmaModel.openStep := by
  tstart h
  tassumption

veil_temporal_lemma foreignStep (_other : TemporalLemmaModel.State (fun _ => Unit)) :
  ⌜ flag = false ⌝ |-tl- ⌜ flag = false ⌝

end TemporalLemmaOtherModel

veil module TemporalLemmaModel

-- The type of a user parameter can mention this model's state without making it the lemma's model.
/--
error: `TemporalLemmaOtherModel.foreignStep` is not a temporal lemma of the Veil module `TemporalLemmaModel`: prove it in the scope of the module that declared it
-/
#guard_msgs in
prove_veil_temporal_lemma TemporalLemmaOtherModel.foreignStep := by
  tstart h
  tassumption

end TemporalLemmaModel
