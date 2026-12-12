module

public import Veil

/-! `veil_temporal_def` names a temporal formula of the module. In the formulas of the module, its name
stands for the definition at the theory `th`, so a long premise of temporal lemmas is written once. -/

veil module TemporalLemmaDefinitions

abbrev Slot := Fin 2
immutable individual first : Slot
relation pending : Slot → Bool
relation flag : Slot → Bool

after_init {
  pending S := true
  flag S := true
}

action clearLeft (s : Slot) {
  require pending s ∧ flag s
  pending s := false
}
action clearRight (s : Slot) {
  require pending s ∧ ¬ flag s
  pending s := false
}
action switch (s : Slot) { flag s := !flag s }

temporal [progressByHand]
  (∀ s : Slot, 𝒲ℱ (clearLeft s ∨ clearRight s)) → ∀ s : Slot, ⌜ pending s ⌝ ↝ ⌜ ¬ pending s ⌝

#gen_spec

-- The steps that clear slot `s`, as one group, are weakly fair
veil_temporal_def fair (s : Slot) := 𝒲ℱ (clearLeft s ∨ clearRight s)

-- A definition can use an earlier one
veil_temporal_def allFair := ∀ s : Slot, fair s

-- A definition reads the theory fields as the statement of a temporal lemma does
veil_temporal_def firstPending := ⌜ pending first ⌝

-- WF1 matches the premise `fair s` with `𝒲ℱ a`, and `unveil_temporal` unfolds the group
veil_temporal_lemma cleared (s : Slot) :
    (□ ⟨ NextStep ⟩ ∧ fair s) |-tl- (⌜ pending s ⌝ ↝ ⌜ ¬ pending s ⌝) := by
  tstart hNext hFair
  trevert hNext hFair
  tapply Lentil.wf1_original'
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind

-- `tspecialize` (here through `thave hs := hAll s`) takes a formula apart, so it needs the definition
-- unfolded. The premise `fair s` of `cleared` is the same formula as `hs`.
veil_temporal_lemma clearedAll (s : Slot) :
    (□ ⟨ NextStep ⟩ ∧ allFair) |-tl- (⌜ pending s ⌝ ↝ ⌜ ¬ pending s ⌝) := by
  tstart hNext hAll
  tunfold allFair at hAll
  thave hs := hAll s
  thave_veil_temporal_lemma h := cleared s ⟨hNext, hs⟩
  tassumption

-- `unveil_temporal` unfolds the definitions. The immutable field `first` is the same in both formulas. On the
-- left of `|-tl-`, a definition alone needs parentheses.
veil_temporal_lemma firstPendingNow : (firstPending) |-tl- ⌜ pending first ⌝ := by
  tstart h
  unveil_temporal
  grind

-- An argument of a definition reads the theory fields, also in a formula of the proof. After `thave h :`,
-- a definition alone needs no parentheses.
veil_temporal_lemma fairFirst : (fair first) |-tl- (fair first) := by
  tstart h
  thave h' : fair first by tassumption
  tassumption

-- A property declared after the definitions reads them too, on both sides
temporal [progress] allFair → ∀ s : Slot, ⌜ pending s ⌝ ↝ ⌜ ¬ pending s ⌝

-- The model checker reads a definition as its formula
open Lean in
run_meta do
  let formulaOf (n : Name) : MetaM Expr := do
    let some e := (← getConstInfo n).value!.find? (·.isAppOf ``Veil.LivenessMC.LivenessProperty.ofFormula)
      | throwError "{n} is not built by `LivenessProperty.ofFormula`"
    return e.appArg!
  unless (← formulaOf ``TemporalLemmaDefinitions.progress.ast) ==
      (← formulaOf ``TemporalLemmaDefinitions.progressByHand.ast) do
    throwError "the formula of `progress.ast` is not that of `progressByHand.ast`"

/-- info: ✅ No liveness violation -/
#guard_msgs (substring := true) in
#temporal_check [progress] interpreted {} { first := 0 }

prove_temporal_by [progress]
  tintro hAll s
  thave_veil_temporal_lemma h := clearedAll s ⟨hNext, hAll⟩
  tassumption

-- A premise `fair s` also matches the formula written out
prove_temporal_by [progressByHand]
  tintro hFair s
  thave hs := hFair s
  thave_veil_temporal_lemma h := cleared s ⟨hNext, hs⟩
  tassumption

-- With `veil.temporal.moduleAtoms`, a formula in the body of `prove_temporal_by` reads the definitions
temporal (only := verify) [zeroCleared]
  (∀ s : Slot, 𝒲ℱ (clearLeft s ∨ clearRight s)) → ⌜ pending 0 ⌝ ↝ ⌜ ¬ pending 0 ⌝

prove_temporal_by [zeroCleared]
  tintro hFair
  set_option veil.temporal.moduleAtoms true in
  thave hs : fair 0 by
    thave h := hFair (0 : Slot)
    tassumption
  thave_veil_temporal_lemma h := cleared 0 ⟨hNext, hs⟩
  tassumption

-- A local variable keeps its meaning
veil_temporal_lemma localNamedFair (fair : Lentil.pred σ) : (fair) |-tl- (fair) := by
  tstart h
  tassumption

/-- error: the temporal definition `fair` takes 1 argument(s), but 0 were given -/
#guard_msgs in
veil_temporal_lemma missingArgument : (fair) |-tl- ⌜ True ⌝

/--
error: `fair` is a temporal definition, which stands for a formula, not for an action, so `Enabled`, `⟨ … ⟩`, `𝒲ℱ` and `𝒮ℱ` cannot take it
-/
#guard_msgs in
veil_temporal_lemma notAnAction : (Enabled (fair 0)) |-tl- ⌜ True ⌝

/-- error: clearLeft is already declared -/
#guard_msgs (substring := true) in
veil_temporal_def clearLeft := ⌜ True ⌝

end TemporalLemmaDefinitions

/-- error: veil_temporal_def must be in the scope of a Veil module -/
#guard_msgs in
veil_temporal_def outside := ⌜ True ⌝

veil module TemporalLemmaDefinitionsBeforeSpec

individual flag : Bool
after_init { flag := false }
action flip { flag := !flag }

/--
error: The specification of module TemporalLemmaDefinitionsBeforeSpec has not been finalized. Please call #gen_spec first!
-/
#guard_msgs in
veil_temporal_def early := ⌜ flag ⌝

end TemporalLemmaDefinitionsBeforeSpec
