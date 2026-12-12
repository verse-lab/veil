module

public import Veil

veil module TemporalLemmaArguments

type unused
individual count : Nat
after_init { count := 0 }
action tick { count := count + 1 }

temporal (only := verify) [zero] ⌜ count = 0 ⌝ → ⌜ count = 0 ⌝
temporal (only := verify) [one] ⌜ count = 1 ⌝ → ⌜ count = 1 ⌝
temporal (only := verify) [bound] ⌜ count + 2 ≥ 2 ⌝
temporal (only := verify) [boundWithHyp] ⌜ count = 0 ⌝ → ⌜ count + 2 ≥ 2 ⌝
temporal (only := verify) [wrongPremise] ⌜ count = 0 ⌝ → ⌜ count = 0 ⌝
#gen_spec

veil_temporal_lemma keep (n : Nat := 1) : ⌜ count = n ⌝ |-tl- ⌜ count = n ⌝ := by
  tstart h
  tassumption

prove_temporal_by [zero]
  tintro h
  thave_veil_temporal_lemma positional := keep 0 h
  thave_veil_temporal_lemma named := keep (n := 0) positional
  tclear * - named
  tassumption

prove_temporal_by [one]
  tintro h
  thave_veil_temporal_lemma inherited := keep h
  tclear * - inherited
  tassumption

veil_temporal_lemma countBound (n : Nat := 1) : |-tl- ⌜ count + n ≥ n ⌝ := by
  rw [Lentil.valid_eq_true_implies]
  tstart
  unveil_temporal
  omega

-- No temporal premise supplies the state representation or the unused model sort.
prove_temporal_by (abstract) [bound]
  tclear * -
  thave_veil_temporal_lemma h := countBound 2
  tassumption

-- The local `h` supplies `n` when the temporal `h` cannot specialize `countBound`.
prove_temporal_by [boundWithHyp]
  tintro h
  let h : Nat := 2
  thave_veil_temporal_lemma bound := countBound h
  tclear * - bound
  tassumption

-- No Lean local is named `h`, so a premise `h` that does not match the default `n = 1` is not
-- read as `n` instead. The error is that of the premise.
prove_temporal_by [wrongPremise]
  tintro h
  run_tac do
    let (bad, keep, h) := (Lean.mkIdent `bad, Lean.mkIdent `keep, Lean.mkIdent `h)
    for tac in [← `(tactic| thave_veil_temporal_lemma $bad := $keep $h),
                ← `(tactic| thave_veil_temporal_lemma $bad := $keep ⟨$h⟩)] do
      -- Without recovery, the error is thrown rather than logged.
      let error? ← try Lean.Elab.Tactic.withoutRecover (Lean.Elab.Tactic.evalTactic tac); pure none
        catch e => pure (some (← e.toMessageData.toString))
      let some error := error? | throwError "expected `{tac}` to fail"
      unless (error.splitOn "count = 1").length > 1 do
        throwError "expected the error of the premise against `count = 1`, got:{Lean.indentD error}"
  tassumption

-- A statement that is not a sequent is reported once, not again by the inline proof.
/-- error: expected a temporal sequent `P |-tl- Q` or `|-tl- Q` -/
#guard_msgs in
veil_temporal_lemma notSequent : count = 0 := by
  tstart h

end TemporalLemmaArguments

veil module TemporalLemmaAbstractInstances

type node
relation marked : node → Bool
individual count : Nat
after_init { marked N := false; count := 0 }
action tick { require ∀ n, ¬ marked n; count := count + 1 }

temporal (only := verify) [bound] ⌜ count + 2 ≥ 2 ⌝
#gen_spec

veil_temporal_lemma countBound (n : Nat) : |-tl- ⌜ count + n ≥ n ⌝ := by
  rw [Lentil.valid_eq_true_implies]
  tstart
  unveil_temporal
  omega

-- The obligation takes the `Decidable` instance extracted from the guard of `tick`, although
-- its statement does not mention `tick`.
run_cmd do
  let some (.defnInfo info) := (← Lean.getEnv).find? ``countBound.ProofObligation
    | throwError "expected the obligation of `countBound`"
  unless info.value.getForallBinderNames.any (·.toString.startsWith "tick_dec") do
    throwError "expected an extracted `Decidable` parameter of `tick`"

-- The abstract state has no such instance. As in the statement of the abstract proof, it is
-- classical.
prove_temporal_by (abstract) [bound]
  tclear * -
  thave_veil_temporal_lemma h := countBound 2
  tassumption

end TemporalLemmaAbstractInstances
