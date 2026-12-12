module

public import Veil

/-! A `trusted invariant` is a conjunct of `Invariants` (`Module.invariants`), so it needs
its locality proved like an `invariant`. Without it, `LocalRProp` synthesis for
`Invariants` fails at `#gen_spec` (here for a clause that applies a definition to a
field, which instance search alone does not cover), and the local form of the action
goals (`Invariants.core_simplified_eq`, …) is never built. -/

public def atMostOnce {α : Type} (l : List α) : Prop := l.Nodup

veil module TrustedInvariantLocality

type node
type key
function ops : node → List key

after_init { ops N := [] }
action add (n : node) (k : key) { require k ∉ ops n; ops n := k :: ops n }

trusted invariant [assumed] ∀ t, atMostOnce (ops t)
invariant [checked] ∀ t, (ops t).length ≥ 0

#gen_spec

open Lean Veil in
run_cmd do
  for name in [toCoreSimplifiedEqName assembledInvariantsName, toCoreSimplifiedEqName assembledAssumptionsName,
      localMeetsSpecificationIfSuccessfulAssumingName] do
    unless (← getEnv).contains (`TrustedInvariantLocality ++ name) do
      throwError "the local form of the action goals was not built: no {name}"
  let mgr ← Verifier.readVCManager
  for name in [`add_checked, `initializer_checked] do
    unless mgr.nodes.valuesArray.any (·.name == name) do
      throwError "missing VC {name}"

end TrustedInvariantLocality
