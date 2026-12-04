module

public import Veil

veil module InvariantVCParameters

type node
relation seen : node → Bool
immutable relation edge : node → node → Bool

#gen_state

theory ghost function connected (n : node) : Bool := decide (∀ m, edge n m)
ghost function complete : Bool := decide (∀ n, seen n)

assumption [agrees] connected N = connected N
invariant [allAgree] complete = complete
safety [oneAgrees] seen N = seen N

after_init { seen N := false }
action reset (n : node) { seen n := decide (∃ m, seen m) }
transition keep (n : node) { seen' n = seen n }

#gen_spec

-- The initializer omits the assembled precondition. Its two clause theorems consequently
-- have different instance telescopes. The ordinary action and native transition use both
-- assembled predicates. The action also needs its own existential decision procedure.
open Lean Veil in
run_cmd do
  let mod ← getCurrentModule
  let mgr ← Verifier.readVCManager
  for vc in mgr.nodes.valuesArray do
    let .induction info := vc.metadata | continue
    let (base, extra) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·)
      (.derivedDefinition .theoremLike info.stmtDerivedFrom)
    unless base == info.baseParams && extra == info.extraParams do
      throwError "wrong theorem parameters for {vc.name}"
    let expected := match info.action with
      | `initializer => if info.property == `allAgree then 2 else 1
      | `reset => 3
      | _ => 2
    unless extra.size == expected do
      throwError "expected {expected} extracted instances for {vc.name}, got {extra.size}"

prove_veil_invariant_goal initializer allAgree using wp by
  done

prove_veil_invariant_goal reset oneAgrees using wp by
  done

prove_veil_invariant_goal keep allAgree using tr by
  done

end InvariantVCParameters
