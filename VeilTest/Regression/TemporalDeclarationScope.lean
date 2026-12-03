module
public import Veil

veil module TemporalBinderScope
immutable individual v : Nat
immutable individual bound : Nat
individual flag : Bool
after_init { flag := false }
action stay { flag := false }
invariant [ok] True
temporal (only := verify) [wrap] ∀ v : Fin 2, ⌞ v + 2 = v ⌟
temporal (only := verify) [fieldDomain] ∀ i : Fin (bound + 1), ⌞ i = i ⌟
temporal (only := verify) [shadow] ∀ n : Nat, ∀ x : Fin (n + 1), ∀ n : Bool, ⌜ x.val = 0 ⌝
temporal (only := verify) [forwardHelper] ⌞ laterFlag = true ⌟
public def laterFlag : Bool := true
temporal [matchFlag] □ ⌜ (match flag with | true => true | false => true) = true ⌝
#gen_spec
example (e : Lentil.exec (State FieldConcreteType)) :
    wrap (χ := FieldConcreteType) (⟨0, 0⟩ : Theory) e 0 := by
  change ∀ x : Fin 2, x + 2 = x
  decide
end TemporalBinderScope

public class Choice where
  value : Bool
public instance (priority := low) : Choice := ⟨true⟩
namespace AsDeclared
public instance (priority := high) chooseFalse : Choice := ⟨false⟩
end AsDeclared
@[expose] public def choice [c : Choice] : Bool := c.value
veil module TemporalMacroScope
individual flag : Bool
after_init { flag := false }
action stay { flag := flag }
invariant True
local macro "myTemporalChoice" : tlfml => `(tlfml| ⌜ choice = true ⌝)
temporal [wrapped] myTemporalChoice
attribute [-instance] AsDeclared.chooseFalse
#gen_spec
/-- error: ❌ Violation: liveness_failure (violates: wrapped) -/
#guard_msgs (substring := true) in
#temporal_check [wrapped] interpreted {}
end TemporalMacroScope

veil module TemporalCheckScope
type node
individual flag : Bool
after_init { flag := false }
action stay { flag := flag }
invariant True
temporal (only := check) [countValues] ⌞ (@Veil.Enumeration.allValues node _).length = 2 ⌟
temporal (only := check) [pureClosure] ⌞ X = true ∨ X = false ⌟
temporal [inferredWithHole] ∀ x : _, ⌜ x = true ∨ x = false ⌝
#gen_spec
#temporal_check [countValues] [pureClosure] [inferredWithHole] interpreted { node := Fin 2 }
end TemporalCheckScope
