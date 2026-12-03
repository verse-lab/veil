module
public import Veil
veil module TypedProperty
type node
immutable individual v : Nat
individual flag : Bool
after_init { flag := false }
action stay { flag := flag }
invariant True
temporal (only := check) [countValues] ⌞ (@Veil.Enumeration.allValues node _).length = 2 ⌟
temporal (only := verify) [wrap] ∀ v : Fin 2, ⌞ v + 2 = v ⌟
temporal (only := verify) [fieldDomain] ∀ i : Fin (v + 1), ⌞ i = i ⌟
temporal [typedHole] ∀ x : _, ⌜ x = true ∨ x = false ⌝
temporal (only := check) [capital] ⌞ X = true ∨ X = false ⌟
temporal [matchFlag] □ ⌜ (match flag with | true => true | false => true) = true ⌝
end TypedProperty
