module
public import Veil
veil module QuantifiedActions
type node
relation active : node → Bool
after_init { active N := true }
end QuantifiedActions
