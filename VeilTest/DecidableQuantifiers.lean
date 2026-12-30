module

public import Veil.Util.DecidableQuantifiers
public meta import Veil.Util.DecidableQuantifiers

/- The specialized instance should only affect the Veil scope. -/
example {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    decide (∀ a b, p a ∧ p b → a = b) =
      @decide _ (Nat.decidableForallFin (fun a => ∀ b, p a ∧ p b → a = b)) := rfl

open scoped Veil

/- A return to nested loops would still give the same answer on every input.
Check which decision procedure Lean actually selects for an abstract predicate. -/
example {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    decide (∀ a b, p a ∧ p b → a = b) = @decide _ (Veil.decidableAtMostOneFin p) := rfl

#guard decide (∀ a b : Fin 0, True ∧ True → a = b)
#guard decide (∀ a b : Fin 1, True ∧ True → a = b)
#guard decide (∀ a b : Fin 5, a.val > 10 ∧ b.val > 10 → a = b)
#guard decide (∀ a b : Fin 5, a.val = 4 ∧ b.val = 4 → a = b)
#guard !decide (∀ a b : Fin 5, a.val % 3 = 1 ∧ b.val % 3 = 1 → a = b)

-- Distinct predicates must still use the ordinary nested quantifiers.
#guard !decide (∀ a b : Fin 5, a.val = 0 ∧ b.val = 4 → a = b)
