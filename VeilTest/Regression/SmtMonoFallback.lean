module

public import Veil

set_option veil.smt.trust true
set_option linter.unusedVariables false

/-
A hypothesis that quantifies over types (`∀ α : Type, …`) does not translate:
`veil_smt` leaves it out, and the goal fails without it. With
`veil.smt.monoFallback`, the failed attempt is retried with lean-smt's
monomorphization, which instantiates the hypothesis at the types the goal
uses (`Int` here).
-/

/-- error: cannot translate Type -/
#guard_msgs in
set_option veil.smt.monoFallback false in
example (f : ∀ {α : Type}, α → α) (h : ∀ (α : Type) (x : α), f x = x) (n : Int) :
    f n = n := by
  veil_smt

/-- warning: declaration uses `sorry` -/
#guard_msgs in
set_option veil.smt.monoFallback true in
example (f : ∀ {α : Type}, α → α) (h : ∀ (α : Type) (x : α), f x = x) (n : Int) :
    f n = n := by
  veil_smt

-- The retry proves nothing false.
/--
error: unable to prove goal, either it is false or you need to provide more facts. Try adding '+model' config option to display a potential counter-example (experimental).
-/
#guard_msgs in
set_option veil.smt.monoFallback true in
example (f : ∀ {α : Type}, α → α) (h : ∀ (α : Type) (x : α), f x = x) (n : Int) :
    f n = n + 1 := by
  veil_smt
