module

/-
Corresponds to `Set.InjOn` in `Mathlib.Data.Set.Operations`, with a predicate as the domain.

Copyright notice from the reference file
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Johannes Hölzl, Reid Barton, Kim Morrison, Patrick Massot, Kyle Miller,
Minchao Wu, Yury Kudryashov, Floris van Doorn
-/

@[expose] public section

namespace Veil.Function

abbrev InjectiveOn (f : α → β) (p : α → Prop) :=
  ∀ ⦃x₁ : α⦄, p x₁ → ∀ ⦃x₂ : α⦄, p x₂ → f x₁ = f x₂ → x₁ = x₂

end Veil.Function
