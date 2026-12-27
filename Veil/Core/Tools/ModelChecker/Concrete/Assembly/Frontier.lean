module

/-!
The compiled model keeps a representative only until the FIFO expands it.
The dense array of all first discoveries is a specification used in proofs.
-/

@[expose] public section

namespace Veil.ModelChecker.Concrete.Assembly

/-- Pop the current level from the back. The FIFO prepends distinct roots
and appends all later discoveries, so only later levels need reversing. -/
structure Frontier (σ : Type) where
  current : Array σ := #[]
  pending : Array σ := #[]
  expanded : Nat := 0
  depth : Nat := 0

namespace Frontier

variable {σ : Type}

@[inline] def seed (roots : Array σ) : Frontier σ := { current := roots }

@[inline] def expected (f : Frontier σ) : Nat :=
  if f.depth == 0 then f.current.size else f.expanded + 1

@[inline] def advance (f : Frontier σ) : Frontier σ :=
  let rest := f.current.pop
  if rest.isEmpty then
    ⟨f.pending.reverse, #[], f.expanded + 1, f.depth + 1⟩
  else
    { f with current := rest, expanded := f.expanded + 1 }

/-- The omitted representatives form a contiguous block in discovery
order. It follows the remaining roots until the last root is popped,
then precedes all remaining states. -/
def Agrees (f : Frontier σ) (dense : Array σ) : Prop :=
  ∃ done : List σ, done.length = f.expanded ∧ dense.toList =
    (if f.depth = 0 then f.current.toList ++ done else done ++ f.current.toList.reverse)
      ++ f.pending.toList

theorem seed_agrees (roots : Array σ) : (seed roots).Agrees roots := by
  exact ⟨[], rfl, by simp [seed]⟩

variable {f : Frontier σ} {dense : Array σ}

theorem Agrees.push (h : f.Agrees dense) (s : σ) :
    Agrees { f with pending := f.pending.push s } (dense.push s) := by
  obtain ⟨done, len, eq⟩ := h
  exact ⟨done, len, by simp [eq]⟩

/-- The state served to the callback is precisely the one stored at
the one-based ID requested by the FIFO. -/
theorem Agrees.lookup (h : f.Agrees dense) (live : f.current ≠ #[]) :
    f.current.back? = dense[f.expected - 1]? := by
  obtain ⟨done, len, eq⟩ := h
  obtain ⟨xs, s, last⟩ := Array.exists_push_of_ne_empty live
  rw [← Array.getElem?_toList, eq]
  by_cases root : f.depth = 0 <;>
    simp [expected, root, last, ← len]

theorem Agrees.advance (h : f.Agrees dense) (live : f.current ≠ #[]) :
    f.advance.Agrees dense := by
  obtain ⟨done, len, eq⟩ := h
  obtain ⟨xs, s, last⟩ := Array.exists_push_of_ne_empty live
  refine ⟨if f.depth = 0 then s :: done else done ++ [s], ?_, ?_⟩
  · simp [Frontier.advance, last, apply_ite List.length, len]
    split <;> rfl
  · by_cases root : f.depth = 0 <;> by_cases endLevel : xs = #[] <;>
      simp [Frontier.advance, last, eq, root, endLevel, Array.isEmpty_iff]

end Frontier
end Veil.ModelChecker.Concrete.Assembly
