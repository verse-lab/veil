module

public import SccWalk
public import Graph

/-!
For a counterexample, every emitted edge used by the witness must represent
a transition carrying every mark claimed by its bits. Additional real
transitions may be absent from the stream.
-/

@[expose] public section

namespace GenericLasso.SCC.Stream
open GenericLasso.Fast

variable {α : Type} {g : Graph α} {code : α → Nat} {next : Next}

/-- Equal IDs identify a single vertex, so equality of IDs proves closure.
Only the four native missing-mark bits are available to witness acceptance. -/
structure Realizes (g : Graph α) (code : α → Nat) (next : Next) : Prop where
  unique : ∀ x y, code x = code y → x = y
  required : g.required ≤ 4
  edge : ∀ x e, Emits next (code x) e → ∃ y ∈ g.succ x, (target e).toNat = code y ∧
    ∀ i, i < g.required → e.toBitVec.getLsbD (27+i) = false → i ∈ g.marks x y

variable {budget anchor : Nat} {x z : α} {mask result : UInt64} {es : List UInt64}

private theorem stem_visited (spec : Realizes g code next)
    (start : Visits g.roots g.succ g.marks (.prefix x))
    (ok : follow next budget (code x) mask es = some (anchor, result)) :
    ∃ y, code y = anchor ∧ Visits g.roots g.succ g.marks (.prefix y) := by
  induction es generalizing x mask with
  | nil =>
    simp only [follow, Option.some.injEq, Prod.mk.injEq] at ok
    exact ⟨x, ok.1, start⟩
  | cons e es ih =>
    obtain ⟨emits, rest⟩ := follow_cons ok
    obtain ⟨y, edge, dst, -⟩ := spec.edge x e emits
    rw [dst] at rest
    exact ih (.step start (.skip edge)) rest

private theorem loop_visited (spec : Realizes g code next) {seen : Nat → Prop}
    (start : Visits g.roots g.succ g.marks (.track z x seen))
    (covers : ∀ i, i < g.required → mask.toBitVec.getLsbD (27+i) = false → seen i)
    (ok : follow next budget (code x) mask es = some (anchor, 0)) :
    ∃ y seen', code y = anchor ∧ Visits g.roots g.succ g.marks (.track z y seen') ∧
      ∀ i, i < g.required → seen' i := by
  induction es generalizing x mask seen with
  | nil =>
    simp only [follow, Option.some.injEq, Prod.mk.injEq] at ok
    exact ⟨x, seen, ok.1, start, fun i hi => covers i hi (by simp [ok.2])⟩
  | cons e es ih =>
    obtain ⟨emits, rest⟩ := follow_cons ok
    obtain ⟨y, edge, dst, marks⟩ := spec.edge x e emits
    rw [dst] at rest
    refine ih (.step start (.advance edge)) ?_ rest
    intro i hi bit
    cases prev : mask.toBitVec.getLsbD (27+i) with
    | false => exact .inl (covers i hi prev)
    | true => exact .inr (marks i hi (by simpa [UInt64.toBitVec_and, prev] using bit))

/-- The stem reaches the selected vertex, then at least one real transition
is taken and a closed walk covers every required acceptance set. -/
theorem verifyWalk_cycle (spec : Realizes g code next) {root : Nat} {stem loop : List UInt64}
    (ok : verifyWalk next budget (g.roots.map code) root stem loop = true) :
    g.hasCycle := by
  obtain ⟨initial, ne, a, mask, stemOk, loopOk⟩ := verifyWalk_parts ok
  obtain ⟨source, mem, rfl⟩ := List.mem_map.mp initial
  obtain ⟨start, rfl, path⟩ := stem_visited spec (.root mem) stemOk
  cases loop with
  | nil => contradiction
  | cons e es =>
    obtain ⟨emits, rest⟩ := follow_cons loopOk
    obtain ⟨x, edge, dst, marks⟩ := spec.edge start e emits
    rw [dst] at rest
    have first : ∀ i, i < g.required →
        ((0x78000000 : UInt64) &&& e).toBitVec.getLsbD (27+i) = false →
        i ∈ g.marks start x := by
      have full : ∀ i, i < 4 → (0x78000000 : UInt64).toBitVec.getLsbD (27+i) = true := by
        decide +kernel
      intro i hi bit
      apply marks i hi
      simpa only [UInt64.toBitVec_and, BitVec.getLsbD_and, full i (Nat.lt_of_lt_of_le hi spec.required),
        Bool.true_and] using bit
    obtain ⟨y, seen, eq, walk, cover⟩ :=
      loop_visited spec (.step path (.save edge)) first rest
    rw [Graph.hasCycle, ← visits_iff]
    exact ⟨_, walk, spec.unique _ _ eq.symm, cover⟩

end GenericLasso.SCC.Stream
