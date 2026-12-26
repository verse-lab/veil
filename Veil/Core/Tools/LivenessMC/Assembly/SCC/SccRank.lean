module

public import Graph
public import TemporalResult

/-!
A decreasing component rank rules out accepting cycles on an arbitrary
transition-based generalized Büchi graph. The vertex type and the number
of required marks are unrestricted. Only the native specialization at the
end uses the four bits available in an SCC edge word.
-/

@[expose] public section

namespace GenericLasso.SCC
open GenericLace.Native GenericLasso.Fast Veil.LivenessMC

variable {α ρ σ κ : Type} {g : Graph α} {closed : α → Prop}
  {rank missing : α → Nat} {m : LassoSpec.Model ρ σ κ} {p : LivenessProperty ρ σ κ}

/-- Along every edge, the component rank decreases or the same required
mark stays missing. A strictly decreasing edge needs no missing mark. -/
structure Ranking (g : Graph α) (closed : α → Prop) (rank missing : α → Nat) : Prop where
  roots : ∀ x ∈ g.roots, closed x
  edge : ∀ x, closed x → ∀ y ∈ g.succ x, closed y ∧
    (rank y < rank x ∨ rank y = rank x ∧ missing y = missing x ∧
      missing x < g.required ∧ missing x ∉ g.marks x y)

private def invariant (g : Graph α) (closed : α → Prop) (rank missing : α → Nat) :
    Phase α → Prop
  | .prefix x => closed x
  | .track z x seen => closed x ∧
      (rank x < rank z ∨ rank x = rank z ∧ missing x = missing z ∧
        missing z < g.required ∧ ¬seen (missing z))

private theorem Ranking.visited (h : Ranking g closed rank missing) {phase : Phase α}
    (path : Visits g.roots g.succ g.marks phase) : invariant g closed rank missing phase := by
  induction path with
  | root mem => exact h.roots _ mem
  | step _ move ih =>
    cases move with
    | skip e => exact (h.edge _ ih _ e).1
    | save e => exact h.edge _ ih _ e
    | @advance z x y seen e =>
      obtain ⟨hx, prev⟩ := ih
      obtain ⟨hy, step⟩ := h.edge _ hx _ e
      refine ⟨hy, ?_⟩
      rcases prev with lt | ⟨eq, same, req, absent⟩
      · rcases step with down | ⟨flat, -⟩
        · exact .inl (Nat.lt_trans down lt)
        exact .inl (flat ▸ lt)
      rcases step with down | ⟨flat, keep, -, lacks⟩
      · exact .inl (eq ▸ down)
      refine .inr ⟨flat.trans eq, keep.trans same, req, ?_⟩
      rintro (first | last)
      · exact absent first
      exact lacks (same.symm ▸ last)

/-- An accepting walk cannot return to its saved vertex after a rank drop.
Without a drop, its first edge selects a mark missing on the whole walk. -/
theorem Ranking.no_cycle (h : Ranking g closed rank missing) : ¬g.hasCycle := by
  rw [Graph.hasCycle, ← visits_iff]
  rintro ⟨phase, path, accept⟩
  have inv := h.visited path
  cases phase with
  | «prefix» _ => exact accept
  | track z x seen =>
    obtain ⟨rfl, cover⟩ := accept
    rcases inv.2 with lt | ⟨-, -, req, absent⟩
    · exact Nat.lt_irrefl _ lt
    exact absent (cover _ req)

/-- A graph specialization only needs to preserve the existence of a
violating infinite run. No packing or particular search order is assumed. -/
theorem Ranking.holds (h : Ranking g closed rank missing)
    (semantic : m.ViolatingRun p ↔ g.hasCycle) : m.Holds p := by
  intro r run
  exact Classical.byContradiction fun violation =>
    h.no_cycle (semantic.mp ⟨r, run, violation⟩)

theorem Ranking.product_holds {closed : σ × Nat → Prop} {rank missing : σ × Nat → Nat}
    (h : Ranking (product m p) closed rank missing) (finite : Fast.Finite m) :
    m.Holds p :=
  h.holds (m.violatingRun_iff p finite (LassoSpec.automaton_spec p))

/-- The two raw words stored in a closed SCC node suffice as a certificate.
For an internal edge, the mask must consist solely of bits 27 through 30.
In particular the acyclic singleton sentinel in bit zero is forbidden. -/
structure NativeRanking (g : Graph α) (closed : α → Prop) (rank missing : α → W) : Prop where
  roots : ∀ x ∈ g.roots, closed x
  edge : ∀ x, closed x → ∀ y ∈ g.succ x, closed y ∧
    ((rank y).toNat < (rank x).toNat ∨ rank y = rank x ∧ missing y = missing x ∧
      missing x ≠ 0 ∧ missing x &&& 0x78000000 = missing x ∧
      ∀ i, i < 4 → (missing x).getLsbD (27+i) = true → i < g.required ∧ i ∉ g.marks x y)

def missingIndex (mask : W) : Nat :=
  if mask.getLsbD 27 then 0 else if mask.getLsbD 28 then 1 else if mask.getLsbD 29 then 2 else 3

private theorem selected {mask : W} (nz : mask ≠ 0) (bits : mask &&& 0x78000000 = mask) :
    missingIndex mask < 4 ∧ mask.getLsbD (27 + missingIndex mask) = true := by
  have pos : ∀ i, i < 64 → (0x78000000#64).getLsbD i = true →
      i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by decide +kernel
  unfold missingIndex
  split
  · exact ⟨by decide, by assumption⟩
  split
  · exact ⟨by decide, by assumption⟩
  split
  · exact ⟨by decide, by assumption⟩
  refine ⟨by decide, ?_⟩
  change mask.getLsbD 30 = true
  apply Classical.byContradiction
  intro no
  apply nz
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← bits, BitVec.getLsbD_and]
  by_cases bit : (0x78000000#64).getLsbD i = true
  · rcases pos i hi bit with rfl | rfl | rfl | rfl <;> simp_all
  simp [bit]

theorem NativeRanking.ranking {rank missing : α → W} (h : NativeRanking g closed rank missing) :
    Ranking g closed (fun x => (rank x).toNat) (fun x => missingIndex (missing x)) where
  roots := h.roots
  edge x hx y e := by
    obtain ⟨hy, step⟩ := h.edge x hx y e
    refine ⟨hy, ?_⟩
    rcases step with down | ⟨flat, same, nz, bits, lacks⟩
    · exact .inl down
    obtain ⟨bound, bit⟩ := selected nz bits
    exact .inr ⟨congrArg BitVec.toNat flat, congrArg missingIndex same, lacks _ bound bit⟩

end GenericLasso.SCC
