module

public import Omega

/-!
For a state eventuality, the negated property has a one-state monitor.
It disables all transitions at states satisfying the atom and allows
everything else. The proof uses the same labelled runs as the general
product in `Omega`, so no concrete TGBA needs to reduce in the kernel.
-/

@[expose] public section

namespace LassoSpec.Model
open Lasso Veil.LivenessMC

variable {ρ σ κ : Type}

/-- Use the same graph for the stem and the repeating part, so the region
lasso indexing theorem applies to ordinary accepting cycles as well. -/
def region {init : List σ} {succ : σ → Array σ} {marks : σ → σ → Std.HashSet Nat} {n : Nat}
    (cycle : TAcceptingCycle init succ marks n) :
    TRegionCycle init succ succ marks marks n :=
  ⟨cycle.stem, cycle.cycle, cycle.stem_nonempty, cycle.cycle_nonempty,
    cycle.stem_head_initial, cycle.stem_chain, cycle.overlap, cycle.cycle_chain,
    cycle.cycle_back, cycle.cycle_covers_marks⟩

/-- Read a lasso as an infinite sequence of adjacent vertices. The
additional marks are immaterial when only the transitions are needed. -/
private theorem run_of_cycle {init : List σ} {succ : σ → Array σ}
    {marks : σ → σ → Std.HashSet Nat} {n : Nat}
    (cycle : TAcceptingCycle init succ marks n) :
    ∃ r : Nat → σ, r 0 ∈ init ∧ (∀ t, r (t+1) ∈ succ (r t)) ∧
      ∀ t, lassoAt cycle.stem cycle.cycle t = some (r t) := by
  let rc : TRegionCycle init succ succ (fun _ _ => ∅) (fun _ _ => ∅) 0 :=
    ⟨cycle.stem, cycle.cycle, cycle.stem_nonempty, cycle.cycle_nonempty,
      cycle.stem_head_initial, cycle.stem_chain, cycle.overlap, cycle.cycle_chain,
      cycle.cycle_back, by intro m hm; omega⟩
  let graph : TOASpec σ (σ × σ) Unit 0 := {
    src := Prod.fst
    dst := Prod.snd
    valid := fun e => e.2 ∈ succ e.1
    initial := fun s => s ∈ init
    labelCompat := fun _ _ => True
    acceptMark := Fin.elim0
  }
  let witness : TEdgeWitness graph succ (fun _ _ => ∅) := {
    stepEdge := Prod.mk
    stepEdge_spec := fun h => ⟨h, rfl, rfl⟩
    markEdge := fun s t _ => (s,t)
    markEdge_spec := by intro _ _ _ h; omega
  }
  have valid := rc.toTValidLasso witness witness (fun h => h)
  refine ⟨fun n => (valid.run n).1, valid.run_isRun.1, fun n => ?_,
    rc.toTValidLasso_run_src witness witness (fun h => h)⟩
  have link : (valid.run n).2 = (valid.run (n+1)).1 := valid.run_trans n
  dsimp only
  rw [← link]
  exact valid.run_valid n

variable (m : Model ρ σ κ) (p : LivenessProperty ρ σ κ)

/-- Totalize the system before applying the monitor. A deadlock stutters
only if the atom is still false there. -/
abbrev avoidingSucc (i : Nat) (s : σ) : Array σ :=
  if (m.labels p s).contains i then #[] else totalizeSucc (sysSucc m.restricted) s

private theorem mem_avoidingSucc (i : Nat) (s t : σ) :
    t ∈ m.avoidingSucc p i s ↔
      i ∉ m.labels p s ∧ t ∈ totalizeSucc (sysSucc m.restricted) s := by
  simp only [avoidingSucc, Std.HashSet.mem_iff_contains]
  split <;> simp_all

private theorem mem_totalized (s t : σ) :
    t ∈ totalizeSucc (sysSucc m.restricted) s ↔
      ∃ e ∈ LSys.totalize (m.steps p) s, e.2 = t := by
  rw [← targets_sysStepsLabelled m.restricted (edgeLabelling p), ← LSys.targets_totalize]
  exact Array.mem_map

/-- The state sequence read from this particular avoiding cycle is a
violation. No choice of a different path, initial state or loop is needed. -/
theorem avoiding_counterexample (i : Nat) (hφ : p.φ = .eventually (.atom i))
    (hi : p.isEdgeAtom i = false) {marks : σ → σ → Std.HashSet Nat} {n : Nat}
    (cycle : TAcceptingCycle m.restricted.initStates (m.avoidingSucc p i) marks n) :
    ∃ r : Nat → LSys.Edge Nat σ,
      (LSys.toSpec (m.steps p) m.restricted.initStates (m.labels p)).isRun r ∧
      ¬ Formula.directSatisfies (LSys.valuation (m.labels p) r) p.φ ∧
      ∀ t, lassoAt cycle.stem cycle.cycle t = some (r t).1 := by
  obtain ⟨r, hinit, hstep, indexed⟩ := run_of_cycle cycle
  have avoid := fun n => (m.mem_avoidingSucc p i _ _).mp (hstep n)
  obtain ⟨edges, he⟩ := Classical.axiomOfChoice fun n =>
    (m.mem_totalized p _ _).mp (avoid n).2
  refine ⟨fun n => (r n, edges n), (by rw [LSys.toSpec_isRun_iff]; exact ⟨hinit, he⟩), ?_, indexed⟩
  simp only [hφ, Formula.directSatisfies, Lentil.exec.drop, Nat.zero_add, LSys.valuation,
    LSys.mem_letter, not_exists]
  intro n h
  rcases h with state | edge
  · exact (avoid n).1 state
  · have h := steps_edgeAtom m.restricted p _ _ (he n).1 i edge
    simp [hi] at h

/-- An infinite execution violating a state eventuality exists exactly
when some reachable cycle avoids the atom throughout the stem and loop. -/
theorem violatingRun_eventually_iff
    (fr : FiniteReach m.restricted.initStates (sysSucc m.restricted))
    (i : Nat) (hφ : p.φ = .eventually (.atom i)) (hi : p.isEdgeAtom i = false) :
    m.ViolatingRun p ↔ Nonempty (TAcceptingCycle m.restricted.initStates
      (m.avoidingSucc p i) (fun _ _ => ∅) 0) := by
  constructor
  · simp only [ViolatingRun, hφ, LSys.toSpec_isRun_iff, Formula.directSatisfies, Lentil.exec.drop,
      Nat.zero_add, LSys.valuation, LSys.mem_letter, not_exists]
    rintro ⟨r, ⟨hinit, hstep⟩, hbad⟩
    have fin : FiniteReach m.restricted.initStates (m.avoidingSucc p i) := by
      refine (finiteReach_totalizeSucc _ _ fr).subset ?_
      intro s hs
      induction hs with
      | base h => exact .base h
      | step _ ht ih => exact .step ih ((m.mem_avoidingSucc p i _ _).mp ht).2
    have steps : ∀ n, (r (n+1)).1 ∈ m.avoidingSucc p i (r n).1 := by
      intro n
      exact (m.mem_avoidingSucc p i _ _).mpr ⟨fun h => hbad n (.inl h),
        (m.mem_totalized p _ _).mpr ⟨(r n).2, hstep n⟩⟩
    obtain ⟨cycle, _⟩ := exists_TAcceptingCycle_of_run (σ := fun n => (r n).1)
      (edgeMarks := fun _ _ => ∅) (numMarks := 0) fin hinit steps (by intro _ h; omega)
    exact ⟨cycle⟩
  · rintro ⟨cycle⟩
    obtain ⟨r, ok, bad, _⟩ := m.avoiding_counterexample p i hφ hi cycle
    exact ⟨r, ok, bad⟩

end LassoSpec.Model
