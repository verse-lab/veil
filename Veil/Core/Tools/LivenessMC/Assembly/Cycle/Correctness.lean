module

public import Graph
public import TemporalResult

@[expose] public section

namespace GenericLasso.Fast
open GenericLace.Native Lasso Veil.LivenessMC

variable {α ρ σ κ : Type} {g : Graph α} {pack : Phase α → W} {initial keys : List W}
  {rows : Rows} {m : LassoSpec.Model ρ σ κ} {roots : Lean.Name → List W}

private theorem Implements.sound (h : Implements g pack initial rows) {k : W}
    (path : Reach rows initial k) :
    ∃ s, Visits g.roots g.succ g.marks s ∧ pack s = k := by
  induction path with
  | root mem =>
    rw [h.roots] at mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, .root hx, rfl⟩
  | step prev row mem ih =>
    obtain ⟨s, hs, rfl⟩ := ih
    by_cases acc : Accept g.required s
    · rw [h.failure _ hs acc] at row
      contradiction
    rw [h.expand _ hs acc, Option.some.injEq] at row
    subst row
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
    exact ⟨t, .step hs ((g.mem_children _ _).mp ht), rfl⟩

private theorem Implements.no_early_stop (h : Implements g pack initial rows)
    (safe : ¬∃ k, Reach rows initial k ∧ rows k = none)
    {s : Phase α} (hs : Visits g.roots g.succ g.marks s) : Reach rows initial (pack s) := by
  induction hs with
  | root mem =>
    apply Reach.root
    rw [h.roots]
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  | step prev edge ih =>
    have no := fun acc => safe ⟨_, ih, h.failure _ prev acc⟩
    exact .step ih (h.expand _ prev no) (List.mem_map.mpr ⟨_, (g.mem_children _ _).mpr edge, rfl⟩)

theorem Implements.cycle (h : Implements g pack initial rows) :
    (∃ k, Reach rows initial k ∧ rows k = none) ↔ g.hasCycle := by
  rw [Graph.hasCycle, ← visits_iff]
  constructor
  · rintro ⟨k, path, fail⟩
    obtain ⟨s, hs, rfl⟩ := h.sound path
    refine ⟨s, hs, Classical.byContradiction fun no => ?_⟩
    rw [h.expand _ hs no] at fail
    contradiction
  · rintro ⟨s, hs, acc⟩
    exact Classical.byContradiction fun safe =>
      safe ⟨_, h.no_early_stop safe hs, h.failure _ hs acc⟩

/-- At every completed budget the return register decides existence of a
violating infinite run. One more unit than the key space always suffices. -/
theorem Task.correct (h : Task m keys roots rows) {p : LivenessProperty ρ σ κ}
    (hp : p ∈ m.properties) (fuel : W) :
    let out := logged rows fuel.toNat (roots p.name)
    (keys.length < fuel.toNat → out.code ≠ 0) ∧
    (out.code ≠ 0 → (out.code = 1 ↔ m.ViolatingRun p)) := by
  obtain ⟨_, _, _, semantic, impl⟩ := h.properties p hp
  simp only [logged_code]
  exact ⟨fun enough => (complete h.valid (h.member p hp) _ enough).1,
    fun finished => (correct_of_ne_zero _ finished).trans (impl.cycle.trans semantic.symm)⟩

/-- Decode only the data returned by the linked function. Code 0 is
inconclusive. A failed search reads parents until the initial key. -/
def report (witness : Witness σ) (name : Lean.Name) (out : Output) :
    Option (EmptinessResult σ) :=
  if out.code = 0 then none
  else if out.code = 1 then do
    let path ← readPath out
    let (stem, loop) ← witness name path
    return .nonEmpty stem loop
  else some (.empty (out.code - 2))

theorem Task.checks (h : Task m keys roots rows)
    {witness : Witness σ} (decodes : WitnessCorrect m roots rows witness)
    {returns : List W → W → Output → Prop}
    (calls : ∀ p ∈ m.properties, ∀ fuel : W,
      returns (roots p.name) fuel (logged rows fuel.toNat (roots p.name))) :
    Checks m (.ofNat 64 (keys.length + 1)) (report witness) (fun name => returns (roots name)) := by
  refine ⟨h.assumptions, ?_⟩
  intro p hp fuel
  let out := logged rows fuel.toNat (roots p.name)
  refine ⟨out, calls p hp fuel, ?_⟩
  have enough : keys.length < fuel.toNat → out.code ≠ 0 := (h.correct hp fuel).1
  by_cases zero : out.code = 0
  · have limit := h.size
    have low : fuel.toNat ≤ keys.length := Nat.le_of_not_gt fun gt => enough gt zero
    simp [report, zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : keys.length + 1 < 2^64)]
    omega
  by_cases bad : out.code = 1
  · obtain ⟨xs, read, path, fail⟩ :=
      logged_path h.valid (h.member p hp) (h.small p hp) fuel.toNat bad
    obtain ⟨stem, loop, eq, counterexample⟩ := decodes p hp xs out.bad path fail
    have read' : readPath out = some xs := read
    simpa [report, zero, bad, read', eq, LassoSpec.Model.Sound] using counterexample
  · have holds : m.Holds p := by
      intro r run
      exact Classical.byContradiction fun violation =>
        bad (((h.correct hp fuel).2 zero).mpr ⟨r, run, violation⟩)
    simpa [report, zero, bad, LassoSpec.Model.Sound] using holds

end GenericLasso.Fast
