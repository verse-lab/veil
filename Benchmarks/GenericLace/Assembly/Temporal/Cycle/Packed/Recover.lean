module

public import Graph
public import TemporalResult
public import Eventually

/-!
Generic decoding for accepting-cycle searches. Each parent path starts
with untracked keys. Its remaining keys are the targets of the tracked
edges, including the final return to the saved vertex. The proof below
keeps the path selected by the machine through to the infinite run.
-/

@[expose] public section

namespace GenericLasso.Packed
open GenericLasso.Fast GenericLace.Native Lasso Veil.LivenessMC

variable {α σ ρ κ : Type}

/-- Decoding only needs the state projection of a vertex and whether
the monitor is tracking a cycle. Neither operation has to read marks. -/
structure Reads (g : Graph α) (pack : Phase α → W) (project : α → σ)
    (view : W → σ) (tracking : W → Bool) : Prop where
  untracked : ∀ x, Visits g.roots g.succ g.marks (.prefix x) →
    view (pack (.prefix x)) = project x ∧ tracking (pack (.prefix x)) = false
  tracked : ∀ z x seen, Visits g.roots g.succ g.marks (.track z x seen) →
    view (pack (.track z x seen)) = project x ∧ tracking (pack (.track z x seen)) = true

/-- Move the closing vertex to the front of the repeating sequence.
Lasso also stores a copy of the loop entry before that sequence. -/
def recover (view : W → σ) (tracking : W → Bool) (xs : List W) :
    Option (List σ × List σ) := do
  let (tracked, stem) := xs.partition tracking
  let targets := tracked.map view
  let close ← targets.getLast?
  return (stem.map view, close :: close :: targets.dropLast)

variable {g : Graph α} {pack : Phase α → W} {project : α → σ}
  {view : W → σ} {tracking : W → Bool} {rows : Rows} {initial xs : List W} {k : W}

/-- A stem including both the initial vertex and its current endpoint. -/
private structure Stem (g : Graph α) (stem : List α) (x : α) : Prop where
  ne : stem ≠ []
  initial : stem.head ne ∈ g.roots
  chain : ∀ i, (hi : i + 1 < stem.length) → stem[i + 1] ∈ g.succ stem[i]
  last : stem.getLast ne = x

private theorem Stem.extend {stem : List α} {x y : α}
    (h : Stem g stem x) (edge : y ∈ g.succ x) : Stem g (stem ++ [y]) y := by
  refine ⟨by simp, ?_, chain_append_singleton stem y h.chain h.ne (h.last.symm ▸ edge), by simp⟩
  rw [head_append_singleton_eq stem y h.ne]
  exact h.initial

/-- The cycle path records sources. Its endpoint lies one edge beyond
its last entry. Every reported mark has been seen on one of those edges. -/
private structure Loop (g : Graph α) (path : List α) (z x : α) (seen : Nat → Prop) : Prop where
  ne : path ≠ []
  first : path.head ne = z
  chain : ∀ i, (hi : i + 1 < path.length) → path[i + 1] ∈ g.succ path[i]
  last : x ∈ g.succ (path.getLast ne)
  cover : ∀ m, seen m → ∃ (i : Nat) (hi : i < path.length),
    m ∈ g.marks path[i] ((path ++ [x])[i + 1]'(by simp; omega))

private theorem Loop.extend {path : List α} {z x y : α} {seen : Nat → Prop}
    (h : Loop g path z x seen) (edge : y ∈ g.succ x) :
    Loop g (path ++ [x]) z y (fun m => seen m ∨ m ∈ g.marks x y) := by
  refine ⟨by simp, (head_append_singleton_eq path x h.ne).trans h.first,
    chain_append_singleton path x h.chain h.ne h.last, by simpa using edge, ?_⟩
  intro m hm
  rcases hm with hm | hm
  · obtain ⟨i, hi, he⟩ := h.cover m hm
    have hnext : i + 1 < (path ++ [x]).length := by simp; omega
    refine ⟨i, by omega, ?_⟩
    rw [List.getElem_append_left hi, List.getElem_append_left hnext]
    exact he
  · refine ⟨path.length, by simp, ?_⟩
    simpa using hm

private def History (g : Graph α) (project : α → σ) (view : W → σ)
    (tracking : W → Bool) (xs : List W) : Phase α → Prop
  | .prefix x =>
    ∃ stem, Stem g stem x ∧
      (xs.filter (not ∘ tracking)).map view = stem.map project ∧
      (xs.filter tracking).map view = []
  | .track z x seen =>
    ∃ stem path, Stem g stem z ∧ Loop g path z x seen ∧
      (xs.filter (not ∘ tracking)).map view = stem.map project ∧
      (xs.filter tracking).map view = path.tail.map project ++ [project x]

private theorem history (impl : Implements g pack initial rows)
    (reads : Reads g pack project view tracking) (path : Path rows initial xs k) :
    ∃ s, pack s = k ∧ Visits g.roots g.succ g.marks s ∧ History g project view tracking xs s := by
  induction path with
  | root mem =>
    rw [impl.roots] at mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    obtain ⟨state, flag⟩ := reads.untracked x (.root hx)
    refine ⟨_, rfl, .root hx, [x], ⟨by simp, hx, by simp, rfl⟩, ?_, ?_⟩ <;> simp [flag, state]
  | step prev row mem ih =>
    obtain ⟨s, rfl, visited, hist⟩ := ih
    have openCycle : ¬Accept g.required s := by
      intro hit
      rw [impl.failure _ visited hit] at row
      contradiction
    rw [impl.expand _ visited openCycle, Option.some.injEq] at row
    subst row
    obtain ⟨t, child, rfl⟩ := List.mem_map.mp mem
    have edge := (g.mem_children _ _).mp child
    have visit := Visits.step visited edge
    refine ⟨t, rfl, visit, ?_⟩
    cases edge with
    | @skip x y e =>
      obtain ⟨stem, hstem, untracked, tracked⟩ := hist
      obtain ⟨state, flag⟩ := reads.untracked y visit
      refine ⟨stem ++ [y], hstem.extend e, ?_, ?_⟩ <;>
        simp [List.filter_append, flag, state, untracked, tracked]
    | @save x y e =>
      obtain ⟨stem, hstem, untracked, tracked⟩ := hist
      obtain ⟨state, flag⟩ := reads.tracked _ _ _ visit
      refine ⟨stem, [x], hstem, ⟨by simp, rfl, by simp, by simpa using e, ?_⟩, ?_, ?_⟩
      · exact fun _ h => ⟨0, by simp, h⟩
      all_goals simp [List.filter_append, flag, state, untracked, tracked]
    | @advance z x y seen e =>
      obtain ⟨stem, cycle, hstem, hcycle, untracked, tracked⟩ := hist
      obtain ⟨state, flag⟩ := reads.tracked _ _ _ visit
      refine ⟨stem, cycle ++ [x], hstem, hcycle.extend e, ?_, ?_⟩ <;>
        simp [List.filter_append, List.tail_append_of_ne_nil hcycle.ne, flag, state, untracked, tracked]

/-- Every accepting path from the assembly FIFO decodes to a real cycle
of this product, including all of its required transition marks. -/
theorem recover_cycle (impl : Implements g pack initial rows)
    (reads : Reads g pack project view tracking) (path : Path rows initial xs k)
    (fail : rows k = none) :
    ∃ ac : TAcceptingCycle g.roots g.succ g.marks g.required, ∃ loop,
      recover view tracking xs = some (ac.stem.map project, loop) ∧
      loop.tail = ac.cycle.map project := by
  obtain ⟨s, rfl, visited, hist⟩ := history impl reads path
  have hit : Accept g.required s := by
    apply Classical.byContradiction
    intro openCycle
    rw [impl.expand _ visited openCycle] at fail
    contradiction
  cases s with
  | «prefix» _ => contradiction
  | track z x seen =>
    obtain ⟨rfl, full⟩ := hit
    obtain ⟨stem, cycle, hstem, hcycle, untracked, tracked⟩ := hist
    refine ⟨{
      stem := stem
      cycle := cycle
      stem_nonempty := List.length_pos_iff.mpr hstem.ne
      cycle_nonempty := List.length_pos_iff.mpr hcycle.ne
      stem_head_initial := hstem.initial
      stem_chain := hstem.chain
      overlap := hstem.last.trans hcycle.first.symm
      cycle_chain := hcycle.chain
      cycle_back := hcycle.first.symm ▸ hcycle.last
      cycle_covers_marks := ?_ }, project z :: cycle.map project, ?_, rfl⟩
    · intro m hm
      obtain ⟨i, hi, he⟩ := hcycle.cover m (full m hm)
      refine ⟨i, hi, ?_⟩
      by_cases hlt : i + 1 < cycle.length
      · simpa only [Nat.mod_eq_of_lt hlt, List.getElem_append_left hlt] using he
      · have heq : i + 1 = cycle.length := by omega
        simpa [heq, ← hcycle.first, List.head_eq_getElem] using he
    · have eq : project z :: cycle.tail.map project = cycle.map project := by
        rw [← hcycle.first, ← List.map_cons, List.cons_head_tail]
      simp [recover, List.partition_eq_filter_filter, tracked, untracked]
      simpa using eq

/-- For any state eventuality the vertex is already a system state. -/
theorem recover_eventually (m : LassoSpec.Model ρ σ κ) (p : LivenessProperty ρ σ κ) (i : Nat)
    (formula : p.φ = .eventually (.atom i)) (state : p.isEdgeAtom i = false)
    {g : Graph σ} {pack : Phase σ → W} (impl : Implements g pack initial rows)
    (roots : g.roots = m.restricted.initStates) (succ : g.succ = m.avoidingSucc p i)
    (reads : Reads g pack id view tracking) (path : Path rows initial xs k)
    (fail : rows k = none) :
    ∃ stem loop, recover view tracking xs = some (stem, loop) ∧ m.Counterexample p stem loop := by
  obtain ⟨ac, loop, recovered, tail⟩ := recover_cycle impl reads path fail
  refine ⟨_, loop, recovered, ?_⟩
  simp only [LassoSpec.Model.Counterexample, tail, List.map_id]
  have counter := m.avoiding_counterexample p i formula state (marks := g.marks) (n := g.required)
  rw [← roots, ← succ] at counter
  rw [← roots]
  exact counter ac

/-- The generic TGBA product handles the full negated formula.
Projection of the decoded product vertices gives exactly the states of
the corresponding violating run, at every position. -/
theorem recover_product (m : LassoSpec.Model ρ σ κ) (p : LivenessProperty ρ σ κ)
    {pack : Phase (σ × Nat) → W} (impl : Implements (product m p) pack initial rows)
    (reads : Reads (product m p) pack Prod.fst view tracking)
    (path : Path rows initial xs k) (fail : rows k = none) :
    ∃ stem loop, recover view tracking xs = some (stem, loop) ∧ m.Counterexample p stem loop := by
  obtain ⟨ac, loop, recovered, tail⟩ := recover_cycle impl reads path fail
  refine ⟨_, loop, recovered, ?_⟩
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  let a := LassoSpec.automaton p
  let edges := TGBAProduct.edgeWitness a (m.steps p) (m.labels p) m.restricted.initStates
  let rc := LassoSpec.Model.region ac
  have valid := rc.toTValidLasso edges edges (fun h => h)
  obtain ⟨isRun, accepted⟩ := TGBAProduct.gsp_correct1 a (m.steps p) (m.labels p)
    m.restricted.initStates ⟨valid.run_isRun, valid.run_isAccepting⟩
  refine ⟨_, isRun, (Formula.toNNF_correct_neg _ p.φ).mpr
    ((ltl3ba_accepts _ (LassoSpec.automaton_spec p) _).mp accepted), ?_⟩
  intro n
  rw [tail, lassoAt_map]
  exact congrArg (Option.map Prod.fst) (rc.toTValidLasso_run_src edges edges (fun h => h) n)

end GenericLasso.Packed
