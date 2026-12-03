module

public import Veil.Refinement.Stuttering
public import Veil.Core.Tools.ModelChecker.Concrete.MapReduce
public import Veil.Util.Multiprocessing

/-!
# Model checking a supplied refinement map

For `Init /\ [][Next]_vars`, check the image of every concrete initial state
and each edge out of a reachable concrete state. An abstract edge may stutter.
The checker uses the successful transitions of Veil's executable systems.
-/

public section
namespace Veil.Refinement

open RelationalTransitionSystem CSLib

/-- The executable representation generated for a concrete Veil instance. -/
abbrev Executable (ρ σ l ε : Type) (th : ρ) :=
  EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε l (Transitions l ε σ) th

/-- A failing initial state or an unmatched reachable concrete action. -/
inductive Mismatch (σ l : Type) where
  | initial (state : σ)
  | step (before : σ) (label : l) (after : σ)
deriving Repr, Inhabited, DecidableEq, Hashable

structure CheckResult (σ l : Type) where
  explored : Nat
  mismatch : Option (Mismatch σ l)
deriving Repr, Inhabited

def CheckResult.refines (r : CheckResult σ l) : Bool := r.mismatch.isNone

variable {ρ σ l ε ρ' τ k ε' : Type} {th : ρ} {th' : ρ'}
  (c : Executable ρ σ l ε th) (a : Executable ρ' τ k ε' th') (project : σ → τ)
  [BEq τ] [LawfulBEq τ]

/-- Non-error product states record the abstract state selected by the map. -/
inductive ProductState (σ τ l : Type) where
  | paired (concrete : σ) (abstract : τ)
  | error (why : Mismatch σ l)
deriving DecidableEq, Hashable, Repr, Inhabited

def ProductState.mismatch : ProductState σ τ l → Option (Mismatch σ l)
  | .paired .. => none
  | .error why => some why

private def initialNode (s : σ) : ProductState σ τ l :=
  if project s ∈ a.initStates then .paired s (project s) else .error (.initial s)

private def matchesStep (out : List (k × τ)) (before after : τ) : Bool :=
  before == after || out.any (fun edge => edge.2 == after)

private def successorNode (out : List (k × τ)) (s : σ) (u : τ) (edge : l × σ) :
    ProductState σ τ l :=
  if matchesStep out u (project edge.2) then .paired edge.2 (project edge.2)
  else .error (.step s edge.1 edge.2)

/-- Turn refinement of safety specifications into the invariant that an error state
is unreachable. Every successful concrete action contributes an edge, including
actions for which the abstract system has no matching successor. -/
def refinementProduct : Executable ρ (ProductState σ τ l) l Int th where
  initStates := c.initStates.map (initialNode a project)
  tr theory
    | .error _ => ⟨[], []⟩
    | .paired s u =>
      let out := (a.tr th' u).successes
      ⟨(c.tr theory s).successes.map (fun e => (e.1, successorNode project out s u e)), []⟩

private theorem matches_iff (u v : τ) :
    matchesStep (a.tr th' u).successes u v = true ↔ (a.toRelational.stutteringLTS th').Tr u () v := by
  simp only [matchesStep, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Prod.exists]
  constructor
  · rintro (rfl | ⟨k, _, hk, rfl⟩)
    · exact .refl
    · exact .single ⟨k, hk⟩
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | single hn =>
      obtain ⟨k, hk⟩ := hn
      exact Or.inr ⟨k, _, hk, rfl⟩

private abbrev MapsSteps :=
  (∀ s ∈ c.initStates, project s ∈ a.initStates) ∧
  ∀ s, c.reachable s → ∀ e ∈ (c.tr th s).successes,
    matchesStep (a.tr th' (project s)).successes (project s) (project e.2) = true

private theorem product_safe_iff :
    (∀ why, ¬ (refinementProduct c a project).reachable (.error why)) ↔ MapsSteps c a project := by
  let prod := refinementProduct c a project
  constructor
  · intro safe
    have root (s : σ) (hi : s ∈ c.initStates) : prod.reachable (initialNode a project s) :=
      .init _ (List.mem_map_of_mem hi)
    have edge (s t : σ) (l : _) (hr : prod.reachable (.paired s (project s)))
        (ht : (l,t) ∈ (c.tr th s).successes) :
        prod.reachable (successorNode project (a.tr th' (project s)).successes s (project s) (l,t)) :=
      .step _ _ hr ⟨l, List.mem_map_of_mem (f := fun e => (e.1, successorNode project
        (a.tr th' (project s)).successes s (project s) e)) ht⟩
    have hi (s : σ) (h : s ∈ c.initStates) : project s ∈ a.initStates := by
      by_contra hn
      exact safe _ (by simpa [initialNode, hn] using root s h)
    have allowed (s t : σ) (l : _) (hr : prod.reachable (.paired s (project s)))
        (ht : (l,t) ∈ (c.tr th s).successes) :
        matchesStep (a.tr th' (project s)).successes (project s) (project t) = true := by
      by_contra hn
      exact safe _ (by simpa [successorNode, hn] using edge s t l hr ht)
    refine ⟨hi, ?_⟩
    intro s hr
    have lift : prod.reachable (.paired s (project s)) := by
      induction hr with
      | init s h => simpa [initialNode, hi s h] using root s h
      | step s t _ he ih =>
        obtain ⟨l, ht⟩ := he
        simpa [successorNode, allowed s t l ih ht] using edge s t l ih ht
    exact fun ⟨l,t⟩ ht => allowed s t l lift ht
  · rintro ⟨hi, matchEdge⟩ why hr
    let inv : ProductState σ τ l → Prop
      | .error _ => False
      | .paired s u => c.reachable s ∧ project s = u
    suffices ∀ p, prod.reachable p → inv p from this _ hr
    intro p hp
    induction hp with
    | init p h =>
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      simpa [initialNode, hi s hs, inv] using (show c.reachable s from .init _ hs)
    | step p q _ he ih =>
      obtain ⟨label, he⟩ := he
      cases p with
      | error _ => exact False.elim ih
      | paired s u =>
        obtain ⟨hs, rfl⟩ := ih
        obtain ⟨⟨l,t⟩, ht, eq⟩ := List.mem_map.mp he
        cases eq
        simpa [successorNode, matchEdge s hs (l,t) ht, inv] using
          (show c.reachable t from .step _ _ hs ⟨l, ht⟩)

/-- An initialized CSLib simulation whose pairs agree with the supplied map. -/
def MappedSimulation : Prop := ∃ R : σ → τ → Prop,
  (∀ s t, R s t → project s = t) ∧
  (∀ s, c.toRelational.init th s → ∃ t, a.toRelational.init th' t ∧ R s t) ∧
  LTS.IsSimulation (c.toRelational.stutteringLTS th) (a.toRelational.stutteringLTS th') R

/-- The product's safety invariant is equivalent to existence of a refinement
relation for this map, even for infinite systems. -/
theorem refinementProduct_safe_iff :
    (∀ why, ¬ (refinementProduct c a project).reachable (.error why)) ↔ MappedSimulation c a project := by
  rw [product_safe_iff]
  constructor
  · rintro ⟨hi, steps⟩
    refine ⟨fun s t => c.reachable s ∧ project s = t, fun _ _ h => h.2,
      fun s hs => ⟨project s, hi s hs, .init s hs, rfl⟩, ?_⟩
    rintro s _ ⟨hr, rfl⟩ event t step
    cases step with
    | refl => exact ⟨project s, .refl, hr, rfl⟩
    | single hn =>
      obtain ⟨l, ht⟩ := hn
      exact ⟨project t, (matches_iff a _ _).mp (steps s hr (l,t) ht), .step _ _ hr ⟨l, ht⟩, rfl⟩
  · rintro ⟨R, graph, hi, sim⟩
    have related (s : σ) (hr : c.reachable s) : R s (project s) := by
      induction hr with
      | init s hs =>
        obtain ⟨t, _, h⟩ := hi s hs
        exact (graph s t h) ▸ h
      | step s t _ hn ih =>
        obtain ⟨u, _, hu⟩ := sim ih () t (.single hn)
        exact (graph t u hu) ▸ hu
    constructor
    · intro s hs
      obtain ⟨t, ht, h⟩ := hi s hs
      exact (graph s t h) ▸ ht
    · rintro s hr ⟨l,t⟩ ht
      obtain ⟨u, ha, hu⟩ := sim (related s hr) () t (.single ⟨l, ht⟩)
      exact (matches_iff a _ _).mpr (graph t u hu ▸ ha)

open ModelChecker Concrete

/-- A completed search carries the equivalence between its verdict and the
existence of a simulation respecting the map. -/
abbrev CertifiedResult :=
  {r : CheckResult σ l // r.refines = true ↔ MappedSimulation c a project}

private def resultOfSearch (states : List (ProductState σ τ l))
    (complete : ∀ p, p ∈ states ↔ (refinementProduct c a project).reachable p) :
    CertifiedResult c a project :=
  ⟨⟨states.length, states.findSome? ProductState.mismatch⟩, by
    rw [← refinementProduct_safe_iff]
    simp only [CheckResult.refines, Option.isNone_iff_eq_none, List.findSome?_eq_none_iff, complete]
    constructor
    · intro h why hr
      cases h (.error why) hr
    · intro safe p hr
      cases p with
      | error why => exact (safe why hr).elim
      | paired _ _ => rfl⟩

section
variable [DecidableEq σ] [Hashable σ] [DecidableEq τ] [Hashable τ]
  [DecidableEq l] [Hashable l] [Display l]

/-- Search the product using a caller's progress and cancellation handles. Only a
complete search returns a certified verdict. Full states serve as keys, so hash
collisions preserve distinct states. -/
def checkRefinementWithProgress (cfg : ParallelConfig) (progressId : Nat) (cancelTk : IO.CancelToken) :
    IO (Option (CertifiedResult c a project)) := do
  let S := ProductState σ τ l
  let _ : StateFingerprint S S := {
    beq := BEq.beq
    rfl := BEq.rfl
    eq_of_beq := LawfulBEq.eq_of_beq
    hash_eq := LawfulHashable.hash_eq
    view := id }
  let sys := refinementProduct c a project
  let params : SearchParameters ρ S := {
    invariants := [{ name := `refinement, property := fun _ p => p.mismatch.isNone = true }]
    earlyTerminationConditions := [] }
  let ⟨ctx, _⟩ ← breadthFirstSearchParallel (T := LabelHashMap l) (σₕ := S)
    (Shard := HAMTMapShard S (LogEntry S l)) params sys cfg
    progressId cancelTk
  match done : ctx.val.base.finished with
  | some .exploredAllReachableStates =>
    return some <| resultOfSearch c a project ctx.val.globalSeen.toList (by
      intro p
      rw [ShardedUSize.mem_toList]
      constructor
      · intro hp
        obtain ⟨s, hs, rfl⟩ := ctx.property.1.visited_sound p hp
        exact hs
      · exact MapReduceSearchContextMainInvariants.bfs_completeness ctx.property.1 done
          (fun _ _ _ _ eq => eq) p)
  | some (.earlyTermination .cancelled) => return none
  | _ =>
    throw (IO.userError "Refinement search ended before exploring the reachable product")

/-- Run the parallel refinement check from Lean code. -/
def checkRefinement : IO (CertifiedResult c a project) := do
  let ⟨progressId, cancelTk⟩ ← allocProgressInstance (.modelCheck {})
  try
    let some r ← checkRefinementWithProgress c a project { numSubTasks := ← getNumCores } progressId cancelTk
      | throw (IO.userError "Refinement search cancelled")
    return r
  finally
    progressRegistry.modify (·.erase progressId)

end

omit [BEq τ] [LawfulBEq τ] in
/-- Both directions apply to the value returned by the executable checker. -/
theorem checkRefinement_iff_exists (result : CertifiedResult c a project) :
    result.val.refines = true ↔ MappedSimulation c a project := result.property

end Veil.Refinement
