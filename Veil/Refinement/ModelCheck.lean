module

public import Veil.Refinement.ActionMap
public import Veil.Core.Tools.ModelChecker.Concrete.MapReduce
public import Veil.Util.Multiprocessing

/-!
# Checking a supplied state relation and action map

The parallel search enumerates the reachable concrete states. For each of
their listed abstract images we check the outgoing concrete edges against
the abstract transitions selected by the action map. A completed verdict
is equivalent to initialization and CSLib simulation for this relation.
-/

public section
namespace Veil.Refinement

open CSLib ModelChecker ModelChecker.Concrete

variable {ρ σ l ε ρ' τ k ε' : Type} {th : ρ} {th' : ρ'}
  (c : Executable ρ σ l ε th) (a : Executable ρ' τ k ε' th')
  (m : RefinementMap σ τ l k)

/-- The supplied relation on reachable concrete states. There is no search
for a smaller relation and no restriction to reachable abstract images. -/
@[expose] def RefinementMap.related (s : σ) (u : τ) : Prop :=
  c.reachable s ∧ u ∈ m.states s

/-- Initialization is Veil's extra obligation. The step obligation is exactly
CSLib's predicate on the supplied relation and the two presented LTSs. -/
@[expose] def MappedSimulation : Prop :=
  (∀ s ∈ c.initStates, ∃ u ∈ a.initStates, m.related c s u) ∧
  m.actions.Simulates c a (m.related c)

private abbrev StepsMatch (p : σ × τ) :=
  ∀ e ∈ (c.tr th p.1).successes, ∃ v ∈ m.states e.2,
    m.actions.Matches a p.2 e.1 v

private theorem simulation_iff :
    MappedSimulation c a m ↔
      (∀ s ∈ c.initStates, ∃ u ∈ a.initStates, u ∈ m.states s) ∧
      ∀ p : σ × τ, m.related c p.1 p.2 → StepsMatch c a m p := by
  rw [MappedSimulation, ActionMap.simulates_iff]
  constructor
  · rintro ⟨init, sim⟩
    constructor
    · intro s hs
      obtain ⟨u, hu, _, hm⟩ := init s hs
      exact ⟨u, hu, hm⟩
    · rintro ⟨s,u⟩ hr ⟨label,t⟩ ht
      obtain ⟨v, hstep, _, hv⟩ := sim s u hr (label,t) ht
      exact ⟨v, hv, hstep⟩
  · rintro ⟨init, steps⟩
    constructor
    · intro s hs
      obtain ⟨u, hu, hm⟩ := init s hs
      exact ⟨u, hu, .init s hs, hm⟩
    · rintro s u hr ⟨label,t⟩ ht
      obtain ⟨v, hv, hstep⟩ := steps (s,u) hr (label,t) ht
      exact ⟨v, hstep, .step _ _ hr.1 ⟨label, ht⟩, hv⟩

/-- Retain the failing abstract source as well as the concrete edge. -/
inductive Mismatch (σ τ l : Type) where
  | initial (state : σ)
  | step (before : σ) (source : τ) (label : l) (after : σ)
deriving Repr, Inhabited, DecidableEq, Hashable

structure CheckResult (σ τ l : Type) where
  explored : Nat
  mismatch : Option (Mismatch σ τ l)
deriving Repr

@[expose] def CheckResult.refines (r : CheckResult σ τ l) : Bool := r.mismatch.isNone

abbrev CertifiedResult :=
  {r : CheckResult σ τ l // r.refines = true ↔ MappedSimulation c a m}

/-- A completed check certifies both positive and negative verdicts. -/
theorem checkRefinement_iff (result : CertifiedResult c a m) :
    result.val.refines = true ↔ MappedSimulation c a m := result.property

/-- Carry the equivalence with the remaining obligations to make the scan
tail-recursive. Each related source pair is checked independently. -/
private def checkPairs [DecidableEq τ] (cancel : IO.CancelToken) (goal : Prop) (pairs : List (σ × τ))
    (remaining : goal ↔ ∀ p ∈ pairs, StepsMatch c a m p) :
    IO (Option {why : Option (Mismatch σ τ l) // why = none ↔ goal}) := do
  if ← cancel.isSet then return none
  match hs : pairs with
  | [] => return some ⟨none, by simp [remaining, hs]⟩
  | (s,u) :: rest =>
    have next : goal ↔ StepsMatch c a m (s,u) ∧ ∀ p ∈ rest, StepsMatch c a m p := by
      rw [remaining, hs, List.forall_mem_cons]
    let edges := (c.tr th s).successes
    if empty : edges.isEmpty then
      return ← checkPairs cancel goal rest (by
        rw [next, and_iff_right]
        unfold edges at empty
        simp [StepsMatch, List.isEmpty_iff.mp empty])
    let some ⟨test, correct⟩ ← m.actions.prepare a u cancel | return none
    let bad := edges.find? fun e => !(m.states e.2).any (test e.1)
    have ok : bad = none ↔ StepsMatch c a m (s,u) := by
      simp [bad, edges, List.find?_eq_none, StepsMatch, correct]
    match h : bad with
    | some (label,t) =>
      return some ⟨some (.step s u label t), by simp only [next, ← ok, h, reduceCtorEq, false_and]⟩
    | none => checkPairs cancel goal rest (by rw [next, and_iff_right (ok.mp h)])

/-- The parallel search expects integer failures. Keep only successful actions,
exactly the edges of the observed LTS. -/
private def successful : Executable ρ σ l Int th where
  initStates := c.initStates
  tr theory s := ⟨(c.tr theory s).successes, []⟩

private theorem successful_reachable (s : σ) : (successful c).reachable s ↔ c.reachable s := by
  constructor <;> intro hr <;> induction hr with
  | init s h => exact .init s h
  | step s t _ hn ih =>
    obtain ⟨label, ht⟩ := hn
    exact .step _ _ ih ⟨label, ht⟩

variable [DecidableEq σ] [Hashable σ] [DecidableEq τ] [DecidableEq l] [Hashable l] [Display l]

/-- Enumerate exactly the reachable states, with full states as keys so hash
collisions preserve distinct states. -/
private def explore {S : Type} [DecidableEq S] [Hashable S] (sys : Executable ρ S l Int th)
    (params : SearchParameters ρ S) (cfg : ParallelConfig) (progressId : Nat)
    (cancelTk : IO.CancelToken) :
    IO (Option {states : List S // ∀ p, p ∈ states ↔ sys.reachable p}) := do
  let _ : StateFingerprint S S := {
    beq := BEq.beq
    rfl := BEq.rfl
    eq_of_beq := LawfulBEq.eq_of_beq
    hash_eq := LawfulHashable.hash_eq
    view := id }
  let ⟨ctx, _⟩ ← breadthFirstSearchParallel (T := LabelHashMap l) (σₕ := S)
    (Shard := HAMTMapShard S (LogEntry S l)) params sys cfg
    progressId cancelTk
  match done : ctx.val.base.finished with
  | some .exploredAllReachableStates =>
    return some ⟨ctx.val.globalSeen.toList, by
      intro p
      rw [ShardedUSize.mem_toList]
      constructor
      · intro hp
        obtain ⟨s, hs, rfl⟩ := ctx.property.1.visited_sound p hp
        exact hs
      · exact MapReduceSearchContextMainInvariants.bfs_completeness ctx.property.1 done
          (fun _ _ _ _ eq => eq) p⟩
  | some (.earlyTermination .cancelled) => return none
  | _ =>
    throw (IO.userError "Refinement search ended before exploring the reachable states")

def checkRefinementWithProgress (cfg : ParallelConfig) (progressId : Nat) (cancel : IO.CancelToken) :
    IO (Option (CertifiedResult c a m)) := do
  let bad := c.initStates.find? fun s => !a.initStates.any (fun u => (m.states s).contains u)
  have init : bad = none ↔ ∀ s ∈ c.initStates, ∃ u ∈ a.initStates, u ∈ m.states s := by
    simp [bad, List.find?_eq_none]
  match h : bad with
  | some s =>
    return some ⟨⟨0, some (.initial s)⟩, by
      simp [CheckResult.refines, simulation_iff, ← init, h]⟩
  | none =>
    let some ⟨states, complete⟩ ← explore (successful c)
      { invariants := [], earlyTerminationConditions := [] } cfg progressId cancel | return none
    let pairs := states.flatMap fun s => (m.states s).map (s, ·)
    have cover (p : σ × τ) : p ∈ pairs ↔ m.related c p.1 p.2 := by
      rcases p with ⟨s,u⟩
      simp [pairs, List.mem_flatMap, complete, successful_reachable, RefinementMap.related]
    let some ⟨why, correct⟩ ← checkPairs c a m cancel _ pairs Iff.rfl | return none
    return some ⟨⟨states.length, why⟩, by
      simp only [CheckResult.refines, Option.isNone_iff_eq_none, correct, cover,
        simulation_iff, ← init, h, true_and]⟩

/-- Decide initialization and CSLib simulation for a supplied refinement map. -/
def checkRefinement : IO (CertifiedResult c a m) := do
  let ⟨progressId, cancel⟩ ← allocProgressInstance (.modelCheck {})
  try
    let some r ← checkRefinementWithProgress c a m { numSubTasks := ← getNumCores } progressId cancel
      | throw (IO.userError "Refinement search cancelled")
    return r
  finally
    progressRegistry.modify (·.erase progressId)

end Veil.Refinement

/-! ## State-only product characterization

For a functional projection and `.stuttering`, the general criterion is also
equivalent to safety of the original refinement product, even on infinite graphs.
-/

namespace Veil.Refinement

variable {ρ σ l ε ρ' τ k ε' : Type} {th : ρ} {th' : ρ'}
  (c : Executable ρ σ l ε th) (a : Executable ρ' τ k ε' th') (project : σ → τ)
  [BEq τ] [LawfulBEq τ]

/-- Non-error product states record the abstract state selected by the map. -/
inductive ProductState (σ τ l : Type) where
  | paired (concrete : σ) (abstract : τ)
  | error (why : Mismatch σ τ l)
deriving DecidableEq, Hashable, Repr, Inhabited

def ProductState.mismatch : ProductState σ τ l → Option (Mismatch σ τ l)
  | .paired .. => none
  | .error why => some why

private def initialNode (s : σ) : ProductState σ τ l :=
  if project s ∈ a.initStates then .paired s (project s) else .error (.initial s)

private def matchesStep (out : List (k × τ)) (before after : τ) : Bool :=
  before == after || out.any (fun edge => edge.2 == after)

private def successorNode (out : List (k × τ)) (s : σ) (u : τ) (edge : l × σ) :
    ProductState σ τ l :=
  if matchesStep out u (project edge.2) then .paired edge.2 (project edge.2)
  else .error (.step s u edge.1 edge.2)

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

theorem refinementProduct_safe_iff :
    (∀ why, ¬ (refinementProduct c a project).reachable (.error why)) ↔
      MappedSimulation c a { states := fun s => [project s], actions := .stuttering } := by
  rw [product_safe_iff, simulation_iff]
  simp [MapsSteps, RefinementMap.related, StepsMatch, matches_iff, ActionMap.Matches]

end Veil.Refinement
