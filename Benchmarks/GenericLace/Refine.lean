module

public import Fifo
public import Specification
public import Link
import all Veil.Core.Tools.ModelChecker.Concrete.Sequential
import all Veil.Core.Tools.ModelChecker.Concrete.Checker

/-!
The compact FIFO retains just the ordered pending keys and the visited set.
The counterexample path and picks remain available by replaying the original
checker when the native result requests replay.
-/

@[expose] public section

namespace GenericLace.Native
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec

variable {ρ σ κ : Type}

def failFast : List EarlyTerminationCondition :=
  [.foundViolatingState, .assertionFailed, .deadlockOccurred]

def rowKeys (pack : σ → W) (r : Row σ κ) : Option (List W) :=
  if !r.violations.isEmpty || !r.errors.isEmpty || (r.successes.isEmpty && !r.terminating)
  then none else some (r.successes.map fun e => pack e.2)

/-- A tag is defined only for outcomes the compact search can produce.
In particular, replay always has a counterexample trace. -/
def checkedTag : Option (ModelCheckingResult ρ σ κ Nat) → Option Nat
  | none => some 0
  | some (.noViolationFound n .exploredAllReachableStates) => some (n + 2)
  | some (.foundViolation _ _ (some _) _) => some 1
  | _ => none

/-- The internal tag encoding is sufficient for all three equivalences. -/
theorem matchesLace_of_checkedTag {m : Model ρ σ κ} {returns : W → Nat → Prop}
    (h : ∀ fuel : W, ∃ code, returns fuel code ∧ some code = checkedTag (m.check fuel.toNat)) :
    MatchesLace m returns := by
  intro fuel
  obtain ⟨code, call, tag⟩ := h fuel
  refine ⟨code, call, ?_⟩
  generalize m.check fuel.toNat = result at tag ⊢
  cases result with
  | none => simp [checkedTag] at tag; simp [tag]
  | some result =>
    cases result with
    | noViolationFound n reason =>
      cases reason <;> simp [checkedTag] at tag
      simp [tag]
    | foundViolation k reason trace picks =>
      cases trace <;> simp [checkedTag] at tag
      simp [tag]
    | cancelled => simp [checkedTag] at tag

/-- The fallback is unreachable on models satisfying `ImplementsRows`, as proved by `search_tag`. -/
def resultTag (answer : Option (ModelCheckingResult ρ σ κ Nat)) : Nat :=
  (checkedTag answer).getD 1

/-- Supply the full ordered list of initial states, including duplicates.
Only reachable state keys are compared. An injective state encoding
suffices if the selected Lace fingerprint is also injective there. -/
structure ImplementsRows (m : Model ρ σ κ) (pack : σ → W) (rows : Rows) (roots : List σ) : Prop where
  initial : (reference m).initial () = ⟨[], roots⟩
  policy : m.params.earlyTerminationConditions = failFast
  keys : ∀ s t, (system m).reachable s → (system m).reachable t →
    (pack s = pack t ↔ m.fingerprint.view s = m.fingerprint.view t)
  expand : ∀ s, (system m).reachable s →
    rows (pack s) = rowKeys pack ((reference m).expand s)

private theorem repeat_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

section
variable {T : Type → Type} [fp : StateFingerprint σ Nat] [LabelTable κ T]
  {domain : σ → Prop} {pack : σ → W}

private abbrev Ctx (σ κ : Type) (T : Type → Type) [StateFingerprint σ Nat] [LabelTable κ T] :=
  SequentialSearchContext σ κ Nat T

private structure Sim (domain : σ → Prop) (pack : σ → W) (c : Ctx σ κ T) (f : Fifo) : Prop where
  running : c.base.finished = none
  clean : c.base.violatingStates = []
  queue : f.queue = c.queue.toList.map fun x => pack x.state
  reach : ∀ x ∈ c.queue.toList, domain x.state
  seen : ∀ s, domain s → (pack s ∈ f.seen ↔ fp.view s ∈ c.log)
  count : f.seen.length = c.log.size

/-- The first occurrence of each fingerprint contributes one queue item.
Lace prepends these items, so it visits the distinct roots in reverse order
of first occurrence. The log still records the original enumeration index. -/
private theorem Sim.seed_all (roots : List σ) (hr : ∀ s ∈ roots, domain s)
    (keys : ∀ s t, domain s → domain t → (pack s = pack t ↔ fp.view s = fp.view t))
    (n i : Nat) (reps : List (QueueItem Nat σ))
    (log : @Std.HashMap Nat (LogEntry Nat κ) fp.toBEq fp.toHashable) (f : Fifo)
    (queue : f.queue = reps.map fun x => pack x.state)
    (reach : ∀ x ∈ reps, domain x.state)
    (seen : ∀ s, domain s → (pack s ∈ f.seen ↔ fp.view s ∈ log))
    (count : f.seen.length = log.size) :
    let acc := roots.foldlIdx initialLogAndRepresentativesCoreSequential (reps, log) i
    Sim domain pack (T := T)
      ⟨BaseSearchContext.initial n, LabelTable.replicate κ default, acc.2, fQueue.ofList acc.1⟩
      ((roots.map pack).foldl Fifo.seed f) := by
  induction roots generalizing i reps log f with
  | nil =>
    refine ⟨rfl, rfl, ?_, ?_, seen, count⟩
    · simpa [fQueue.ofList, fQueue.toList] using queue
    · simpa [fQueue.ofList, fQueue.toList] using reach
  | cons s roots ih =>
    obtain ⟨hs, tail⟩ := List.forall_mem_cons.mp hr
    simp only [List.foldlIdx_cons, initialLogAndRepresentativesCoreSequential,
      List.map_cons, List.foldl_cons, Fifo.seed, Std.HashMap.contains_iff_mem]
    by_cases old : pack s ∈ f.seen
    · have mem := (seen s hs).mp old
      simp only [old, mem, ite_true]
      exact ih tail (i + 1) reps log f queue reach seen count
    · have mem := mt (seen s hs).mpr old
      simp only [old, mem, ite_false]
      apply ih tail
      · simp [queue]
      · exact List.forall_mem_cons.mpr ⟨hs, reach⟩
      · intro t ht
        simp only [List.mem_cons, seen t ht, keys t s ht hs, Std.HashMap.mem_insert]
        simp
        exact or_congr eq_comm Iff.rfl
      · simp [count, Std.HashMap.size_insert, mem]

private theorem Sim.initial (roots : List σ) (hr : ∀ s ∈ roots, domain s)
    (keys : ∀ s t, domain s → domain t → (pack s = pack t ↔ fp.view s = fp.view t)) :
    Sim domain pack (Engine.start (T := T) (κ := κ) roots) (start (roots.map pack)) := by
  simp only [Engine.start, initialLogAndRepresentativesSequential,
    Veil.List.foldlIdxWithLengthReturned_eq_foldlIdx, start]
  exact Sim.seed_all roots hr keys (0 + roots.length) 0 [] ∅ ⟨[], []⟩
    rfl (by simp) (by simp) (by simp)

private theorem Sim.neighbor {c : Ctx σ κ T} {f : Fifo}
    (sim : Sim domain pack c f)
    (keys : ∀ s t, domain s → domain t → (pack s = pack t ↔ fp.view s = fp.view t))
    (key depth idx : Nat) (l : κ) (s : σ) (hs : domain s) :
    Sim domain pack (c.tryExploreNeighbor key depth idx l s) (f.add (pack s)) := by
  unfold SequentialSearchContext.tryExploreNeighbor Fifo.add
  by_cases seen : pack s ∈ f.seen
  · have mem := (sim.seen s hs).mp seen
    simp only [Std.HashMap.contains_iff_mem, mem, seen, ite_true]
    exact ⟨sim.running, sim.clean, sim.queue, sim.reach, sim.seen, sim.count⟩
  · have mem := mt (sim.seen s hs).mpr seen
    simp only [Std.HashMap.contains_iff_mem, mem, seen, ite_false]
    constructor
    · exact sim.running
    · exact sim.clean
    · simp [sim.queue]
    · simp
      rintro x (hx | rfl)
      · exact sim.reach _ hx
      · exact hs
    · intro t ht
      simp only [List.mem_cons, sim.seen t ht, keys t s ht hs, Std.HashMap.mem_insert]
      simp
      exact or_congr eq_comm Iff.rfl
    · simp [sim.count, Std.HashMap.size_insert, mem]

private theorem Sim.children {c : Ctx σ κ T} {f : Fifo}
    (sim : Sim domain pack c f)
    (keys : ∀ s t, domain s → domain t → (pack s = pack t ↔ fp.view s = fp.view t))
    (key depth idx : Nat) (xs : List (κ × σ)) (ok : ∀ l t, (l, t) ∈ xs → domain t) :
    Sim domain pack (c.processSuccessors key depth idx xs)
      ((xs.map fun e => pack e.2).foldl Fifo.add f) := by
  induction xs generalizing c f idx with
  | nil => exact sim
  | cons x xs ih =>
    obtain ⟨l, s⟩ := x
    exact ih (sim.neighbor keys key (depth + 1) idx l s (ok l s (.head _))) (idx + 1)
      (fun l t h => ok l t (.tail _ h))

private def stopTag : EarlyTerminationReason Nat → Option Nat
  | .foundViolatingState .. | .assertionFailed .. | .deadlockOccurred .. => some 1
  | .reachedDepthBound .. | .cancelled => none

private def tag (c : Ctx σ κ T) : Option Nat :=
  match c.base.finished with
  | none => some 0
  | some .exploredAllReachableStates =>
    match c.base.violatingStates with
    | [] => some (c.log.size + 2)
    | _ => some 1
  | some (.earlyTermination reason) => stopTag reason

private theorem stopped (api : Callbacks σ κ) (c : Ctx σ κ T)
    (done : c.base.finished.isSome) (n : Nat) :
    Nat.repeat (Engine.step failFast api.expand) n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Engine.step _ _ (Nat.repeat _ n c) = c
    rw [ih, Engine.step, ite_eq_left (show c.base.hasFinished = true from done)]

omit fp in
private theorem rowKeys_assess (r : Row σ κ) (key depth : Nat) :
    match (Engine.assess failFast key depth r).2 with
    | some reason => rowKeys pack r = none ∧ stopTag reason = some 1
    | none => rowKeys pack r = some (r.successes.map fun e => pack e.2) ∧
              (Engine.assess failFast key depth r).1 = [] := by
  rcases r with ⟨(_|_), t, s, (_|_)⟩ <;> cases t <;> cases s <;> exact ⟨rfl, rfl⟩

private theorem Sim.search (api : Callbacks σ κ) (rows : Rows)
    (closed : Closed api domain)
    (keys : ∀ s t, domain s → domain t → (pack s = pack t ↔ fp.view s = fp.view t))
    (expand : ∀ s, domain s → rows (pack s) = rowKeys pack (api.expand s))
    (fuel : Nat) {c : Ctx σ κ T} {f : Fifo} (sim : Sim domain pack c f) :
    some (Native.search rows fuel f) = tag (Nat.repeat (Engine.step failFast api.expand) fuel c) := by
  induction fuel generalizing c f with
  | zero =>
    simp [Native.search, Nat.repeat, tag, sim.running]
  | succ n ih =>
    rw [repeat_succ]
    have dq := fQueue.dequeue?_spec c.queue
    have queue := sim.queue
    have reach := sim.reach
    rcases f with ⟨seen, q⟩
    dsimp only at queue
    subst q
    have notdone : c.base.hasFinished = false := by simp [BaseSearchContext.hasFinished, sim.running]
    cases hd : c.queue.dequeue? with
    | none =>
      rw [hd] at dq
      dsimp only at dq
      simp only [Engine.step, notdone, Bool.false_eq_true, ite_false, hd, dq,
        List.map_nil, Native.search]
      rw [stopped api _ (by rfl)]
      simp [tag, sim.clean, sim.count]
    | some item =>
      obtain ⟨⟨key, s, depth⟩, tail⟩ := item
      rw [hd] at dq
      dsimp only at dq
      rw [dq] at reach
      obtain ⟨hs, ht⟩ := List.forall_mem_cons.mp reach
      simp only [Engine.step, notdone, Bool.false_eq_true, ite_false, hd, dq, List.map_cons,
        Native.search, expand s hs]
      have row := rowKeys_assess (pack := pack) (api.expand s) key c.base.completedDepth
      generalize Engine.assess failFast key c.base.completedDepth (api.expand s) = result at row ⊢
      rcases result with ⟨problems, _ | reason⟩
      · dsimp only at row ⊢
        obtain ⟨row, rfl⟩ := row
        rw [row]
        dsimp only
        apply ih
        apply Sim.children _ keys _ _ _ _ (closed.step s hs)
        exact ⟨sim.running, sim.clean, rfl, ht, sim.seen, sim.count⟩
      · dsimp only at row ⊢
        rw [row.1, stopped api _ (by rfl)]
        exact row.2.symm

end

private theorem tag_eq_check (m : Model ρ σ κ) (api : Callbacks σ κ)
    (ok : Correct m api) (ha : (api.initial ()).assumptions = []) (fuel : Nat) :
    @tag σ κ m.table m.fingerprint m.labels
      (@Engine.run σ κ m.table m.fingerprint m.labels m.params.earlyTerminationConditions api fuel) =
      checkedTag (m.check fuel) := by
  letI := m.fingerprint
  letI := m.labels
  rw [← check_eq m api ok]
  unfold check
  simp only [ha, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  split
  · rename_i done
    unfold searchResult
    split <;> rename_i hf <;> simp only [tag, hf] at done ⊢
    all_goals first | rfl | contradiction | simp at done
    all_goals split <;> split <;> first | rfl | grind
  · rename_i h
    simp [tag, Option.not_isSome_iff_eq_none.mp h, checkedTag]

theorem search_tag (m : Model ρ σ κ) (pack : σ → W) (rows : Rows)
    (roots : List σ) (h : ImplementsRows m pack rows roots) (fuel : Nat) :
    some (search rows fuel (start (roots.map pack))) = checkedTag (m.check fuel) := by
  letI := m.fingerprint
  letI := m.labels
  have ok : Correct m (reference m) := ⟨rfl, fun _ _ => rfl⟩
  have closed := ok.closed m
  have hr : ∀ s ∈ roots, (system m).reachable s := fun s hs =>
    closed.roots s (by rw [h.initial]; exact hs)
  rw [← tag_eq_check m (reference m) ok (by rw [h.initial]) fuel]
  simp only [Engine.run, h.policy, h.initial]
  exact Sim.search (reference m) rows closed h.keys h.expand fuel (Sim.initial roots hr h.keys)

/-- At every fuel value, packed FIFO exploration produces precisely Lace's
compact answer. Repetitions and arbitrary cycles need no acyclicity assumptions. -/
theorem search_eq (m : Model ρ σ κ) (pack : σ → W) (rows : Rows)
    (roots : List σ) (h : ImplementsRows m pack rows roots) (fuel : Nat) :
    search rows fuel (start (roots.map pack)) = resultTag (m.check fuel) := by
  rw [resultTag, ← search_tag m pack rows roots h fuel]
  rfl

/-- Returning one is equivalent to finding a genuine violation with a trace.
Fuel exhaustion, cancellation and depth cutoffs cannot trigger replay. -/
theorem replay_iff_violation (m : Model ρ σ κ) (pack : σ → W) (rows : Rows)
    (roots : List σ) (h : ImplementsRows m pack rows roots) (fuel : Nat) :
    search rows fuel (start (roots.map pack)) = 1 ↔
      ∃ k reason trace picks, m.check fuel = some (.foundViolation k reason (some trace) picks) := by
  rw [← Option.some_inj, search_tag m pack rows roots h fuel]
  cases m.check fuel with
  | none => simp [checkedTag]
  | some result =>
    cases result with
    | noViolationFound n reason => cases reason <;> simp [checkedTag]
    | foundViolation k reason trace picks => cases trace <;> simp [checkedTag]
    | cancelled => simp [checkedTag]

/-- The replayed trace follows legal transitions and exhibits the reported violation. -/
theorem replay_sound (m : Model ρ σ κ) (pack : σ → W) (rows : Rows)
    (roots : List σ) (h : ImplementsRows m pack rows roots) (fuel : Nat)
    (signal : search rows fuel (start (roots.map pack)) = 1) :
    ∃ k reason trace picks,
      m.check fuel = some (.foundViolation k reason (some trace) picks) ∧
      trace.isValid (system m).toRelational ∧ trace.theory = m.theoryValue ∧
      ExhibitsViolation (system m) m.params trace.lastState reason ∧
      FailingStepSound (system m) trace reason := by
  obtain ⟨k, reason, trace, picks, answer⟩ :=
    (replay_iff_violation m pack rows roots h fuel).mp signal
  refine ⟨k, reason, trace, picks, answer, ?_⟩
  letI := m.fingerprint
  letI := m.labels
  change ResultSound (system m) m.params (.foundViolation k reason (some trace) picks)
  dsimp only [Model.check, ActionCodegen.Search.boundedResult] at answer
  split at answer
  · simp at answer
  · split at answer
    · rw [← Option.some.inj answer]
      apply searchResult_sound
    · contradiction

/-- Reconstruct the full Lace result. Only the replay tag reruns the reference
checker to recover the violation, trace and picks omitted from compact storage. -/
def restore (m : Model ρ σ κ) (fuel : Nat) (code : Nat) : m.Result :=
  if code = 0 then none
  else if code = 1 then m.check fuel
  else some (.noViolationFound (code - 2) .exploredAllReachableStates)

theorem restore_search_eq (m : Model ρ σ κ) (pack : σ → W) (rows : Rows)
    (roots : List σ) (h : ImplementsRows m pack rows roots) (fuel : Nat) :
    restore m fuel (search rows fuel (start (roots.map pack))) = m.check fuel := by
  rw [search_eq m pack rows roots h, restore]
  cases m.check fuel with
  | none => rfl
  | some result =>
    cases result with
    | noViolationFound n reason => cases reason <;> simp [resultTag, checkedTag]
    | foundViolation k reason trace picks => cases trace <;> rfl
    | cancelled => rfl

end GenericLace.Native

#print axioms GenericLace.Native.search_eq
#print axioms GenericLace.Native.restore_search_eq
#print axioms GenericLace.Native.replay_iff_violation
#print axioms GenericLace.Native.replay_sound
