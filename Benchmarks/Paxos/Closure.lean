module

public import LaceSpec
public import Std.Data.HashSet.Lemmas

/-!
Check a finite inductive invariant supplied by an untrusted search. The checker uses
the original Veil transitions and full typed states. No assumption on the search's
state encoding, fingerprint function or order of enumeration enters the proof.
-/

@[expose] public section

namespace LaceSpec.Model

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete

variable {ρ σ κ : Type} (model : Model ρ σ κ)

/-- Apply the same restrictions to initial states and transitions as Lace. -/
def constrained := restrictSystemByStateConstraints model.system model.params model.theoryValue

/-- All theory assumptions hold, and no reachable state exhibits a safety violation,
a deadlock outside the terminating condition or an assertion failure. -/
def Safe : Prop :=
  model.params.violatedAssumptions model.theoryValue = [] ∧
  ∀ s, model.constrained.reachable s →
    ∀ kind, ¬ ExhibitsViolation model.constrained model.params s kind

/-- A certificate may include extra states. Every listed state must itself be safe
and every successful successor must be listed, including in the case of hash collisions. -/
def checkClosure [DecidableEq σ] [Hashable σ] (states : List σ) : Bool :=
  let th := model.theoryValue
  let sys := model.constrained
  let seen := Std.HashSet.ofList states
  (model.params.violatedAssumptions th).isEmpty &&
    sys.initStates.all seen.contains &&
    states.all fun s =>
      let edges := sys.tr th s
      (violatedInvariantNames model.params th s).isEmpty &&
        edges.failures.isEmpty &&
        (!edges.successes.isEmpty || model.params.terminating.holdsOn th s) &&
        edges.successes.all fun edge => seen.contains edge.2

theorem checkClosure_sound [DecidableEq σ] [Hashable σ] (states : List σ)
    (accepted : model.checkClosure states = true) : model.Safe := by
  simp only [checkClosure, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    Std.HashSet.contains_ofList, List.contains_iff_mem, Bool.or_eq_true] at accepted
  obtain ⟨⟨assumptions, initial⟩, closed⟩ := accepted
  have covers (s : σ) (h : model.constrained.reachable s) : s ∈ states := by
    induction h with
    | init s hi => exact initial s hi
    | step s t _ hnext ih =>
      obtain ⟨label, hed⟩ := hnext
      exact (closed s ih).2 (label, t) (Transitions.mem_success_iff.mp hed)
  refine ⟨assumptions, ?_⟩
  intro s h kind
  obtain ⟨⟨⟨invariants, failures⟩, live⟩, _⟩ := closed s (covers s h)
  cases kind with
  | assumptionFailure => exact id
  | safetyFailure => exact fun ⟨eq, ne⟩ => ne (eq.symm.trans invariants)
  | assertionFailure => simp [ExhibitsViolation, failures]
  | deadlock =>
    intro ⟨noEdges, nonterminal⟩
    simp [noEdges, nonterminal] at live

private theorem reachesEnd (sys : RelationalTransitionSystem ρ σ κ) (th : ρ) (s : σ)
    (steps : StepList σ κ) (start : sys.reachable th s)
    (valid : StepList.validFrom sys th s steps) :
    sys.reachable th (Steps.getLastStateD ⟨steps⟩ s) := by
  induction steps generalizing s with
  | nil => simpa [Steps.getLastStateD] using start
  | cons hd tl ih =>
    rw [Steps.getLastD_prepend_same]
    exact ih _ (.step _ _ start ⟨hd.transitionLabel, valid.1⟩) valid.2

variable {model : Model ρ σ κ}

/-- A valid safety certificate excludes any counterexample from the actual
sequential Lace implementation, for every amount of fuel. This direction
uses the trace soundness theorem and needs no fingerprint injectivity. -/
theorem Safe.no_violation (safe : model.Safe) (fuel : Nat)
    (key : Nat) (kind : ViolationKind) (via : Option (Trace ρ σ κ)) (picks : TracePicks) :
    model.check fuel ≠ some (.foundViolation key kind via picks) := by
  intro result
  letI := model.fingerprint
  letI := model.labels
  have sound : ResultSound model.constrained model.params
      (.foundViolation key kind via picks) := by
    unfold check ActionCodegen.Search.boundedResult at result
    simp only [safe.1, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at result
    split at result
    · rw [← Option.some.inj result]
      exact searchResult_sound _ _ _ _ _ _ _ _
    · contradiction
  cases via with
  | none =>
    obtain ⟨_, _, eq, ne⟩ := sound
    exact ne (eq.trans safe.1)
  | some t =>
    obtain ⟨valid, ht, violation, _⟩ := sound
    have hr := reachesEnd model.constrained.toRelational t.theory t.initialState t.steps.toList
      (.init _ valid.theorySatisfiesAssumptions valid.initialStateSatisfiesInit) valid.stepsValid
    rw [ht] at hr
    exact safe.2 t.lastState ((model.constrained.reachable_equiv_relational).mpr hr) kind violation

end LaceSpec.Model

namespace LaceSpec.Model

variable {ρ σ κ : Type} (m : Model ρ σ κ)

/-- A finite check for the entire bounded result. Both calls run Veil's own BFS. -/
def finishesAfter (count : Nat) : Bool :=
  (m.check count).isNone &&
    match m.check (count + 1) with
    | some (.noViolationFound visited .exploredAllReachableStates) => visited == count
    | _ => false

private theorem stable (fuel n : Nat) (h : (m.check fuel).isSome) :
    m.check (fuel + n) = m.check fuel := by
  letI := m.fingerprint
  letI := m.labels
  exact ActionCodegen.Search.boundedResult_stable (σₕ := Nat) (T := m.table)
    m.system m.params m.picks fuel h n

/-- The state count supplied by a native checker determines the exact bounded
Lace answer once the two adjacent budgets have been checked. -/
theorem result_for_all_fuel (count : Nat) (ok : m.finishesAfter count) (fuel : Nat) :
    m.check fuel = if count < fuel then
      some (.noViolationFound count .exploredAllReachableStates) else none := by
  obtain ⟨waiting, finished⟩ := Bool.and_eq_true_iff.mp ok
  have wait : m.check count = none := Option.isNone_iff_eq_none.mp waiting
  have done : m.check (count + 1) =
      some (.noViolationFound count .exploredAllReachableStates) := by
    split at finished
    · rename_i visited h
      rw [h, beq_iff_eq.mp finished]
    · contradiction
  split
  · have eq := m.stable (count + 1) (fuel - (count + 1)) (by simp [done])
    rw [show count + 1 + (fuel - (count + 1)) = fuel by omega] at eq
    exact eq.trans done
  · cases h : m.check fuel with
    | none => rfl
    | some r =>
      have eq := m.stable fuel (count - fuel) (by simp [h])
      rw [show fuel + (count - fuel) = count by omega, wait, h] at eq
      contradiction

end LaceSpec.Model
