module

public import Kernel

/-!
Kraken segments of a DFS execution. The frame handler is the explicit
foreign boundary. It receives (s, r) at ask and returns (s', a) at resume.
The executable uses a C bridge for that handoff.
-/

@[expose] public section

namespace GenericLasso.Interned

variable {Frame CPU S : Type}

/-- Every segment is required to work from every allowed CPU state, so
the handler may change the heap. Each segment quantifies over its own
caller frame. The entry and exit of a segment share that frame. -/
inductive Execution (k : Frame → Kernel CPU) (op : Handler S) : S → UInt64 → S × UInt64 → Prop where
  | empty {s} (ret : ∀ f t, (k f).entry 5 t → Eventually (k f).step ((k f).exit 0) t) :
      Execution k op s 5 (s, 0)
  | found {s} (ret : ∀ f t, (k f).entry 6 t → Eventually (k f).step ((k f).exit 1) t) :
      Execution k op s 6 (s, 1)
  | step {s r s' a result}
      (more : r ≠ 5) (search : r ≠ 6)
      (request : ∀ f t, (k f).entry r t → Eventually (k f).step ((k f).ask r) t)
      (handler : op s r = (s', a))
      (next : ∀ f t, (k f).resume r a t → Eventually (k f).step ((k f).entry (dispatch r a)) t)
      (rest : Execution k op s' (dispatch r a) result) :
      Execution k op s r result

theorem execution_iff {k : Frame → Kernel CPU} (blocks : ∀ f, Blocks (k f))
    (op : Handler S) (s : S) (r : UInt64) (result : S × UInt64) :
    Execution k op s r result ↔ run op s r = some result := by
  constructor
  · intro h
    induction h with
    | empty => rw [run.eq_def]; rfl
    | found => rw [run.eq_def]; rfl
    | step n5 n6 _ call _ _ ih =>
      rw [run.eq_def, ite_eq_right n5, ite_eq_right n6, call]
      exact ih
  · refine run.partial_correctness op (Execution k op) ?_ s r result
    intro loop ih s r res eq
    by_cases h5 : r = 5
    · subst r
      rw [ite_eq_left rfl, Option.some.injEq] at eq
      subst res
      exact .empty fun f => (blocks f).empty
    rw [ite_eq_right h5] at eq
    by_cases h6 : r = 6
    · subst r
      rw [ite_eq_left rfl, Option.some.injEq] at eq
      subst res
      exact .found fun f => (blocks f).found
    rw [ite_eq_right h6] at eq
    cases call : op s r with
    | mk s' a =>
      rw [call] at eq
      exact .step h5 h6 (fun f t => (blocks f).request r t h5 h6) call
        (fun f => (blocks f).next r a) (ih _ _ _ eq)

/-- Observe the return value of the Kraken segments and the intervening
handler operations. Absence of a finite execution corresponds to `none`.
The equality below also shows that all finite executions agree. -/
noncomputable def machineLoop (k : Frame → Kernel CPU) : Loop := by
  classical
  exact fun op s r =>
    if h : ∃ result, Execution k op s r result then some h.choose else none

theorem machineLoop_eq {k : Frame → Kernel CPU} (blocks : ∀ f, Blocks (k f)) :
    @machineLoop _ _ k = @run := by
  funext S op s r
  unfold machineLoop
  split
  · rename_i h
    exact ((execution_iff blocks op s r _).mp h.choose_spec).symm
  · rename_i h
    cases eq : run op s r with
    | none => rfl
    | some out => exact (h ⟨out, (execution_iff blocks op s r out).mpr eq⟩).elim

end GenericLasso.Interned
