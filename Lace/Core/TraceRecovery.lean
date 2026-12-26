module

public import Lace.Core.Log
public import Lace.Core.Trace

@[expose] public section

namespace Lace

/-! ## Trace recovery

`retrace` walks the entries of a log back to an initial state, and `rebuild` re-executes the system
along the positions they record. `LogInvariants` makes recovery total, and the recovered trace end
at `rep x`. None of this assumes `fp.view` to be injective; a collision costs the search
completeness (it drops a state), never the soundness of the trace it reports. -/

variable {σ κ σₕ ν : Type} (sys : System σ κ ν)

/-- The path recorded in the log from `x` back to an initial state: the position of that
initial state in `sys.initStates`, then the position of each transition among the successors of
its pre-state, in path order. Looks only at the log, and needs no bound on the length of the path:
`retrace_rebuild` shows it terminates on a log that satisfies the invariant. -/
def retrace (look : LogLookup σₕ κ) (x : σₕ) (acc : List Nat) : Option (Nat × List Nat) :=
  match look x with
  | some (.init i) => some (i, acc)
  | some (.step p _ i) => retrace look p (i :: acc)
  | none => none
partial_fixpoint

/-- Extend `t` by re-executing the system along `path`. -/
def rebuildFrom (path : List Nat) (t : Trace σ κ) : Option (Trace σ κ) :=
  path.foldlM (init := t) fun t i => do
    let (l, s) ← (sys.expand t.lastState).succs[i]?
    return .step t i l s

/-- The trace that starts at `sys.initStates[initIdx]` and follows `path`. -/
def rebuild (initIdx : Nat) (path : List Nat) : Option (Trace σ κ) := do
  let s ← sys.initStates[initIdx]?
  rebuildFrom sys path (.init initIdx s)

/-- The trace from an initial state to the state the search explored for `x`, as the log
records it. Pure; `recoverTrace` is the version that cannot fail. -/
def recoverTrace? (look : LogLookup σₕ κ) (x : σₕ) : Option (Trace σ κ) :=
  (retrace look x []).bind fun (i, path) => rebuild sys i path

/-! ### Validity of rebuilt traces, unconditionally -/

theorem rebuildFrom_isValid : ∀ (path : List Nat) (t t' : Trace σ κ),
    t.isValid sys → rebuildFrom sys path t = some t' → t'.isValid sys := by
  intro path
  induction path with
  | nil => intro t t' hv h ; simp [rebuildFrom] at h ; subst h ; exact hv
  | cons i path ih =>
    intro t t' hv h
    simp only [rebuildFrom, List.foldlM_cons, bind_assoc, pure_bind] at h
    obtain ⟨⟨l, s⟩, hget, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih (.step t i l s) _ ⟨hv, hget⟩ h

theorem rebuild_isValid {initIdx : Nat} {path : List Nat} {t : Trace σ κ}
    (h : rebuild sys initIdx path = some t) : t.isValid sys := by
  unfold rebuild at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  exact rebuildFrom_isValid sys _ (.init initIdx s) _ hs h

theorem recoverTrace?_isValid {look : LogLookup σₕ κ} {x : σₕ} {t : Trace σ κ}
    (h : recoverTrace? sys look x = some t) : t.isValid sys := by
  unfold recoverTrace? at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨i, path⟩, _, h⟩ := h
  exact rebuild_isValid sys h

/-! ### Recovery from a log that satisfies the invariant -/

variable [fp : StateFingerprint σ σₕ]

/-- Under the invariant, retracing `x` succeeds, and rebuilding the path ends at the
representative of `x`. By induction on a bound on `dep x`. -/
theorem retrace_rebuild {look : LogLookup σₕ κ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) :
    ∀ (e : LogEntry σₕ κ) (x : σₕ) (acc : List Nat),
      look x = some e →
      ∃ i path t s,
        retrace look x acc = some (i, path ++ acc) ∧
        rebuild sys i path = some t ∧
        rep x = some s ∧ t.lastState = s := by
  rcases h with ⟨rep_fp, rep_mem, init_ok, step_ok⟩
  intro e x ; rcases e with i | ⟨p, l, i⟩
  on_goal 1=>
    intro acc hx
    obtain ⟨s, hs, hi⟩ := init_ok x i hx
    refine ⟨i, [], .init i s, s, ?_, ?_, hs, rfl⟩
    · rw [retrace, hx] ; rfl
    · simp [rebuild, hi, rebuildFrom]
  have (eq := hd) d := dep x
  revert x hd ; induction d using Nat.strongRecOn generalizing p l i
  rename_i d ih ; intro x hd acc hx ; subst d
  obtain ⟨hlt, sp, s, hsp, hs, hi⟩ := step_ok x p l i hx
  rcases hp : look p with _ | (i' | ⟨p', l', i'⟩)
  · grind [rep_mem p]
  · obtain ⟨sp_, hsp_, hi'⟩ := init_ok _ _ hp
    simp [hsp] at hsp_ ; subst sp_
    exists i', [i]
    simp [rebuild, hi', rebuildFrom, Trace.lastState, hi, hs]
    rw [retrace, hx] ; dsimp ; rw [retrace, hp]
  · specialize ih (dep p) hlt _ _ _ _ rfl (i :: acc) hp
    obtain ⟨ip, pathp, tp, sp_, hret, hreb, hsp_, hlast⟩ := ih
    simp [hsp] at hsp_ ; subst sp_
    exists ip, pathp ++ [i], .step tp i l s, s
    split_ands <;> try grind
    · rw [retrace, hx] ; simp [hret]
    · simp only [rebuild, Option.bind_eq_bind, Option.bind_eq_some_iff] at hreb ⊢
      obtain ⟨s0, hs0, hreb⟩ := hreb
      refine ⟨s0, hs0, ?_⟩
      unfold rebuildFrom at hreb ⊢
      rw [List.foldlM_append, hreb]
      grind

theorem recoverTrace?_complete {look : LogLookup σₕ κ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) {x : σₕ} (hx : (look x).isSome) :
    ∃ t s, recoverTrace? sys look x = some t ∧ rep x = some s ∧ t.lastState = s := by
  rw [Option.isSome_iff_exists] at hx
  obtain ⟨e, he⟩ := hx
  obtain ⟨i, path, t, s, hret, hreb, hs, hlast⟩ := retrace_rebuild sys h e x [] he
  exact ⟨t, s, by simp [recoverTrace?, hret, hreb], hs, hlast⟩

/-- The trace from an initial state to the state the search explored for `x`. Total: the invariant
says the log records such a trace. -/
def recoverTrace (look : LogLookup σₕ κ) (x : σₕ)
    (h : ∃ rep dep, LogInvariants sys look rep dep) (hx : (look x).isSome) : Trace σ κ :=
  (recoverTrace? sys look x).get (by
    obtain ⟨rep, dep, h⟩ := h
    obtain ⟨t, _, ht, -⟩ := recoverTrace?_complete sys h hx
    simp [ht])

theorem recoverTrace_isValid {look : LogLookup σₕ κ} {x : σₕ}
    (h : ∃ rep dep, LogInvariants sys look rep dep) (hx : (look x).isSome) :
    (recoverTrace sys look x h hx).isValid sys :=
  recoverTrace?_isValid sys (Option.some_get _).symm

/-- The recovered trace ends at the representative of `x`, for any representatives that the log
is sound for. -/
theorem recoverTrace_lastState {look : LogLookup σₕ κ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (hrep : LogInvariants sys look rep dep) {x : σₕ} {s : σ} (hs : rep x = some s)
    (h : ∃ rep dep, LogInvariants sys look rep dep) (hx : (look x).isSome) :
    (recoverTrace sys look x h hx).lastState = s := by
  obtain ⟨t, s', ht, hs', hlast⟩ := recoverTrace?_complete sys hrep hx
  simp only [recoverTrace, ht, Option.get_some] ; grind

end Lace
