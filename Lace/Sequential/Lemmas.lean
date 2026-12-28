module

public import Lace.Sequential.Context
public import Lace.Util.DedupFold
public import Lace.Util.List
meta import Aesop

public section

namespace Lace

variable {σ κ σₕ ν : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  (sys : System σ κ ν)

@[expose, inline]
def initialLogAndRepresentativesCoreSequential (i : Nat)
    (acc : (List (QueueItem σₕ σ)) × Std.HashMap σₕ (LogEntry σₕ)) (s : σ) :=
  let (a, l) := acc
  let x := fp.view s
  if l.contains x then (a, l) else (⟨x, s, 0⟩ :: a, l.insert x (.init i))

@[expose, inline]
def initialLogAndRepresentativesSequential (initialStates : List σ) :
    Nat × (List (QueueItem σₕ σ)) × Std.HashMap σₕ (LogEntry σₕ) :=
  Lace.List.foldlIdxWithLengthReturned
    (f := initialLogAndRepresentativesCoreSequential)
    (init := ([], ∅)) (final := Prod.mk) initialStates

theorem initialLogAndRepresentativesSequential_eq_dedupFold (initialStates : List σ) :
    initialLogAndRepresentativesSequential initialStates =
      (initialStates.length,
        dedupFold (fun x : σ × Nat => fp.view x.1) (fun x => .init x.2)
          (fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ)) initialStates.zipIdx) := by
  rw [initialLogAndRepresentativesSequential, Lace.List.foldlIdxWithLengthReturned_eq_foldlIdx,
    List.foldlIdx_eq_foldl_zipIdx] ; simp only [Nat.zero_add] ; rfl

/-- Sequential initialization keeps the initial-state indices only in the log. -/
@[expose] def SequentialSearchContext.initial : SequentialSearchContext σ κ σₕ ν T :=
  let (eq := hres) (len, reps, log) := initialLogAndRepresentativesSequential sys.initStates
  ⟨BaseSearchContext.initial len, LabelTable.replicate (κ := κ) default, log, SizedQueue.ofListWithKnownLength reps
    ⟨log.size, by
      rw [initialLogAndRepresentativesSequential_eq_dedupFold] at hres
      simp [Prod.ext_iff] at hres
      rcases hres with ⟨-, h1, h2⟩ ; subst_vars
      rw [← Std.HashMap.length_keys]
      refine DedupFoldDescription.length_keys
        (dedupFold_description (fun x : σ × Nat => fp.view x.1)
          (fun x => (LogEntry.init x.2 : LogEntry σₕ))
          (fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ)) sys.initStates.zipIdx)
        Std.HashMap.nodup_keys ?_
      intro k ; rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?]⟩⟩

theorem SequentialSearchContext.initial_invs :
  SequentialSearchContextInvariants sys .none (SequentialSearchContext.initial (fp := fp) sys) ∧
    ∃ rep dep, (SequentialSearchContext.initial (fp := fp) sys).LogSound sys rep dep := by
  have h : DedupFoldDescription
      (key := fun x : σ × Nat => fp.view x.1)
      (val := fun x => (LogEntry.init x.2 : LogEntry σₕ))
      (proj := fun x => (⟨fp.view x.1, x.1, 0⟩ : QueueItem σₕ σ))
      (lst := Prod.fst) (look := fun acc y => acc.2[y]?)
      sys.initStates.zipIdx (initialLogAndRepresentativesSequential sys.initStates).2 := by
    rw [initialLogAndRepresentativesSequential_eq_dedupFold] ; apply dedupFold_description
  simp only [SequentialSearchContext.initial, SizedQueue.ofListWithKnownLength_eq_ofList,
    BaseSearchContext.initial]
  generalize (initialLogAndRepresentativesSequential (fp := fp) sys.initStates) = res at h ⊢
  rcases h with ⟨reps, h0, h1, h2, h3, h4⟩ ; rcases res with ⟨len, states, log⟩
  dsimp only at * ; subst h0 ; simp at h3 h4
  constructor ; on_goal 1=> constructor ; on_goal 1=> constructor
  all_goals (try simp [SequentialSearchContext.isStableClosed, ← SizedQueue.mem_ofList]) ; (try solve | intros ; grind)
  · intros ; subst_vars ; simp
    simp only [Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists, h4]
    grind
  · grind [Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists]
  · intros s hin ; simp only [Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists, h4]
    simp [List.mk_mem_zipIdx_iff_getElem?] at h2
    replace ⟨i, hi⟩ := List.getElem?_of_mem hin
    specialize h2 _ _ hi ; aesop
  · simp only [Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists, h4]
    grind
  · let rep (a : σₕ) := (log[a]?).bind fun
      | .init j => sys.initStates[j]?
      | .step .. => none
    exists rep, fun _ => 0 ; dsimp [rep]
    refine ⟨by simp [TerminationSound], ?_, ?_⟩    -- no violation yet
    on_goal 1=> constructor
    all_goals (try simp [← SizedQueue.mem_ofList, Option.bind_eq_some_iff]) ; try grind
    · intros ; subst_vars ; simp [h4] ; grind

theorem SequentialSearchContextInvariants.setCancelled
  {ctx : BaseSearchContext σₕ ν} {stats : T ActionStat} {log : Std.HashMap σₕ (LogEntry σₕ)}
  {sq : SizedQueue (QueueItem σₕ σ)}
  (h : SequentialSearchContextInvariants sys .none ⟨ctx, stats, log, sq⟩) :
  SequentialSearchContextInvariants sys .none ⟨{ ctx with finished := some .cancelled }, stats, log, sq⟩ := by
  rcases h with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed⟩
  constructor ; on_goal 1 => constructor
  all_goals dsimp only at * ; try solve | assumption | grind

theorem SequentialSearchContext.LogSound.setCancelled
  {ctx : BaseSearchContext σₕ ν} {stats : T ActionStat} {log : Std.HashMap σₕ (LogEntry σₕ)}
  {sq : SizedQueue (QueueItem σₕ σ)}
  {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h : SequentialSearchContext.LogSound sys ⟨ctx, stats, log, sq⟩ rep dep) :
  SequentialSearchContext.LogSound sys ⟨{ ctx with finished := some .cancelled }, stats, log, sq⟩ rep dep := by
  rcases h with ⟨_, hlog, hq⟩ ; exact ⟨by simp [TerminationSound], hlog, hq⟩

/-- When finishing processing a state, we move from having that state `curr`
in transit to having no state in transit, provided that `curr` has no violations
and all its neighbors have been seen. -/
theorem SequentialSearchContextInvariants.finish_stateInTransit
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  {curr : σ}
  (sctx_invs : SequentialSearchContextInvariants sys (.some curr) sctx)
  (h_no_violations : (sys.expand curr).violations = [])
  (h_neighbors_seen : ∀ l v, (l, v) ∈ (sys.expand curr).succs →
    (fp.view v) ∈ sctx.log) :
  SequentialSearchContextInvariants sys .none sctx := by
  rcases sctx with ⟨ctx, stats, log, sq⟩ ; rcases sctx_invs with ⟨h1, h2, h3, h_closed⟩ ; dsimp only at *
  constructor <;> try assumption
  simp [SequentialSearchContext.isStableClosed] at h_closed ⊢
  intro ha hb u h_reachable hc hd
  by_cases heq : curr = u
  on_goal 2=> grind
  subst u
  exact ⟨h_no_violations, h_neighbors_seen⟩

theorem SequentialSearchContext.bfs_completeness
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  (sctx_invs : SequentialSearchContextInvariants sys .none sctx)
  (h_explore_all : sctx.base.finished = some .normal)
  (h_view_inj : Function.InjectiveOn fp.view sys.reachable) :
  ∀ s : σ, sys.reachable s → (fp.view s) ∈ sctx.log := by
  rcases sctx with ⟨ctx, stats, log, sq⟩ ; rcases sctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed⟩ ; dsimp only at *
  intro s h_reachable
  induction h_reachable with
  | init s h_s_in_initStates => grind   -- using the initial seen set
  | step u v h_u_reach h_transition ih =>
    -- The key is to apply `stable_closed`, but `grind` is too powerful
    simp [SizedQueue.not_mem_iff_isEmpty] at h_q_emp ; grind

theorem SequentialSearchContextInvariants.no_violations_of_normal
  {sctx : SequentialSearchContext σ κ σₕ ν T}
  (h_invs : SequentialSearchContextInvariants sys .none sctx)
  (h_normal : sctx.base.finished = some .normal)
  (h_inj : Function.InjectiveOn fp.view sys.reachable) :
  ∀ s, sys.reachable s → (sys.expand s).violations = [] := by
  intro s hs
  have h_seen := SequentialSearchContext.bfs_completeness sys h_invs h_normal h_inj s hs
  have h_empty := h_invs.terminate_empty_queue h_normal
  exact (h_invs.stable_closed h_inj (.inl h_normal) s hs (by simp) h_seen
    (fun d => (SizedQueue.not_mem_iff_isEmpty _).mp h_empty ⟨fp.view s, s, d⟩)).1

end Lace
