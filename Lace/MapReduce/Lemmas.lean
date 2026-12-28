module

public import Lace.MapReduce.Context

public section

namespace Lace

variable {σ κ σₕ ν : Type} {T : Type → Type} [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] {numShards : PosUSize}

/-! ### Recording a layer in the log -/

section Log

variable (sys : System σ κ ν)

theorem LogInvariants.rep_isSome_iff {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) {x : σₕ} : (look x).isSome = (rep x).isSome := by
  rw [Bool.eq_iff_iff] ; constructor
  on_goal 2=> apply h.rep_mem
  intro hx
  rw [Option.isSome_iff_exists] at hx
  obtain ⟨e, he⟩ := hx
  cases e with
  | init i => obtain ⟨s, hs, _⟩ := h.init_ok x i he ; grind
  | step p i => obtain ⟨_, _, s, _, _, hs, _⟩ := h.step_ok x p i he ; grind

/-- Recording a layer of fresh fingerprints at once, as the parallel search does: `items` have
pairwise distinct fingerprints that the log does not know, each reached from a representative
the log knows, and `look'` is the log with their entries on top. -/
theorem LogInvariants.update_layer {look : LogLookup σₕ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) (items : List (MapReduceQueueItem σₕ σ κ))
    (hnodup : (items.map MapReduceQueueItem.fingerprint).Nodup)
    (hfresh : ∀ item ∈ items, look item.fingerprint = none)
    (hfp : ∀ item ∈ items, fp.view item.state = item.fingerprint)
    (hstep : ∀ item ∈ items, ∃ p l i sp, item.entry = .step p i ∧ rep p = some sp ∧
      (sys.expand sp).succs[i]? = some (l, item.state))
    {look' : LogLookup σₕ}    -- The updated log after recording the new items
    (hl1 : ∀ item ∈ items, look' item.fingerprint = some item.entry)
    (hl2 : ∀ x, (∀ item ∈ items, item.fingerprint ≠ x) → look' x = look x) :
    ∃ rep' dep', LogInvariants sys look' rep' dep' ∧
      (∀ item ∈ items, rep' item.fingerprint = some item.state) ∧
      (∀ x s, rep x = some s → rep' x = some s) := by
  induction items generalizing look rep dep with
  | nil =>
    exists rep, dep
    obtain rfl : look' = look := funext fun x => hl2 x (by simp)
    grind
  | cons item rest ih =>
    obtain ⟨p, l, i, sp, hentry, hrp, hi⟩ := hstep item (List.mem_cons_self ..)
    have hx : look item.fingerprint = none := hfresh item (List.mem_cons_self ..)
    -- a fingerprint the log knows is not the one being recorded
    have hknown : ∀ y, (rep y).isSome → y ≠ item.fingerprint := by
      intro y ; rw [← h.rep_isSome_iff] ; grind
    rw [List.map_cons, List.nodup_cons] at hnodup
    have h' := h.update_step sys hx hrp hi (hfp item (List.mem_cons_self ..))
    rw [← hentry] at h'
    obtain ⟨rep', dep', hinv, hitems, hmono⟩ := ih h' hnodup.2
      (fun it hit => by unfold lookUpdate ; grind)
      (fun it hit => by grind)
      (fun it hit => by unfold repUpdate ; grind)
      (fun it hit => by grind)
      (fun x hx' => by unfold lookUpdate ; grind)
    refine ⟨rep', dep', hinv, ?_, ?_⟩
    · simp ; constructor
      · apply hmono ; simp [repUpdate]
      · grind
    · intro x s hs ; apply hmono
      simp [repUpdate, hknown x (by simp [hs]), hs]

omit fp in
/-- Merging base contexts keeps what their violations say. -/
theorem BaseSearchContext.merge_foldl_sound
    {rep : σₕ → Option σ}
    {acc : BaseSearchContext σₕ ν} {ctxs : List (BaseSearchContext σₕ ν)}
    (h_acc : TerminationSound sys rep acc.finished)
    (h_ctxs : ∀ ctx ∈ ctxs, TerminationSound sys rep ctx.finished) :
    TerminationSound sys rep (ctxs.foldl (init := acc) BaseSearchContext.merge).finished := by
  induction ctxs generalizing acc with
  | nil => exact h_acc
  | cons ctx ctxs ih =>
    apply ih _ fun ctx' h => h_ctxs ctx' (List.mem_cons_of_mem _ h)
    have hf := h_ctxs ctx List.mem_cons_self
    simp only [BaseSearchContext.merge]
    rcases h : acc.finished with _ | r <;> simp only [h, Option.none_or, Option.some_or] at h_acc ⊢ <;> assumption

end Log

/-! ### The invariants -/

/-- Create an empty local context with the given `completedDepth`. -/
@[expose] def MapReduceSearchContextLocal.initial (completedDepth : Nat) : MapReduceSearchContextLocal σ κ σₕ ν T :=
  ⟨{ finished := none,
     currentFrontierDepth := completedDepth + 1,
     statesFound := 0 }, LabelTable.replicate (κ := κ) 0, Std.HashSet.emptyWithCapacity, []⟩

theorem MapReduceSearchContextLocalInvariants.initial
  (sys : System σ κ ν)
  (globalSeen : MapReduceGlobalSeen σₕ Shard numShards) (completedDepth : Nat) :
  MapReduceSearchContextLocalInvariants sys globalSeen (fun _ => False)
    (MapReduceSearchContextLocal.initial (fp := fp) completedDepth) := by
  simp [MapReduceSearchContextLocal.initial]
  constructor ; on_goal 1=> constructor
  all_goals (try solve | intros ; grind)

theorem MapReduceSearchContextLocal.LogSound.initial
  (sys : System σ κ ν)
  (completedDepth : Nat) (rep : σₕ → Option σ) :
  (MapReduceSearchContextLocal.initial (fp := fp) (κ := κ) (T := T) completedDepth).LogSound sys rep := by
  constructor
  all_goals simp [MapReduceSearchContextLocal.initial, TerminationSound]

variable {sys : System σ κ ν}

theorem MapReduceSearchContextMainInvariants.setExploredAll_preserves_invs
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (h_not_finished : mctx.base.hasFinished = false)
  (h_empty : mctx.tovisit.isEmpty)
  (mctx_invs : MapReduceSearchContextMainInvariants sys mctx) :
  MapReduceSearchContextMainInvariants sys
    { mctx with base := { mctx.base with finished := some .normal } } := by
  rcases mctx with ⟨ctx, gen, dist, mlen, q, gs⟩ ; rcases mctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed, h_len⟩ ; dsimp only at *
  simp [BaseSearchContext.hasFinished] at h_not_finished
  constructor ; on_goal 1=> constructor
  all_goals (try dsimp only) ; try solve | assumption | grind

theorem MapReduceSearchContextMainInvariants.setCancelled
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (mctx_invs : MapReduceSearchContextMainInvariants sys mctx) :
  MapReduceSearchContextMainInvariants sys
    { mctx with base := { mctx.base with finished := some .cancelled } } := by
  rcases mctx with ⟨ctx, gen, dist, mlen, q, gs⟩ ; rcases mctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed, h_len⟩ ; dsimp only at *
  constructor ; on_goal 1=> constructor
  all_goals (try dsimp only) ; try solve | assumption | grind

theorem MapReduceSearchContextMain.LogSound.setExploredAll [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h : mctx.LogSound sys rep dep) :
  MapReduceSearchContextMain.LogSound sys
    { mctx with base := { mctx.base with finished := some .normal } } rep dep := by
  rcases h with ⟨_, hlog, hq⟩ ; exact ⟨by simp [TerminationSound], hlog, hq⟩

theorem MapReduceSearchContextMain.LogSound.setCancelled [MapShard σₕ (LogEntry σₕ) Shard]
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards} {rep : σₕ → Option σ} {dep : σₕ → Nat}
  (h : mctx.LogSound sys rep dep) :
  MapReduceSearchContextMain.LogSound sys
    { mctx with base := { mctx.base with finished := some .cancelled } } rep dep := by
  rcases h with ⟨_, hlog, hq⟩ ; exact ⟨by simp [TerminationSound], hlog, hq⟩

theorem MapReduceSearchContextMainInvariants.bfs_completeness
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (mctx_invs : MapReduceSearchContextMainInvariants sys mctx)
  (h_explore_all : mctx.base.finished = some .normal)
  (h_view_inj : Function.InjectiveOn fp.view sys.reachable) :
  ∀ s : σ, sys.reachable s → (fp.view s) ∈ mctx.globalSeen := by
  rcases mctx with ⟨ctx, gen, dist, mlen, q, gs⟩ ; rcases mctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_init_incl, h_q_emp, h_closed, h_len⟩ ; dsimp only at *
  intro s h_reachable
  induction h_reachable <;> grind

theorem MapReduceSearchContextMainInvariants.no_violations_of_normal
  {mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards}
  (h_invs : MapReduceSearchContextMainInvariants sys mctx)
  (h_normal : mctx.base.finished = some .normal)
  (h_inj : Function.InjectiveOn fp.view sys.reachable) :
  ∀ s, sys.reachable s → (sys.expand s).violations = [] := by
  intro s hs
  have h_empty : mctx.tovisit = [] := by simpa using h_invs.terminate_empty_queue h_normal
  exact (h_invs.stable_closed h_inj (.inl h_normal) s hs
    (h_invs.bfs_completeness h_normal h_inj s hs) (by simp [h_empty])).1

theorem MapReduceSearchContextLocalInvariants.finished_change_visited_pred_in_invs
  {globalSeen : MapReduceGlobalSeen σₕ Shard numShards}
  {p q : MapReduceQueueItem σₕ σ κ → Prop}
  {lctx : MapReduceSearchContextLocal σ κ σₕ ν T}
  (h_finished : lctx.base.hasFinished = true)
  (lctx_invs : MapReduceSearchContextLocalInvariants sys globalSeen p lctx) :
  MapReduceSearchContextLocalInvariants sys globalSeen q lctx := by
  rcases lctx with ⟨ctx, gen, seen, q⟩ ; rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_same_dom, h_succ_coll⟩ ; dsimp only at *
  simp [BaseSearchContext.hasFinished] at h_finished
  constructor ; on_goal 1=> constructor
  all_goals dsimp only ; try solve | assumption | grind

theorem MapReduceSearchContextLocalInvariants.progress_by_one_state
  {globalSeen : MapReduceGlobalSeen σₕ Shard numShards}
  {p q : MapReduceQueueItem σₕ σ κ → Prop}
  {lctx : MapReduceSearchContextLocal σ κ σₕ ν T} {curr : MapReduceQueueItem σₕ σ κ}
  (lctx_invs : MapReduceSearchContextLocalInvariants sys globalSeen p lctx)
  (h_no_violations : (sys.expand curr.state).violations = [])
  (h : ∀ l v, (l, v) ∈ (sys.expand curr.state).succs → ((fp.view v) ∈ globalSeen ∨ (fp.view v) ∈ lctx.seen))
  (hpq : ∀ item, q item ↔ p item ∨ item = curr) :
  MapReduceSearchContextLocalInvariants sys globalSeen q lctx := by
  rcases lctx with ⟨ctx, gen, seen, q⟩ ; rcases lctx_invs with ⟨⟨h_q_sound, h_vis_sound⟩, h_not_explored_all, h_dj, h_same_dom, h_succ_coll⟩ ; dsimp only at *
  constructor ; on_goal 1=> constructor
  all_goals dsimp only ; try solve | assumption | grind

end Lace
