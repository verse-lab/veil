module

public import Pass
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPrune
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP

/-!
A stateful expansion may change its table at every vertex, including
during a recheck. Every candidate has its own finite universe because
filterExpand removes all targets outside its state set. The outer loop
terminates by the number of uncommitted options on each nested branch.
-/

@[expose] public section

namespace GenericLasso.Interned.Prune
open Lasso Lasso.InternNat

variable {σ : Type u} {L : Type w} {μ : Type x}
  [BEq σ] [Hashable σ] [Inhabited σ]

abbrev ExpansionFn (σ : Type u) (L : Type w) (μ : Type x) :=
  μ → (L → Bool) → σ → (Array σ × Array (Std.HashSet Nat) × Array Nat) × μ

abbrev PassResult (σ : Type u) (μ : Type x) [BEq σ] [Hashable σ] :=
  Option (σ × List σ) × StreettAuxF σ × μ

abbrev Result (σ : Type u) (μ : Type x) [BEq σ] [Hashable σ] :=
  Option (σ × Array σ × Array (Array σ) × Array Nat × Candidate σ) × Nat × μ

variable (cs : CompiledSpec σ L) (parent : Candidate σ)

private def Smaller (a : StreettAuxF σ) : Prop :=
  ∀ c ∈ a.pending, c.measure cs < parent.measure cs

private theorem close_smaller (wf : cs.WF) (a : StreettAuxF σ) (s : DFSStep σ Nat)
    (h : Smaller cs parent a) :
    Smaller cs parent (streettPopF (cs.atBits parent.regions) parent.regions a s).1 := by
  intro c hc
  simp only [streettPopF] at hc
  split at hc
  · exact h c hc
  split at hc
  · split at hc
    · exact h c hc
    split at hc
    · exact h c hc
    rename_i opts fail
    dsimp only at hc
    rw [← Array.foldl_toList] at hc
    rcases (mem_foldl_push_cond _ _ opts.toList a.pending c).mp hc with
      old | ⟨i, hi, guard, rfl⟩
    · exact h c old
    have ok := firstUnsatisfied_opt_lt (wf.atBits parent.regions) fail (by simpa using hi : i ∈ opts)
    exact Candidate.measure_lt (cs := cs) (c := parent) (by exact ok) (Bool.or_eq_false_iff.mp guard).2
  split at hc <;> exact h c hc

variable [LawfulBEq σ] [LawfulHashable σ]
  (next : μ → σ → Expansion σ × μ)

private abbrev ops := streettOpsP (cs.atBits parent.regions) parent.regions

private theorem dfs_smaller (wf : cs.WF) (succs : σ → Array σ)
    (marks : σ → σ → Std.HashSet Nat) :
    ∀ (m : μ) (a : StreettAuxF σ) (stk : List (Frame σ Nat)) (r : PassResult σ μ),
      dfsGoM (ops cs parent) succs marks next m a stk = some r →
      Smaller cs parent a → Smaller cs parent r.2.1 := by
  refine dfsGoM.partial_correctness (ops cs parent) succs marks next
    (fun _ a _ r => Smaller cs parent a → Smaller cs parent r.2.1) ?_
  intro go ih m a stack r hr h
  cases stack with
  | nil => cases hr; exact h
  | cons f rest =>
    obtain ⟨s, hs⟩ := f
    by_cases edge : s.idx < s.succ.size
    · simp only [edge, dite_true] at hr
      split at hr
      · exact ih _ _ _ _ hr h
      · rename_i pos _
        let bits := s.succMarks[s.idx]'(by omega)
        have u : Smaller cs parent ((ops cs parent).update a bits pos).1 := by
          simp only [streettOpsP, streettUpdateP]
          split
          split <;> exact h
        rcases hu : (ops cs parent).update a (s.succMarks[s.idx]'(by omega)) pos with ⟨b, found⟩
        simp only [hu] at hr
        rw [show bits = s.succMarks[s.idx]'(by omega) from rfl, hu] at u
        cases found
        · exact ih _ _ _ _ hr u
        · cases hr; exact u
      · exact ih _ _ _ _ hr h
    · rcases hp : (ops cs parent).pop succs marks a s with ⟨b, found⟩
      simp only [edge, dite_false, hp] at hr
      have u := close_smaller cs parent wf a s h
      change streettPopF (cs.atBits parent.regions) parent.regions a s = (b, found) at hp
      rw [hp] at u
      cases found
      · exact ih _ _ _ _ hr u
      · cases hr; exact u

private theorem roots_smaller (wf : cs.WF) (succs : σ → Array σ)
    (marks : σ → σ → Std.HashSet Nat) (qs : List σ) (m : μ) (a : StreettAuxF σ)
    (r : PassResult σ μ)
    (hr : genericDFSGoM (ops cs parent) succs marks next qs m a = some r)
    (h : Smaller cs parent a) : Smaller cs parent r.2.1 := by
  induction qs generalizing m a with
  | nil => rw [genericDFSGoM] at hr; cases hr; exact h
  | cons q qs ih =>
    rw [genericDFSGoM] at hr
    split at hr
    · cases run : dfsFromRootM (ops cs parent) succs marks next m a q with
      | none => simp [run] at hr
      | some result =>
        obtain ⟨hit, b, m'⟩ := result
        simp only [run] at hr
        unfold dfsFromRootM at run
        have u := dfs_smaller cs parent next wf succs marks _ _ _ _ run h
        cases hit
        · exact ih m' b hr u
        · cases hr; exact u
    · exact ih _ _ hr h
    · exact ih _ _ hr h

variable (expand : ExpansionFn σ L μ)

theorem candidate_total (m : μ) : ∃ r, candidateRunM cs expand parent m = some r := by
  unfold candidateRunM
  apply Pass.streettRunM_total parent.states.toList _ _ _ _ _ _ (fun _ h => h)
  intro st q _ v hv
  obtain ⟨⟨t,marks⟩, keep, rfl⟩ := Array.mem_map.mp hv
  exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr (Array.mem_filter.mp keep).2)

theorem recheck_smaller (wf : cs.WF) (m : μ) (r : PassResult σ μ)
    (run : candidateRunM cs expand parent m = some r) :
    ∀ c ∈ r.2.1.pending, c.measure cs < parent.measure cs := by
  unfold candidateRunM streettRunM at run
  exact roots_smaller cs parent _ wf _ _ _ _ _ _ run (by simp [Smaller, streettOpsP, streettInitAuxF])

/-- An ordered trace of calls to the restricted Streett pass. The final
case retains the exact component, rows, selected options and candidate. -/
inductive Checks : Nat → List (Candidate σ) → μ → Result σ μ → Prop where
  | empty (n : Nat) (m : μ) : Checks n [] m (none,n,m)
  | hit {n qs m m' a anchor stem c}
      (run : candidateRunM cs expand c m = some (some (anchor, stem), a, m')) :
      Checks n (c :: qs) m
        (some (anchor,a.witness,a.witnessSuccs,a.witnessOpts,c), n+a.live.size+a.dead.size, m')
  | more {n qs m m' a c result}
      (run : candidateRunM cs expand c m = some (none, a, m'))
      (rest : Checks (n+a.live.size+a.dead.size) (a.pending.toList ++ qs) m' result) :
      Checks n (c :: qs) m result

theorem Checks.result {n qs m r} (h : Checks cs expand n qs m r) :
    pruneLoopM cs expand n qs m = some r := by
  induction h with
  | empty => rw [pruneLoopM.eq_def]
  | hit run => rw [pruneLoopM.eq_def]; simp only [run]
  | more run _ ih => rw [pruneLoopM.eq_def]; simp only [run]; exact ih

private def Drains (qs : List (Candidate σ)) := ∀ n m, ∃ r, Checks cs expand n qs m r

private theorem prefix_drains (wf : cs.WF) (k : Nat) :
    ∀ xs, (∀ c ∈ xs, Candidate.measure cs c < k) →
      ∀ ys, Drains cs expand ys → Drains cs expand (xs ++ ys) := by
  induction k with
  | zero =>
    intro xs limit ys tail
    cases xs with
    | nil => exact tail
    | cons c cs => exact False.elim (Nat.not_lt_zero _ (limit c List.mem_cons_self))
  | succ k smaller =>
    intro xs
    induction xs with
    | nil => exact fun _ _ h => h
    | cons c xs ih =>
      intro limit ys tail n m
      have rest := ih (fun d hd => limit d (List.mem_cons_of_mem _ hd)) ys tail
      obtain ⟨⟨hit, a, m'⟩, run⟩ := candidate_total cs c expand m
      cases hit with
      | some pair =>
        obtain ⟨anchor,stem⟩ := pair
        exact ⟨_, .hit run⟩
      | none =>
        have bound : ∀ d ∈ a.pending.toList, Candidate.measure cs d < k := by
          intro d hd
          have lt := recheck_smaller cs c expand wf m _ run d (by simpa using hd)
          exact Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ (limit c List.mem_cons_self))
        obtain ⟨r, hr⟩ := smaller a.pending.toList bound _ rest (n+a.live.size+a.dead.size) m'
        exact ⟨r, .more run hr⟩

theorem checks_total (wf : cs.WF) (n : Nat) (qs : List (Candidate σ)) (m : μ) :
    ∃ r, Checks cs expand n qs m r := by
  have h := prefix_drains cs expand wf (cs.numOptions+1) qs
    (fun c _ => Nat.lt_succ_of_le (Nat.sub_le _ _)) [] (fun n m => ⟨_, .empty n m⟩)
  rw [List.append_nil] at h
  exact h n m

/-- No fuel bound, finite-state assumption or successful prior run is required. -/
theorem pruneLoopM_total (wf : cs.WF) (n : Nat) (qs : List (Candidate σ)) (m : μ) :
    ∃ r, pruneLoopM cs expand n qs m = some r := by
  obtain ⟨r, h⟩ := checks_total cs expand wf n qs m
  exact ⟨r, Checks.result _ _ h⟩

end GenericLasso.Interned.Prune
