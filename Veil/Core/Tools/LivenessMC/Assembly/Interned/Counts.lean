module

public import Lasso.InternNat.Check
import all Lasso.InternNat.Check
import all Lasso.SCC.LiveStack
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP

/-!
The assembly pass counts pushes. Lasso reads the size of the live stack
plus the size of the dead set. A pushed vertex is always new in this pass.
A flush transfers each popped vertex to the dead set exactly once. These
facts also connect the reported count to Lasso's expansion callback counter.
-/

public section

namespace GenericLasso.Interned.Counts
open Lasso Lasso.InternNat

variable {σ : Type u} [BEq σ] [Hashable σ]

private def Accounted (initial calls : Nat) (live : Array σ)
    (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ) : Prop :=
  calls = initial + live.size + dead.size ∧
  ∀ i (hi : i < live.size), idx[live[i]]? = some i ∧ live[i] ∉ dead

private abbrev Counted (initial calls : Nat) (aux : StreettAuxF σ) :=
  Accounted initial calls aux.live aux.liveIndex aux.dead

variable [LawfulBEq σ] [LawfulHashable σ] {initial calls : Nat}

private theorem flush (pos : Nat) (live : Array σ) (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ)
    (h : Accounted initial calls live idx dead) :
    let out := liveFlush live idx dead pos
    Accounted initial calls out.1 out.2.1 out.2.2 := by
  induction live, idx, dead using liveFlush.induct (pos := pos) with
  | case1 live idx dead gt empty =>
    unfold liveFlush
    simpa only [gt, ite_true, empty] using h
  | case3 live idx dead hn =>
    unfold liveFlush
    simpa only [hn, ite_false] using h
  | case2 live idx dead gt q hb ih =>
    obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp hb
    unfold liveFlush
    simp only [gt, ite_true, hb]
    apply ih
    rw [Array.pop_push]
    obtain ⟨count, valid⟩ := h
    obtain ⟨last, fresh⟩ := valid ys.size (by simp)
    rw [Array.getElem_push_eq] at last fresh
    constructor
    · rw [Array.size_push] at count
      rw [count, Std.HashSet.size_insert, ite_eq_right fresh]
      omega
    intro i hi
    obtain ⟨look, notDead⟩ := valid i (by simp; omega)
    rw [Array.getElem_push_lt hi] at look notDead
    have ne : q ≠ ys[i] := by
      intro eq
      rw [eq, look] at last
      exact Nat.ne_of_lt hi (Option.some.inj last)
    simp [Std.HashMap.getElem?_erase, ne, look, notDead]

private theorem push {aux : StreettAuxF σ} (h : Counted initial calls aux)
    (q : σ) (marks : Std.HashSet Nat) (fresh : liveStatusOfP aux.liveIndex aux.dead q = .unknown) :
    Counted initial (calls + 1) (streettPushF aux q marks).1 := by
  have unseen : aux.liveIndex[q]? = none ∧ q ∉ aux.dead := by
    unfold liveStatusOfP at fresh
    cases look : aux.liveIndex[q]? <;> simp [look] at fresh ⊢
    exact fresh
  obtain ⟨count, valid⟩ := h
  simp only [Counted, Accounted, streettPushF, Array.size_push]
  refine ⟨by omega, ?_⟩
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
  · obtain ⟨look, notDead⟩ := valid i lt
    have ne : q ≠ aux.live[i] := by
      intro eq
      have := unseen.1
      rw [eq, look] at this
      contradiction
    rw [Array.getElem_push_lt lt]
    simp [Std.HashMap.getElem?_insert, ne, look, notDead]
  · rw [Array.getElem_push_eq]
    simp [unseen.2]

variable [Inhabited σ] {L : Type w} {μ : Type x}

omit [LawfulBEq σ] [LawfulHashable σ] [Inhabited σ] in
private theorem update {aux : StreettAuxF σ} (h : Counted initial calls aux)
    (n : Nat) (marks : Std.HashSet Nat) (pos : Nat) :
    Counted initial calls (streettUpdateP n aux marks pos).1 := by
  unfold streettUpdateP
  split
  split <;> exact h

private theorem pop {aux : StreettAuxF σ} (h : Counted initial calls aux)
    (cs : CompiledSpec σ L) (cr : Nat) (step : DFSStep σ Nat) :
    Counted initial calls (streettPopF cs cr aux step).1 := by
  have closed := flush step.pos aux.live aux.liveIndex aux.dead h
  rcases aux with ⟨live, idx, dead, ds, wit, wo, ps, ls, lo, ws⟩
  simp only [streettPopF]
  split
  · exact h
  split
  · split
    · exact closed
    split <;> exact closed
  split <;> exact h

private abbrev Result (σ : Type u) [BEq σ] [Hashable σ] (μ : Type x) :=
  Option (σ × List σ) × StreettAuxF σ × μ

variable (cs : CompiledSpec σ L) (cr : Nat)
    (next : μ → σ → Expansion σ × μ) (counter : μ → Nat)
    (inc : ∀ m q, counter (next m q).2 = counter m + 1)

include inc in
private theorem dfs (initial : Nat) (succs : σ → Array σ)
    (marks : σ → σ → Std.HashSet Nat) :
    ∀ (m : μ) (aux : StreettAuxF σ) (stk : List (Frame σ Nat)) (r : Result σ μ),
      dfsGoM (streettOpsP cs cr) succs marks next m aux stk = some r →
      Counted initial (counter m) aux → Counted initial (counter r.2.2) r.2.1 := by
  refine dfsGoM.partial_correctness (streettOpsP cs cr) succs marks next
    (fun m aux _ r => Counted initial (counter m) aux → Counted initial (counter r.2.2) r.2.1) ?_
  intro go ih m aux stk r hr h
  cases stk with
  | nil =>
    simp only [Option.some.injEq] at hr
    subst r
    exact h
  | cons fr rest =>
    obtain ⟨step, hs⟩ := fr
    by_cases edge : step.idx < step.succ.size
    · simp only [edge, dite_true] at hr
      cases status : (streettOpsP cs cr).getStatus aux step.succ[step.idx] with
      | dead =>
        simp only [status] at hr
        exact ih _ _ _ _ hr h
      | live p =>
        let bits := step.succMarks[step.idx]'(by omega)
        have h' := update h cs.numMarks bits p
        rcases hu : (streettOpsP cs cr).update aux (step.succMarks[step.idx]'(by omega)) p with
          ⟨aux', found⟩
        simp only [status, hu] at hr
        change streettUpdateP cs.numMarks aux bits p = (aux', found) at hu
        rw [hu] at h'
        cases found with
        | true =>
          simp only [ite_true, Option.some.injEq] at hr
          subst r
          exact h'
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hr
          exact ih _ _ _ _ hr h'
      | unknown =>
        let bits := step.succMarks[step.idx]'(by omega)
        let d := step.succ[step.idx]
        have h' := push h d bits status
        simp only [status] at hr
        rw [← inc m d] at h'
        exact ih _ _ _ _ hr h'
    · rcases hp : (streettOpsP cs cr).pop succs marks aux step with ⟨aux', found⟩
      simp only [edge, dite_false, hp] at hr
      have h' := pop h cs cr step
      change streettPopF cs cr aux step = (aux', found) at hp
      rw [hp] at h'
      cases found with
      | true =>
        simp only [Option.some.injEq] at hr
        subst r
        exact h'
      | false => exact ih _ _ _ _ hr h'

include inc in
private theorem fromRoot (initial : Nat) (succs : σ → Array σ) (marks : σ → σ → Std.HashSet Nat)
    (m : μ) (aux : StreettAuxF σ) (q : σ) (r : Result σ μ)
    (hr : dfsFromRootM (streettOpsP cs cr) succs marks next m aux q = some r)
    (fresh : (streettOpsP cs cr).getStatus aux q = .unknown) (h : Counted initial (counter m) aux) :
    Counted initial (counter r.2.2) r.2.1 := by
  unfold dfsFromRootM at hr
  have h' := push h q (Std.HashSet.emptyWithCapacity 0) fresh
  rcases hp : (streettOpsP cs cr).push aux q (Std.HashSet.emptyWithCapacity 0) with ⟨aux', pos⟩
  rcases hx : next m q with ⟨⟨e, he⟩, m'⟩
  simp only [hp, hx] at hr
  change streettPushF aux q (Std.HashSet.emptyWithCapacity 0) = (aux', pos) at hp
  rw [hp, ← inc m q, hx] at h'
  exact dfs cs cr next counter inc initial succs marks _ _ _ _ hr h'

include inc in
private theorem roots (initial : Nat) (succs : σ → Array σ) (marks : σ → σ → Std.HashSet Nat)
    (qs : List σ) (m : μ) (aux : StreettAuxF σ) (r : Result σ μ)
    (hr : genericDFSGoM (streettOpsP cs cr) succs marks next qs m aux = some r)
    (h : Counted initial (counter m) aux) : Counted initial (counter r.2.2) r.2.1 := by
  induction qs generalizing m aux with
  | nil =>
    rw [genericDFSGoM] at hr
    simp only [Option.some.injEq] at hr
    subst r
    exact h
  | cons q qs ih =>
    rw [genericDFSGoM] at hr
    cases status : (streettOpsP cs cr).getStatus aux q with
    | dead | live =>
      simp only [status] at hr
      exact ih _ _ hr h
    | unknown =>
      simp only [status] at hr
      cases call : dfsFromRootM (streettOpsP cs cr) succs marks next m aux q with
      | none => simp [call] at hr
      | some d =>
        obtain ⟨found, aux', m'⟩ := d
        have h' := fromRoot cs cr next counter inc initial succs marks m aux q _ call status h
        cases found with
        | none =>
          simp only [call] at hr
          exact ih _ _ hr h'
        | some a =>
          simp only [call, Option.some.injEq] at hr
          subst r
          exact h'

include inc in
/-- Each expansion increments a counter once. For every returned pass, its
increase is exactly Lasso's explored count, even with repeated roots or
early termination on an accepting component. -/
theorem streettRunM_count (qs : List σ) (m : μ)
    (r : Option (σ × List σ) × StreettAuxF σ × μ)
    (hr : streettRunM cs cr next qs m = some r) :
    counter r.2.2 = counter m + r.2.1.live.size + r.2.1.dead.size := by
  unfold streettRunM at hr
  have init : Counted (counter m) (counter m) (streettInitAuxF : StreettAuxF σ) := by
    simp [Counted, Accounted, streettInitAuxF]
  exact (roots cs cr next counter inc (counter m) _ _ _ _ _ _ hr init).1

section Interned

variable {α : Type u} [BEq α] [Hashable α] {τ : Type v}
  (sys : IdSys α τ) (tgba : TGBA α) (spec : CompiledSpec Vertex (Std.HashSet α))

/-- The actual id-based expansion increments Lasso's callback counter. -/
theorem streettRunM_calls (regions : Nat) (qs : List Vertex) (st : St τ)
    (r : Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ)
    (hr : streettRunM spec regions (expand sys tgba spec) qs st = some r) :
    r.2.2.calls = st.calls + r.2.1.live.size + r.2.1.dead.size :=
  streettRunM_count spec regions (expand sys tgba spec) St.calls
    (by intro m q; simp [expand, St.load]) qs st r hr

/-- The filtering done in a candidate expansion still makes one callback. -/
theorem candidateRunM_calls (c : Candidate Vertex) (st : St τ)
    (r : Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ)
    (hr : candidateRunM spec (keptExpand sys tgba spec) c st = some r) :
    r.2.2.calls = st.calls + r.2.1.live.size + r.2.1.dead.size := by
  unfold candidateRunM at hr
  refine streettRunM_count _ _ _ St.calls ?_ _ st r hr
  intro m q
  simp [keptExpand, St.load]

/-- Every candidate restarts from an empty live stack and dead set. Work on
a vertex retained by several candidates counts once per expansion. -/
theorem pruneLoopM_calls :
    ∀ (explored : Nat) (cs : List (Candidate Vertex)) (st : St τ)
      (r : Option (Vertex × Array Vertex × Array (Array Vertex) × Array Nat × Candidate Vertex)
        × Nat × St τ),
      pruneLoopM spec (keptExpand sys tgba spec) explored cs st = some r →
      explored + r.2.2.calls = st.calls + r.2.1 := by
  refine pruneLoopM.partial_correctness spec (keptExpand sys tgba spec)
    (fun n _ m r => n + r.2.2.calls = m.calls + r.2.1) ?_
  intro go ih n cs st r hr
  cases cs with
  | nil =>
    simp only [Option.some.injEq] at hr
    subst r
    exact Nat.add_comm _ _
  | cons c cs =>
    simp only at hr
    cases run : candidateRunM spec (keptExpand sys tgba spec) c st with
    | none => simp [run] at hr
    | some d =>
      obtain ⟨hit, aux, st'⟩ := d
      have count := candidateRunM_calls sys tgba spec c st _ run
      simp only at count
      simp only [run] at hr
      cases hit with
      | none =>
        have recCount := ih _ _ _ _ hr
        omega
      | some found =>
        obtain ⟨a, stem⟩ := found
        simp only [Option.some.injEq] at hr
        subst r
        simp only
        omega

private theorem split_calls (kept : Formula α) (dss : List (List (NNF.FairDisjunct α)))
    (roots : List Nat) (st st' : St τ) (n : Nat)
    (h : checkSplit sys kept dss roots st = (.empty n, st')) :
    st'.calls = st.calls + n := by
  unfold checkSplit at h
  split at h
  · simp only [Prod.mk.injEq, Outcome.empty.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  rename_i a ha
  dsimp only at h
  split at h
  · simp at h
  · split at h <;> simp at h
  rename_i aux mid run
  have first := streettRunM_calls sys a _ _ _ st _ run
  simp only at first
  split at h
  · simp at h
  · rename_i total final prune
    have later := pruneLoopM_calls sys a _ _ _ mid _ prune
    simp only at later
    simp only [Prod.mk.injEq, Outcome.empty.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  · split at h <;> simp at h

private theorem branches_calls (dss : List (List (NNF.FairDisjunct α))) (roots : List Nat)
    (bs : List (List (List (NNF.FairDisjunct α)) × List (NNF α)))
    (n : Nat) (st st' : St τ) (total : Nat)
    (h : checkBranches sys dss roots bs n st = (.empty total, st')) :
    n + st'.calls = st.calls + total := by
  induction bs generalizing n st with
  | nil =>
    simp only [checkBranches, Prod.mk.injEq, Outcome.empty.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Nat.add_comm _ _
  | cons b bs ih =>
    rw [checkBranches] at h
    cases split : checkSplit sys (keptProperty b.2) (dss ++ b.1) roots st with
    | mk verdict mid =>
      cases verdict with
      | empty k =>
        have one := split_calls sys _ _ roots st mid k split
        simp only [split] at h
        have rest := ih _ _ h
        omega
      | found | fallback => simp [split] at h

/-- At the public interned core, the explored count of every empty verdict
equals the actual callback count across all roots, candidates and branches. -/
theorem check_calls [DecidableEq α] (φ : Formula α) (roots : List Nat) (table final : τ)
    (explored calls : Nat) (h : Lasso.InternNat.check sys φ roots table = (.empty explored, final, calls)) :
    calls = explored := by
  unfold Lasso.InternNat.check at h
  dsimp only at h
  generalize he : checkBranches sys _ roots _ _ _ = out at h
  obtain ⟨verdict, t, n⟩ := out
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simpa using branches_calls sys _ _ _ _ _ _ _ he

end Interned

end GenericLasso.Interned.Counts
