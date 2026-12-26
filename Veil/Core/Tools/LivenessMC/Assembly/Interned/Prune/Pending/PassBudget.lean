module

public import Budget
import all Pass
import all Counts
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPrune
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP

/-! Every push consumes a fresh vertex. Every pop adds just the
newly retired suffix to the dead set. Charging all the siblings to
that suffix bounds a full pass even if the expansion table changes. -/
@[expose] public section

namespace GenericLasso.Interned.Prune.Budget
open Lasso Lasso.InternNat

variable {σ : Type u} {L : Type w} {μ : Type x}
    [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

def Ready (qs : List (Candidate σ)) := ∀ c ∈ qs, c.states.isEmpty = false

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem ready_append (xs ys : List (Candidate σ)) :
    Ready (xs ++ ys) ↔ Ready xs ∧ Ready ys := by
  simp only [Ready,List.forall_mem_append]

variable (keys : List σ) (cs : CompiledSpec σ L) (bits : Nat)

private def Covered (live : Array σ) (dead : Std.HashSet σ) : Prop :=
  (∀ q ∈ live, q ∈ keys) ∧ (∀ q ∈ dead, q ∈ keys)

private structure Valid (a : StreettAuxF σ) : Prop where
  counted : Counts.Accounted 0 (a.live.size + a.dead.size) a.live a.liveIndex a.dead
  room : a.live.size + a.dead.size + Pass.remaining keys a ≤ keys.length
  mass_le : mass cs a.pending.toList ≤ a.dead.size * (perVertex cs bits - 1)
  ready : Ready a.pending.toList
  covered : Covered keys a.live a.dead

private theorem initial : Valid keys cs bits streettInitAuxF := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Counts.Accounted,streettInitAuxF]
  · simp only [streettInitAuxF,Pass.remaining, Array.size_empty,Std.HashSet.size_emptyWithCapacity,Nat.zero_add]
    exact List.length_filter_le _ _
  · simp [streettInitAuxF,mass]
  · simp [streettInitAuxF,Ready]
  · simp [streettInitAuxF,Covered]

private theorem push {a : StreettAuxF σ} (h : Valid keys cs bits a)
    (q : σ) (mem : q ∈ keys) (marks : Std.HashSet Nat)
    (fresh : liveStatusOfP a.liveIndex a.dead q = .unknown) :
    Valid keys cs bits (streettPushF a q marks).1 := by
  obtain ⟨count,ok⟩ := Counts.push (aux:=a) h.counted q marks fresh
  refine ⟨⟨by omega,ok⟩,?_,h.mass_le,h.ready,?_,h.covered.2⟩
  · have := Pass.push_lt mem fresh marks
    have := h.room
    omega
  · intro x hx
    rcases Array.mem_push.mp hx with prev|rfl
    · exact h.covered.1 x prev
    · exact mem

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem update {a : StreettAuxF σ} (h : Valid keys cs bits a)
    (marks : Std.HashSet Nat) (pos : Nat) :
    Valid keys cs bits (streettUpdateP cs.numMarks a marks pos).1 := by
  unfold streettUpdateP
  split
  split <;> exact ⟨h.counted,h.room,h.mass_le,h.ready,h.covered⟩

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem blame_ready (ps : Array (Candidate σ)) (ok : Ready ps.toList)
    (opts : Array Nat) (states : Std.HashSet σ) :
    Ready (opts.foldl (fun qs o =>
      let c : Candidate σ := ⟨states,bits ||| (1 <<< o)⟩
      if c.states.isEmpty || bits.testBit o then qs else qs.push c) ps).toList := by
  rw [← Array.foldl_toList]
  intro c hc
  replace hc := Array.mem_def.mpr hc
  rcases (mem_foldl_push_cond _ _ _ _ _).mp hc with old|⟨i,_,guard,rfl⟩
  · exact ok c (by simpa using old)
  · exact (Bool.or_eq_false_iff.mp guard).1

variable [Inhabited σ]

private theorem pop {a : StreettAuxF σ} (h : Valid keys cs bits a) (step : DFSStep σ Nat) :
    Valid keys cs bits (streettPopF cs bits a step).1 := by
  let r := liveFlush a.live a.liveIndex a.dead step.pos
  have released : r.2.2.size = a.dead.size + (a.live.size-step.pos) := by
    have count : a.live.size + a.dead.size = 0 + r.1.size + r.2.2.size :=
      (Counts.flush step.pos a.live a.liveIndex a.dead h.counted).1
    have len : r.1.size = min a.live.size step.pos := liveFlush_fst_size _ _ _ _
    omega
  have newMass : mass cs a.pending.toList ≤ r.2.2.size * (perVertex cs bits - 1) :=
    Nat.le_trans h.mass_le (Nat.mul_le_mul_right _ (by rw [released]; omega))
  obtain ⟨count,ok⟩ := Counts.pop (aux:=a) h.counted cs bits step
  refine ⟨⟨by omega,ok⟩,?_,?_,?_,?_⟩
  · have := Pass.pop_le keys cs bits a step
    have := h.room
    omega
  · simp only [streettPopF]
    split
    · exact h.mass_le
    split
    · split
      · exact newMass
      split
      · exact newMass
      rename_i opts fail
      refine Nat.le_trans (charge cs bits _ _ a.live step.pos a.pending fail) ?_
      change _ ≤ r.2.2.size * _
      rw [released,Nat.add_mul]
      exact Nat.add_le_add_right h.mass_le _
    split <;> exact h.mass_le
  · simp only [streettPopF]
    split
    · exact h.ready
    split
    · split
      · exact h.ready
      split
      · exact h.ready
      exact blame_ready _ _ h.ready _ _
    split <;> exact h.ready
  · have kept : Covered keys r.1 r.2.2 := by
      constructor
      · intro p hp
        obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp hp
        have small : i < a.live.size := by
          have size : r.1.size = min a.live.size step.pos := liveFlush_fst_size _ _ _ _
          omega
        have hit : a.live[i]! = p := by
          rw [← liveFlush_fst_getElem! step.pos a.live a.liveIndex a.dead i hi,
            getElem!_pos r.1 i hi]
          exact eq
        exact h.covered.1 p (by rw [← hit,getElem!_pos a.live i small]; exact Array.getElem_mem _)
      · intro p hp
        rcases liveFlush_dead_or_old step.pos a.live a.liveIndex a.dead p hp with old|⟨i,_,hi,eq⟩
        · exact h.covered.2 p old
        exact h.covered.1 p (by rw [← eq,getElem!_pos a.live i hi]; exact Array.getElem_mem _)
    simp only [streettPopF]
    split
    · exact h.covered
    split
    · split
      · exact kept
      split <;> exact kept
    split <;> exact h.covered

variable (expand : μ → σ → Expansion σ × μ)
  (closed : ∀ m q, q ∈ keys → ∀ v ∈ (expand m q).1.val.1, v ∈ keys)

private abbrev ops := streettOpsP cs bits

include closed in
private theorem dfs (succs : σ → Array σ) (marks : σ → σ → Std.HashSet Nat) :
    ∀ (m : μ) (a : StreettAuxF σ) (stk : List (Frame σ Nat)) (r : PassResult σ μ),
      dfsGoM (ops cs bits) succs marks expand m a stk = some r →
      Valid keys cs bits a → Pass.contained keys stk → Valid keys cs bits r.2.1 := by
  refine dfsGoM.partial_correctness (ops cs bits) succs marks expand
    (fun _ a stk r => Valid keys cs bits a → Pass.contained keys stk → Valid keys cs bits r.2.1) ?_
  intro go ih m a stack r hr h ok
  cases stack with
  | nil => cases hr; exact h
  | cons f rest =>
    obtain ⟨s,hs⟩ := f
    have row : ∀ v ∈ s.succ, v ∈ keys := ok _ List.mem_cons_self
    have tail : Pass.contained keys rest := fun _ h => ok _ (List.mem_cons_of_mem _ h)
    let adv : Frame σ Nat := ⟨{s with idx := s.idx+1},hs⟩
    have good : Pass.contained keys (adv :: rest) := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact row
      exact tail _ hg
    by_cases edge : s.idx < s.succ.size
    · simp only [edge,dite_true] at hr
      split at hr
      · exact ih _ _ _ _ hr h good
      · rename_i pos _
        have u := update keys cs bits h (s.succMarks[s.idx]'(by omega)) pos
        rcases hu : (ops cs bits).update a (s.succMarks[s.idx]'(by omega)) pos with ⟨b, found⟩
        simp only [hu] at hr
        change streettUpdateP cs.numMarks a (s.succMarks[s.idx]'(by omega)) pos = (b,found) at hu
        rw [hu] at u
        cases found
        · exact ih _ _ _ _ hr u good
        · cases hr; exact u
      · rename_i fresh
        have mem := row _ (Array.getElem_mem edge)
        refine ih _ _ _ _ hr (push keys cs bits h _ mem _ fresh) ?_
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact closed m _ mem
        exact good _ hg
    · rcases hp : (ops cs bits).pop succs marks a s with ⟨b, found⟩
      simp only [edge,dite_false,hp] at hr
      have u := pop keys cs bits h s
      change streettPopF cs bits a s = (b,found) at hp
      rw [hp] at u
      cases found
      · exact ih _ _ _ _ hr u tail
      · cases hr; exact u

include closed in
private theorem roots (succs : σ → Array σ) (marks : σ → σ → Std.HashSet Nat)
    (qs : List σ) (m : μ) (a : StreettAuxF σ) (r : PassResult σ μ)
    (hr : genericDFSGoM (ops cs bits) succs marks expand qs m a = some r)
    (h : Valid keys cs bits a) (allowed : qs ⊆ keys) : Valid keys cs bits r.2.1 := by
  induction qs generalizing m a with
  | nil => rw [genericDFSGoM] at hr; cases hr; exact h
  | cons q qs ih =>
    obtain ⟨mem,tail⟩ := List.cons_subset.mp allowed
    rw [genericDFSGoM] at hr
    split at hr
    · rename_i fresh
      cases run : dfsFromRootM (ops cs bits) succs marks expand m a q with
      | none => simp [run] at hr
      | some result =>
        obtain ⟨hit,b,m'⟩ := result
        simp only [run] at hr
        unfold dfsFromRootM at run
        have u := dfs keys cs bits expand closed succs marks _ _ _ _ run
          (push keys cs bits h q mem _ fresh) (by
            intro f hf
            obtain rfl := List.mem_singleton.mp hf
            exact closed m q mem)
        cases hit
        · exact ih m' b hr u tail
        · cases hr; exact u
    · exact ih _ _ hr h tail
    · exact ih _ _ hr h tail

include closed in
theorem pass (qs : List σ) (m : μ) (r : PassResult σ μ)
    (allowed : qs ⊆ keys) (run : streettRunM cs bits expand qs m = some r) :
    let a := r.2.1
    a.live.size + a.dead.size ≤ keys.length ∧
    mass cs a.pending.toList ≤ a.dead.size * (perVertex cs bits - 1) ∧ Ready a.pending.toList := by
  unfold streettRunM at run
  have good := roots keys cs bits expand closed _ _ _ _ _ _ run (initial _ _ _) allowed
  exact ⟨Nat.le_of_add_right_le good.room,good.mass_le,good.ready⟩

include closed in
theorem dead_subset (qs : List σ) (m : μ) (r : PassResult σ μ)
    (allowed : qs ⊆ keys) (run : streettRunM cs bits expand qs m = some r) :
    ∀ q ∈ r.2.1.dead, q ∈ keys := by
  unfold streettRunM at run
  exact (roots keys cs bits expand closed _ _ _ _ _ _ run (initial _ _ _) allowed).covered.2

include closed in
theorem first (qs : List σ) (m : μ) (r : PassResult σ μ)
    (allowed : qs ⊆ keys) (run : streettRunM cs 0 expand qs m = some r) :
    let a := r.2.1
    a.live.size + a.dead.size ≤ keys.length ∧
    mass cs a.pending.toList ≤ keys.length * (perVertex cs 0 - 1) := by
  obtain ⟨count,charge,_⟩ := pass keys cs 0 expand closed qs m r allowed run
  exact ⟨count,Nat.le_trans charge (Nat.mul_le_mul_right _ (by omega))⟩

end GenericLasso.Interned.Prune.Budget
