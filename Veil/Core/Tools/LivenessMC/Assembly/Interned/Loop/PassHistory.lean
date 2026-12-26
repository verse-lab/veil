module

public import PassTrace
import all Counts
import all Pass
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.LiveStack

@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary

variable {σ : Type u} {L : Type w} {d : Space σ} {cs : CompiledSpec σ L}
    {stack : Frames σ} {f : Frame σ Nat}

def newFrame (q : σ) (i : Nat) (marks : Std.HashSet Nat) (out : Expansion σ) : Frame σ Nat :=
  ⟨{state := q, pos := i, acc := marksToBitmask marks, succ := out.val.1,
    succMarks := out.val.2.1, succOpts := out.val.2.2, idx := 0}, out.property⟩

variable [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]
    {a : StreettAuxF σ} {q : σ}

namespace History

omit [LawfulHashable σ] in
/-- A fresh key has no live row and no witness. Giving it its actual
outgoing row therefore preserves all previously observed graph facts. -/
private theorem install {rows : σ → Row σ}
    (inv : InvF (graph rows) rows (stack.map (·.val)) a)
    (fresh : liveStatusOfP a.liveIndex a.dead q = .unknown) (search : a.witness.size = 0)
    (row : Row σ) :
    let rows' := fun x => if x == q then row else rows x
    InvF (graph rows') rows' (stack.map (·.val)) a := by
  intro rows'
  have miss : a.liveIndex[q]? = none := by
    unfold liveStatusOfP at fresh
    split at fresh
    · contradiction
    · assumption
  have keep : ∀ i, i < a.live.size → rows' a.live[i]! = rows a.live[i]! := by
    intro i hi
    have ne : a.live[i] ≠ q := by
      intro eq
      rw [← eq, inv.wf.fwd i hi] at miss
      contradiction
    simp [rows', getElem!_pos a.live i hi, ne]
  refine ⟨inv.wf,inv.size1,inv.size2,?_,inv.sorted,?_,inv.witOK.1,?_⟩
  · intro step member
    obtain ⟨i,s,x,y⟩ := inv.frames step member
    have eq := keep _ i
    rw [s] at eq
    exact ⟨i,s,by rw [graph,eq]; exact x,by rw [eq]; exact y⟩
  · intro i hi
    rw [graph, keep i hi]
    exact inv.retained i hi
  · intro i hi
    omega

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem count (h : History d cs a stack) :
    Counts.Accounted 0 (a.live.size + a.dead.size) a.live a.liveIndex a.dead := by
  exact ⟨by omega, fun i hi => ⟨h.lookup.fwd i hi,h.disjoint i hi⟩⟩

omit [Inhabited σ] in
theorem push_budget (hq : q ∈ d.keys)
    (fresh : liveStatusOfP a.liveIndex a.dead q = .unknown) (marks : Std.HashSet Nat) :
    Pass.remaining d.keys (streettPushF a q marks).1 < Pass.remaining d.keys a :=
  Pass.push_lt hq fresh marks

theorem push (h : History d cs a stack) (hq : q ∈ d.keys)
    (fresh : liveStatusOfP a.liveIndex a.dead q = .unknown)
    (marks : Std.HashSet Nat) (fit : marksToBitmask marks < 2^64)
    (out : Expansion σ) (valid : Legal d cs out.val) :
    History d cs (streettPushF a q marks).1 (newFrame q a.live.size marks out :: stack) := by
  obtain ⟨rows,ok,inv⟩ := h.observed
  let rows' := fun x => if x == q then out.val else rows x
  have ok' : ∀ x, Legal d cs (rows' x) := by
    intro x
    unfold rows'
    split
    · exact valid
    · exact ok _
  have ext := install inv fresh h.searching out.val
  have new := ext.push q marks (by rw [← liveStatusOfP_forget, fresh];rfl)
    (by rfl) (marksToBitmask marks)
  have heq : rows' q = out.val := by simp [rows']
  change InvF (graph rows') rows'
    ({ state := q, pos := a.live.size, acc := marksToBitmask marks, succ := (rows' q).1,
       succMarks := (rows' q).2.1, succOpts := (rows' q).2.2, idx := 0 } :: stack.map (·.val))
      (streettPushF a q marks).1 at new
  rw [heq] at new
  obtain ⟨size,counted⟩ := Counts.push (aux := a) h.count q marks fresh
  refine ⟨⟨rows',ok',new⟩, .push h.shape valid (Nat.zero_le _) fit (Nat.le_refl _) (by decide)
    h.empty, ?_, by simp, h.searching,fun i hi => (counted i hi).2,?_⟩
  · simp only [streettPushF, Array.toList_push]
    exact List.append_subset.mpr ⟨h.cover, (by simpa)⟩
  · have := push_budget hq fresh marks
    have := h.budget
    omega

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem record {rows : σ → Row σ}
    (inv : InvF (graph rows) rows (f.val :: stack.map (·.val)) a) :
    InvF (graph rows) rows (stack.map (·.val)) (Recorded.row a f.val) := by
  obtain ⟨pos,state,ss,os⟩ := inv.frames f.val List.mem_cons_self
  refine ⟨inv.wf, by simp [Recorded.row,inv.size1], by simp [Recorded.row,inv.size2],
    fun st mem => inv.frames _ (List.mem_cons_of_mem _ mem),
    (List.pairwise_cons.mp inv.sorted).2,?_,inv.witOK⟩
  intro i hi
  by_cases same : f.val.pos = i
  · subst i
    right; left
    simp only [Recorded.row, state]
    constructor
    · rw [getElem!_pos _ _ (by rw [Array.size_setIfInBounds,inv.size1];exact pos),
        Array.getElem_setIfInBounds_self,ss]
    · rw [getElem!_pos _ _ (by rw [Array.size_setIfInBounds,inv.size2];exact pos),
        Array.getElem_setIfInBounds_self,os]
  rcases inv.retained i hi with ⟨st,mem,here⟩ | ⟨ss,os⟩ | before
  · exact .inl ⟨st,(List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction),here⟩
  · right; left
    simp only [Recorded.row, getElem!_def, Array.getElem?_setIfInBounds_ne same] at ss os ⊢
    exact ⟨ss,os⟩
  · exact .inr (.inr fun st mem => before st (List.mem_cons_of_mem _ mem))

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem parent {g : Frame σ Nat} (h : History d cs a (f::g::stack))
    {low mask : Nat} (parent : a.dstack.pop.back? = some (low,mask))
    (l k : W) (down : l.toNat ≤ low) :
    History d cs (Parent.pop a f l k) (g::stack) := by
  obtain ⟨rows,ok,inv⟩ := h.observed
  have saved := record (f := f) (stack := g::stack) inv
  obtain ⟨_,_,_,tail,_⟩ := h.shape.head
  refine ⟨⟨rows,ok,saved.wf,saved.size1,saved.size2,saved.frames,saved.sorted,saved.retained,
    saved.witOK⟩,tail.replace parent l k down,h.cover,by simp,h.searching,h.disjoint,h.budget⟩

/-- The state after retiring a component and publishing its pending
work. The table and masks still describe unvisited roots. -/
def retire (a : StreettAuxF σ) (f : Frame σ Nat) (pending : Array (Candidate σ)) :
    StreettAuxF σ :=
  let b := Recorded.row a f.val
  let r := liveFlush a.live a.liveIndex a.dead f.val.pos
  {a with
    live := r.1, liveIndex := r.2.1, dead := r.2.2, dstack := a.dstack.pop
    liveSuccs := b.liveSuccs.shrink f.val.pos, liveOpts := b.liveOpts.shrink f.val.pos, pending}

theorem retire_count (h : History d cs a (f::stack)) (pending : Array (Candidate σ)) :
    let b := retire a f pending
    b.live.size + b.dead.size = a.live.size + a.dead.size := by
  have count := (Counts.flush f.val.pos a.live a.liveIndex a.dead h.count).1
  simpa only [retire, Nat.zero_add] using count.symm

omit [Inhabited σ] in
theorem retire_budget (pending : Array (Candidate σ)) :
    Pass.remaining d.keys (retire a f pending) ≤ Pass.remaining d.keys a :=
  Pass.flush_le d.keys f.val.pos a.live a.liveIndex a.dead

theorem pop (h : History d cs a (f::stack)) (pending : Array (Candidate σ)) :
    History d cs (retire a f pending) stack := by
  obtain ⟨rows,ok,inv⟩ := h.observed
  have saved := record (f := f) (stack := stack) inv
  obtain ⟨_,_,_,tail,_,_,_,_,_,root⟩ := h.shape.head
  have pos := h.pos List.mem_cons_self
  have size : (retire a f pending).live.size = f.val.pos :=
    liveFlush_size _ _ _ _ (Nat.le_of_lt pos)
  refine ⟨⟨rows,ok, InvF.flush a.live a.liveIndex a.dead a.dstack.pop a.witness a.witnessOpts
    pending a.witnessSuccs _ _ f.val.pos saved.wf saved.size1 saved.size2 saved.frames
    (List.pairwise_cons.mp inv.sorted).1 saved.sorted saved.retained saved.witOK⟩,
    tail,?_,fun eq => size.trans (root eq), h.searching, ?_, ?_⟩
  · intro q hq
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hq
    rw [Array.length_toList] at hi
    have bound : i < a.live.size := by omega
    rw [Array.getElem_toList, ← getElem!_pos (retire a f pending).live i hi] at eq
    change (liveFlush a.live a.liveIndex a.dead f.val.pos).1[i]! = q at eq
    rw [liveFlush_fst_getElem! _ _ _ _ _ hi, getElem!_pos a.live i bound] at eq
    exact h.cover (by rw [← eq]; simp)
  · exact fun i hi => ((Counts.flush f.val.pos a.live a.liveIndex a.dead h.count).2 i hi).2
  · rw [h.retire_count]
    exact Nat.le_trans (Nat.add_le_add_left (retire_budget pending) _) h.budget

end History
end GenericLasso.Interned.Loop
