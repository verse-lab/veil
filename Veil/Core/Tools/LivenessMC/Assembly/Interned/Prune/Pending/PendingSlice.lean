module

public import PendingSpace
public import PassFrame
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Prune
open GenericLace.Native Lasso Stack Loop Std.ExtHashMap

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- All in-memory fields used in the pending branch of the controller. -/
structure PendingJob (σ : Type u) [BEq σ] [Hashable σ] where
  pass : W
  frame : W
  l : Layout σ
  live : Array σ
  lo : Nat
  rows : List (σ × Array σ × Array Nat)
  committed : W
  mask : W
  b : PendingSpace
  xs : List Batch
  ys : List Batch

namespace PendingJob

variable {σ : Type u} [BEq σ] [Hashable σ] (j : PendingJob σ)

def n := j.live.size - j.lo
def slot := endAt j.l.live j.lo 24
def fresh := j.b.batch
def stop := j.b.stop j.n
def width := Capture.width j.n
def entries := j.b.slots.take j.n
def roots := (sccSetOf j.live j.lo).toList
def copied := j.roots.map j.l.ptr
def tail := cursor (j.pass+168) j.xs
def front := j.b.front j.xs j.committed j.mask
def last := cursor (j.pass+168) j.front

def fields :=
  wordAt (j.pass+32) j.frame ⋆ (wordAt (j.pass+64) (.ofNat 64 j.live.size) ⋆
  (wordAt (j.frame+64) (.ofNat 64 j.lo) ⋆ (wordAt (j.frame+48) j.slot ⋆
  (wordAt (j.pass+136) j.committed ⋆ wordAt (j.pass+160) j.mask))))

def portion (lo hi : W) (ws : List W) := Capture.input j.l j.slot j.b.bucket j.fresh
  j.b.dst lo hi j.rows j.width ws

def vacant := header j.fresh j.b.oldNext j.b.oldC j.b.oldMask
def spare := spareAfter j.fresh j.committed j.mask j.b.oldNext j.b.oldC j.b.oldMask

def preserved (R : Region) :=
  j.fields ⋆ (j.b.pointers j.pass j.fresh j.b.dst j.tail ⋆
    (queue (j.pass+168) (j.xs ++ j.ys) ⋆ (j.vacant ⋆ R)))

def start (R : Region) :=
  j.portion j.b.oldStart j.b.oldStop j.entries ⋆ j.preserved R

def captured (R : Region) :=
  j.portion j.b.dst j.stop j.copied ⋆ j.preserved R

def kept (t : W) (R : Region) :=
  j.fields ⋆ (j.b.pointers j.pass (j.fresh+40) j.stop t ⋆
    (j.portion j.b.dst j.stop j.copied ⋆ R))

def prepared (R : Region) :=
  queue (j.pass+168) (j.xs ++ j.ys) ⋆ (j.vacant ⋆ j.kept j.tail R)

def offered (t : W) (R : Region) :=
  queue (j.pass+168) (j.front ++ j.ys) ⋆ (j.spare ⋆ j.kept t R)

def finish (R : Region) := j.offered j.last R

structure Valid : Prop where
  bound : j.lo < j.live.size
  room : j.b.Room j.n
  rows : j.rows.map Prod.fst = (j.live.extract j.lo j.live.size).toList
  nd : (j.live.extract j.lo j.live.size).toList.Nodup
  nz : ∀ q ∈ j.roots, j.l.ptr q ≠ 0

theorem Valid.entries {j : PendingJob σ} (h : j.Valid) : j.entries.length = j.n :=
  List.length_take_of_le h.room.count

variable [LawfulBEq σ]

private theorem pick_scratch (ptr : σ → W) {k : σ} {keys : List σ} (hk : k ∈ keys) :
    Capture.scratch ptr keys = Capture.node ptr k 0 ⋆ Capture.scratch ptr (keys.erase k) := by
  induction keys with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = k
    · subst k
      simp [Capture.scratch]
    rw [Capture.scratch,List.erase_cons_tail (by simpa using h),Capture.scratch]
    rw [ih ((List.mem_cons.mp hk).resolve_left (Ne.symm h)),sep_comm_l]

private theorem take_scratch (ptr : σ → W) {keys part : List σ}
    (nd : part.Nodup) (sub : part ⊆ keys) :
    ∃ G, Capture.scratch ptr keys = Capture.scratch ptr part ⋆ G := by
  induction part generalizing keys with
  | nil => exact ⟨_,(emp_sep _).symm⟩
  | cons k ks ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hk,sub⟩ := List.cons_subset.mp sub
    have incl : ks ⊆ keys.erase k := by
      intro i hi
      have ne : i ≠ k := fun eq => absent (eq ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (sub hi)
    obtain ⟨G,rest⟩ := ih nd incl
    refine ⟨G,?_⟩
    rw [pick_scratch ptr hk,rest,Capture.scratch,sep_assoc]

omit [BEq σ] [LawfulBEq σ] in
private theorem take_buckets (ptr : σ → W) (d : W) {n m : Nat} (le : n ≤ m) :
    ∃ G, Capture.buckets ptr d (List.replicate m []) =
      Capture.buckets ptr d (List.replicate n []) ⋆ G := by
  have eq := List.take_append_drop n (List.replicate m ([] : List σ))
  rw [List.take_replicate,Nat.min_eq_left le] at eq
  rw [← eq,Capture.split]
  exact ⟨_,rfl⟩

omit [LawfulBEq σ] in
private theorem arena {L : Type w} (c : Arena σ L) (x : Component σ)
    (same : x.pass = c.pass) (layout : x.l = c.l)
    (v : x.Valid c.cs.numMarks) (mask : W) (saved : Region) :
    let data := (Stack.rows x.retained).drop x.step.pos
    let p := endAt c.live x.step.pos 24
    let rest := x.pending.before (c.selection x mask saved)
    ∃ G, Boundary.header c.pass 2 x.frame ⋆ rest =
      liveAt c.l p data ⋆
      ((wordAt (c.pass+32) x.frame ⋆ (wordAt (c.pass+64) (.ofNat 64 x.a.live.size) ⋆
      (wordAt (x.frame+64) (.ofNat 64 x.step.pos) ⋆ (wordAt (x.frame+48) p ⋆
      (wordAt (c.pass+136) (.ofNat 64 c.committed) ⋆ wordAt (c.pass+160) mask))))) ⋆ G) := by
  intro data p rest
  have valid : x.pending.Valid := v.valid
  have split := Flush.separate c.l x.keys valid.bound valid.succs valid.opts
    x.retained.liveIndex x.retained.dead
  change Flush.region c.l x.keys (Stack.rows x.retained) _ _ =
    Flush.region c.l x.keys (Flush.remaining x.retained x.step.pos) _ _ ⋆
    liveAt c.l p data at split
  simp only [rest,Boundary.header,Boundary.Pending.before,Component.pending,Flush.liveBefore,
    same,layout,split,Flush.limits,Flush.cursorsAt,Flush.copyAt,Arena.selection,Component.fields,
    Component.property,Select.inputAt,show x.retained.live = x.a.live by rfl]
  refine ⟨wordAt c.pass 2 ⋆
    (Flush.region c.l x.keys (Flush.remaining x.retained x.step.pos)
      x.retained.liveIndex x.retained.dead ⋆
    (wordAt (c.pass+48) (endAt c.l.live x.a.live.size 24) ⋆
    (Flush.copyAt (c.pass+72) (x.frame+32) x.current.edges x.saved.edges ⋆
    (Flush.copyAt (c.pass+80) (x.frame+40) x.current.marks x.saved.marks ⋆
    (Flush.copyAt (c.pass+88) (x.frame+72) x.current.capacity x.saved.capacity ⋆
    (wordAt (c.pass+24) c.l.dfs ⋆
      x.fields c.cs.numMarks (wordAt (c.pass+112) c.spec ⋆
        (wordAt (c.pass+128) (.ofNat 64 (Select.groups c.cs 0).length) ⋆
          (Select.packedAt c.spec (Select.options c.cs 0) (Select.groups c.cs 0) ⋆ saved))))))))),?_⟩
  simp only [Component.fields,same,Flush.copyAt,p,show c.l.live = c.live by rfl]
  ac_rfl

def ofComponent {L : Type w} (c : Arena σ L) (x : Component σ)
    (b : PendingSpace) (xs ys : List Batch) (mask : W) : PendingJob σ :=
  ⟨c.pass,x.frame,c.l,x.a.live,x.step.pos,(Stack.rows x.retained).drop x.step.pos,
    .ofNat 64 c.committed,mask,b,xs,ys⟩

omit [LawfulBEq σ] in
theorem rows_eq {L : Type w} (c : Arena σ L) (x : Component σ) (v : x.Valid c.cs.numMarks) :
    ((Stack.rows x.retained).drop x.step.pos).map Prod.fst =
      (x.a.live.extract x.step.pos x.a.live.size).toList := by
  have succ : x.retained.liveSuccs.size = x.a.live.size := v.valid.succs
  have opts : x.retained.liveOpts.size = x.a.live.size := v.valid.opts
  rw [List.map_drop,Stack.rows,List.map_fst_zip (by
    simp [succ,opts,show x.retained.live = x.a.live by rfl])]
  simp [show x.retained.live = x.a.live by rfl,List.extract_eq_take_drop]
  exact (List.take_of_length_le (by simp)).symm

/-- Pull the live suffix, its vertex scratch, bucket prefix and root
storage out of the unchanged DFS frame. Reassembling the exact same
frame after the two calls also returns the unused scratch to the caller. -/
theorem expose {L : Type w} (c : Arena σ L) (x : Component σ)
    (same : x.pass = c.pass) (layout : x.l = c.l)
    (v : x.Valid c.cs.numMarks) (nd : (x.a.live.extract x.step.pos x.a.live.size).toList.Nodup)
    (b : PendingSpace) (room : b.Room (x.a.live.size-x.step.pos))
    (keys : List σ) (sub : x.keys ⊆ keys)
    (xs ys : List Batch) (mask : W) (saved R : Region) :
    let j := ofComponent c x b xs ys mask
    let frame := x.pending.before (c.selection x mask saved)
    ∃ G, Boundary.header c.pass 2 x.frame ⋆ (frame ⋆ (b.before c.pass c.ptr keys xs ys ⋆ R)) =
        j.start G ∧
      j.finish G =
        Boundary.header c.pass 2 x.frame ⋆ (frame ⋆
          (b.after c.pass c.ptr keys xs ys (.ofNat 64 c.committed) mask j.n j.roots ⋆ R)) := by
  intro j frame
  obtain ⟨H,base⟩ := arena c x same layout v mask saved
  have included : (x.a.live.extract x.step.pos x.a.live.size).toList ⊆ keys := by
    have drop : (x.a.live.extract x.step.pos x.a.live.size).toList =
        x.a.live.toList.drop x.step.pos := by
      simp [List.extract_eq_take_drop]
      exact List.take_of_length_le (by simp)
    rw [drop]
    exact List.Subset.trans (List.drop_subset _ _) (List.Subset.trans v.valid.covers sub)
  obtain ⟨T,states⟩ := take_scratch c.ptr nd included
  have amount : j.width ≤ 3*b.maxSlice := by
    have pos : 0 < j.n := Nat.sub_pos_of_lt v.pos
    exact Nat.le_trans (Capture.room j.n pos) (Nat.mul_le_mul_left 3 room.size)
  obtain ⟨Q,bins⟩ := take_buckets c.ptr b.bucket amount
  have words : wordsAt b.dst b.slots =
      wordsAt b.dst j.entries ⋆ wordsAt (b.stop j.n) (b.slots.drop j.n) := by
    have split := Capture.words_append (p:=b.dst) (b.slots.take j.n) (b.slots.drop j.n)
    rw [List.take_append_drop,List.length_take_of_le (show j.n ≤ b.slots.length from room.count)] at split
    exact split
  have body : Boundary.header c.pass 2 x.frame ⋆ frame = liveAt j.l j.slot j.rows ⋆ (j.fields ⋆ H) :=
    base
  have extracted : j.rows.map Prod.fst =
      (x.a.live.extract x.step.pos x.a.live.size).toList := rows_eq c x v
  have ptr : j.l.ptr = c.ptr := rfl
  refine ⟨H ⋆ (T ⋆ (Q ⋆ (wordsAt (b.stop j.n) (b.slots.drop j.n) ⋆ R))),?_,?_⟩
  · rw [← sep_assoc (Boundary.header c.pass 2 x.frame) frame,body]
    simp only [PendingSpace.before,PendingSpace.buffers,states,bins,words,start,portion,
      Capture.input,extracted,ptr,preserved,vacant,tail,fresh]
    ac_rfl
  · rw [← sep_assoc (Boundary.header c.pass 2 x.frame) frame,body]
    simp only [PendingSpace.after,PendingSpace.buffers,states,bins,finish,offered,kept,
      portion,Capture.input,extracted,ptr,spare,front,copied,last,stop,fresh]
    ac_rfl

end PendingJob
end GenericLasso.Interned.Prune
