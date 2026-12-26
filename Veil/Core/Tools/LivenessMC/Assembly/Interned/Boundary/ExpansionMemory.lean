module

public import ChildMemory
public import RetainFrame
public import Retained
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Lasso Lasso.InternNat Std.ExtHashMap Stack Push Retain

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ]

/-- Row just supplied by the expansion provider. The old live rows
are represented by prior. The new row still has size zero
in the freshly pushed live slot. The pointer is overwritten before use. -/
structure Expanded (σ : Type u) (L : Type w) [BEq σ] [Hashable σ] where
  l : Layout σ
  domain : List σ
  prior : StreettAuxF σ
  cs : CompiledSpec σ L
  committed : Nat
  key : σ
  incoming : Std.HashSet Nat
  out : Expansion σ
  pass : W
  edges : W
  labels : W
  capacity : W
  oldEdges : W := 0

namespace Expanded

variable (b : Expanded σ L)

def frame := endAt b.l.dfs b.prior.dstack.size 80
def slot := endAt b.l.live b.prior.live.size 24
def size := BitVec.ofNat 64 b.out.val.1.size

def parent : Frame σ Nat :=
  ⟨{ state := b.key, pos := b.prior.live.size, acc := marksToBitmask b.incoming,
     succ := b.out.val.1, succMarks := b.out.val.2.1, succOpts := b.out.val.2.2, idx := 0 },
   b.out.property⟩

def row : Row := ⟨b.frame, b.pass, b.slot, b.size, b.capacity, b.edges, b.labels, 0, b.oldEdges⟩

variable [LawfulBEq σ] [LawfulHashable σ]

def pushed := (streettPushF b.prior b.key b.incoming).1

/-- Assembly retains every expansion immediately. Lean records the same
successors and option values on POP. The status table and both stacks
are unaffected by when the new row is recorded. -/
def retained : StreettAuxF σ :=
  { b.pushed with
    liveSuccs := b.prior.liveSuccs.push b.out.val.1,
    liveOpts := b.prior.liveOpts.push b.out.val.2.2 }

structure Valid : Prop where
  succs : b.prior.liveSuccs.size = b.prior.live.size
  opts : b.prior.liveOpts.size = b.prior.live.size
  size : b.out.val.1.size < 2 ^ 60
  cap : b.capacity.toNat < 2 ^ 63
  handle : b.l.retained b.key b.out.val.1 b.out.val.2.2 b.edges

def marks := b.out.val.2.1.toList.map (fun x => BitVec.ofNat 64 (marksToBitmask x))

def data : Mem 64 → Prop :=
  Scan.packed b.l.ptr b.edges (Scan.pairs b.out.val.1 b.out.val.2.2 0) ⋆
    wordsAt b.labels b.marks

def held (R : Mem 64 → Prop) : Mem 64 → Prop :=
  statusAt b.l.ptr (status b.pushed.liveIndex b.pushed.dead) b.domain ⋆
    (dfsAt b.l.dfs b.pushed.dstack.toList ⋆
    (liveAt b.l b.l.live (rows b.prior) ⋆ (wordAt b.slot (b.l.ptr b.key) ⋆
    (wordAt (b.frame+16) 0 ⋆ (wordAt (b.frame+64) (.ofNat 64 b.prior.live.size) ⋆
    (wordAt (b.pass+104) (.ofNat 64 (fullAccMask b.cs.numMarks)) ⋆ (b.data ⋆ R)))))))

def before (R : Mem 64 → Prop) :=
  b.row.before ⋆ (if b.capacity < b.size then R else b.held R)

def heads : Mem 64 → Prop :=
  wordAt (b.pass+72) (b.edges + (b.size <<< 4)) ⋆
  (wordAt (b.pass+80) (b.labels + (b.size <<< 3)) ⋆ wordAt (b.pass+88) (b.capacity - b.size))

def current : Mem 64 → Prop :=
  wordAt (b.frame+16) 0 ⋆ (wordAt (b.frame+24) b.size ⋆
    (wordAt (b.frame+32) b.edges ⋆ (wordAt (b.frame+40) b.labels ⋆
    (wordAt (b.frame+48) b.slot ⋆ (wordAt (b.frame+64) (.ofNat 64 b.prior.live.size) ⋆
    wordAt (b.pass+104) (.ofNat 64 (fullAccMask b.cs.numMarks)))))))

def dispatch (R : Mem 64 → Prop) :=
  stackAt b.l b.domain b.retained ⋆ (b.heads ⋆ (b.current ⋆ (b.data ⋆ R)))

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem short (v : b.Valid) : b.row.size.toNat < 2 ^ 63 := by
  have := v.size
  simp only [row, size, BitVec.toNat_ofNat]
  omega

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem append (v : b.Valid) :
    rows b.retained = rows b.prior ++ [(b.key, b.out.val.1, b.out.val.2.2)] := by
  simp only [rows, retained, Expanded.pushed, streettPushF, Array.toList_push]
  rw [List.zip_append (by simp [v.succs, v.opts])]
  rw [List.zip_append (by simp [v.succs, v.opts])]
  rfl

set_option maxHeartbeats 1500000 in
omit [LawfulBEq σ] [LawfulHashable σ] in
/-- The stores of pass_retain are exactly those needed to turn the
fresh slot into the last materialized row, with the allocator advanced. -/
theorem materialize (v : b.Valid) (R : Mem 64 → Prop) {m : Mem 64}
    (mem : (b.row.after ⋆ b.held R) m) : b.dispatch R m := by
  have len : (rows b.prior).length = b.prior.live.size := by simp [rows, v.succs, v.opts]
  let rest := liveAt b.l b.l.live (rows b.prior) ⋆
    (dfsAt b.l.dfs b.pushed.dstack.toList ⋆
    (statusAt b.l.ptr (status b.pushed.liveIndex b.pushed.dead) b.domain ⋆
    (b.heads ⋆ (b.current ⋆ (b.data ⋆ R)))))
  have slot : (liveSlot b.slot (b.l.ptr b.key) b.edges b.size ⋆ rest) m := by
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P m) ?_) mem
    simp only [row, Row.after, Row.fields, held, rest, liveSlot, heads, current, sep_emp]
    ac_rfl
  have ready : (rowAt b.l b.slot b.key b.out.val.1 b.out.val.2.2 ⋆ rest) m :=
    sep_mono (fun _ x => ⟨b.edges, v.handle, x⟩) (fun _ x => x) slot
  rw [dispatch, stackAt, b.append v, live_push, len]
  refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P m) ?_) ready
  simp only [rest, retained, Expanded.slot]
  ac_rfl

end Expanded

/-- The nonempty case needs space for a possible child. Whether it
will fit is decided by the actual frame and live bounds in memory. -/
structure First (σ : Type u) (L : Type w) [BEq σ] [Hashable σ] extends Expanded σ L where
  nonempty : 0 < out.val.1.size
  reserve : Fields
  spare : Spare

namespace First

open Expanded
variable (b : First σ L)

def fields : Fields :=
  { b.reserve with
    next := endAt b.l.live b.retained.live.size 24
    liveSize := .ofNat 64 b.retained.live.size
    edges := b.edges + (b.size <<< 4)
    marks := b.labels + (b.size <<< 3)
    capacity := b.capacity - b.size }

/-- No root array is accessed on the child path. The current root
cursor and remaining root array stay in the caller's region. -/
def arena : Start σ :=
  ⟨b.l, b.domain, b.retained, [], b.pass, 0,
    endAt b.l.dfs b.retained.dstack.size 80, b.fields, b.spare⟩

def child : Child σ L :=
  ⟨b.arena, b.cs, b.committed, b.parent, b.nonempty, b.prior.live.size, 0, b.edges, b.labels⟩

structure Valid : Prop where
  expanded : b.toExpanded.Valid
  nd : b.domain.Nodup
  inside : b.child.target ∈ b.domain
  fresh : liveStatusOfP b.pushed.liveIndex b.pushed.dead b.child.target = .unknown
  small : b.prior.live.size + 2 < 2 ^ 63
  bound : ∀ (q : σ) (j : Nat), b.pushed.liveIndex[q]? = some j → j + 1 < 2^63
  numMarks : b.cs.numMarks < 64
  labels : marksToBitmask b.child.marks < 2 ^ 64

theorem valid (v : b.Valid) : b.child.Valid := by
  have small := v.small
  have arenaValid : b.arena.Valid := by
    refine ⟨v.nd, by simp [arena], by simp [arena], v.bound, ?_, ?_, ?_, rfl, rfl, rfl⟩
    all_goals simp [arena, retained, Expanded.pushed, streettPushF, v.expanded.succs, v.expanded.opts]
    omega
  refine ⟨arenaValid, v.inside, v.fresh, ?_, v.expanded.size, ?_, ?_, by change 0 < 2 ^ 64; decide, v.numMarks, v.labels⟩
  · simp [child, arena, retained, Expanded.pushed, streettPushF]
  all_goals change b.prior.live.size < 2^64; omega

theorem addr : b.child.addr = b.frame := by
  simp [child, Child.addr, arena, retained, Expanded.pushed, streettPushF, frame]

def untouched : Mem 64 → Prop :=
  let f := b.arena.frame
  let t := b.fields
  Start.flags b.pass t ⋆
    (if b.arena.room then
       cells [(b.pass+64, t.liveSize), (b.pass+152, t.explored),
         (f+16, t.cursor), (f+24, t.size), (f+32, t.row), (f+40, t.labels),
         (f+48, t.slot), (f+56, t.incoming), (f+64, t.pos), (f+72, t.free)] ⋆
          b.spare.atSlots t.next f
     else emp)

def left : Mem 64 → Prop := if b.arena.room then emp else b.heads

def tail : Mem 64 → Prop :=
  wordAt (b.frame+48) b.slot ⋆
    (wordAt (b.edges+8) (.ofNat 64 (b.out.val.2.2[0]?.getD 0)) ⋆
    (Scan.packed b.l.ptr (b.edges+16) (Scan.pairs b.out.val.1 b.out.val.2.2 1) ⋆
      wordsAt (b.labels+8) b.marks.tail))

def before (R : Mem 64 → Prop) := b.toExpanded.before (b.untouched ⋆ R)

def result := if b.capacity < b.size then (4 : W) else b.child.result

def top := if b.capacity < b.size then b.frame else b.arena.frame

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

def after (R : Mem 64 → Prop) := if b.capacity < b.size then b.before R
  else b.child.after (b.tail ⋆ (b.left ⋆ R))

omit [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ] in
private theorem allocate : b.heads ⋆ b.untouched = b.arena.spareAt ⋆ b.left := by
  by_cases room : b.arena.room
  · simp only [untouched, Start.spareAt, left, ite_eq_left room]
    simp only [arena, Start.flags, fieldsAt,
      cells, fields, heads, sep_emp]
    ac_rfl
  · simp only [untouched, Start.spareAt, left, ite_eq_right room, sep_emp]
    rw [sep_comm]
    rfl

omit [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ] in
private theorem firstLabel : b.marks = b.child.bits :: b.marks.tail := by
  have len : 0 < b.out.val.2.1.size := by rw [b.out.property]; exact b.nonempty
  have ne : b.marks ≠ [] := List.ne_nil_of_length_pos (by simp [marks, len])
  refine (List.cons_head_tail ne).symm.trans ?_
  congr 1
  simp [List.head_eq_getElem, marks, child, Child.bits, Child.marks, parent]

private theorem first : b.current ⋆ b.data =
    b.child.parentAt b.child.input.idx ⋆ b.tail := by
  rw [data, b.firstLabel, wordsAt, Scan.pairs, dite_eq_left b.nonempty, Scan.packed]
  simp only [current, Child.parentAt, Child.input, Dispatch.input, tail, b.addr]
  simp only [child, Child.target, parent, arena, Expanded.size, show BitVec.ofNat 64 0 = 0 by rfl]
  rw [show b.frame + 16 + 8 = b.frame + 24 by rw [BitVec.add_assoc]; rfl]
  ac_rfl

theorem ready (R : Mem 64 → Prop) :
    b.dispatch (b.untouched ⋆ R) = b.child.before (b.tail ⋆ (b.left ⋆ R)) := by
  rw [dispatch, ← sep_assoc b.current, b.first]
  rw [sep_comm_l b.heads, ← sep_assoc b.heads, b.allocate]
  unfold Child.before Start.request
  simp only [child, arena]
  ac_rfl

end First
end GenericLasso.Interned.Boundary
