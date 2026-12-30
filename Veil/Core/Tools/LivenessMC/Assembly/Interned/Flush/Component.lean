module

public import Close
public import Header
public import Input
public import Retained
public import ResumeMemory
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned
open GenericLace.Native Std.ExtHashMap Lasso Stack Flush Boundary

/-- A DFS frame whose successor cursor has reached the end and whose
lowlink is its own position. Both kinds of SCC retirement use these fields. -/
structure Component (σ : Type u) [BEq σ] [Hashable σ] where
  l : Layout σ
  keys : List σ
  a : StreettAuxF σ
  step : DFSStep σ Nat
  sizes : step.succMarks.size = step.succ.size
  pass : W
  frame : W
  current : Cursors
  saved : Cursors
  mask : Nat

namespace Component
set_option maxHeartbeats 1600000
variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Component σ)

/-- Retaining the closing frame's own row is part of streettPopF. -/
def retained : StreettAuxF σ := { c.a with
  liveSuccs := c.a.liveSuccs.setIfInBounds c.step.pos c.step.succ
  liveOpts := c.a.liveOpts.setIfInBounds c.step.pos c.step.succOpts }

def pending : Pending σ :=
  ⟨c.l,c.keys,c.retained,c.step.pos,c.pass,c.frame,c.current,c.saved⟩

def slice := Scan.buffer c.retained.liveSuccs c.retained.liveOpts c.step.pos

def fields (n : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  wordAt c.frame (.ofNat 64 c.step.pos) ⋆
  (wordAt (c.frame+8) (.ofNat 64 c.mask) ⋆
  (wordAt (c.frame+16) (.ofNat 64 c.step.idx) ⋆
  (wordAt (c.frame+24) (.ofNat 64 c.step.succ.size) ⋆
  (wordAt (c.pass+104) (.ofNat 64 (fullAccMask n)) ⋆ R))))

def before (n : Nat) (R : Mem 64 → Prop) := c.pending.before (c.fields n R)

def property (cs : CompiledSpec σ L) (committed : Nat) (spec value : W) :=
  Select.inputAt c.pass spec (Select.options cs 0) (Select.groups cs 0)
    (.ofNat 64 committed) value

def scanData (cs : CompiledSpec σ L) (committed : Nat) (spec value : W) (R : Mem 64 → Prop) :=
  c.property cs committed spec value ⋆
    (Scan.inputsAt c.pass cs.numOptions c.l.ptr c.saved.edges c.slice ⋆ R)

/-- For a witness the live slots are marked dead but retained in place
for reconstruction. The arena cursors are not rewound. -/
def found (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let next := endAt c.l.live c.a.live.size 24
  let stop := endAt c.l.live c.step.pos 24
  let count := BitVec.ofNat 64 c.a.live.size
  let height := BitVec.ofNat 64 c.step.pos
  liveAfter c.l c.keys c.retained c.step.pos ⋆ (limits c.pass c.frame next stop ⋆
    (cursorsAt c.pass c.frame c.l.dfs count height c.current c.saved ⋆ R))

structure Valid (n : Nat) : Prop where
  done : c.step.idx = c.step.succ.size
  top : c.a.dstack.back? = some (c.step.pos, c.mask)
  marks : n < 64
  fits : c.mask < 2^64
  size : c.step.succ.size < 2^60
  pos : c.step.pos < c.a.live.size
  valid : c.pending.Valid

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

def dispatchInput (cs : CompiledSpec σ L) (cr : Nat) :=
  Dispatch.input cs cr c.a ⟨c.step,c.sizes⟩ c.step.pos c.mask (c.frame+16) c.saved.edges 0

/-- Expose the words needed for dispatch without duplicating any of
the cursor or frame fields needed for subsequent retirement. -/
theorem dispatch_memory (cs : CompiledSpec σ L) (cr : Nat) (v : c.Valid cs.numMarks)
    (R : Mem 64 → Prop) :
    let i := c.dispatchInput cs cr
    i.next = i.idx ∧ ∃ rest, c.before cs.numMarks R =
      i.memory i.idx ⋆ (i.header c.frame c.pass c.saved.marks 0 ⋆ rest) := by
  intro i
  have same : i.idx = i.size := congrArg (BitVec.ofNat 64) v.done
  refine ⟨by rw [Dispatch.Input.next, ite_eq_left same], ?_⟩
  let next := endAt c.l.live c.a.live.size 24
  let stop := endAt c.l.live c.step.pos 24
  refine ⟨liveBefore c.l c.keys c.retained ⋆ (limits c.pass c.frame next stop ⋆
    (wordAt (c.pass+64) (.ofNat 64 c.a.live.size) ⋆
    (wordAt (c.pass+72) c.current.edges ⋆ (wordAt (c.pass+80) c.current.marks ⋆
    (copyAt (c.pass+88) (c.frame+72) c.current.capacity c.saved.capacity ⋆
    (wordAt (c.pass+24) c.l.dfs ⋆ R)))))), ?_⟩
  simp only [Dispatch.Input.memory, Dispatch.Input.header, ite_eq_left same, sep_emp]
  have cursor : c.frame + 16 + 8 = c.frame + 24 := by rw [BitVec.add_assoc]; rfl
  simp only [i, dispatchInput, Dispatch.input, cursor, before, Pending.before, pending,
    fields, cursorsAt, copyAt, next, stop, show c.retained.live = c.a.live by rfl,
    sep_assoc]
  ac_rfl

end Component
end GenericLasso.Interned
