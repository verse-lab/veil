module

public import Slices
public import RecordedInv
public import Merge
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Lasso Lasso.InternNat Stack Std.ExtHashMap

/-- The parent remains at the same address during a non-root pop.
The child occupies the next 80 bytes until its frame is reused. -/
structure Parent (σ : Type u) where
  frame : W
  pass : W
  edges : W
  labels : W
  live : W
  childCapacity : W
  ptr : σ → W
  keys : List σ
  bits : List W

namespace Parent

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (p : Parent σ)

def atRow (a : StreettAuxF σ) (f : Frame σ Nat) :=
  Slices.offset a.liveSuccs a.liveOpts f.val.pos

def edgeBase (a : StreettAuxF σ) (f : Frame σ Nat) :=
  endAt p.edges (atRow a f) 16

def markBase (a : StreettAuxF σ) (f : Frame σ Nat) :=
  endAt p.labels (atRow a f) 8

/-- The restored parent's cursor need not be zero. It already points
past the edge on which the completed child was discovered. -/
def ready (a : StreettAuxF σ) (parent : Frame σ Nat) (n : Nat) (low mask : W)
    (R : Mem 64 → Prop) :=
  (Slices.frameAt p.frame p.pass (p.edgeBase a parent) (p.markBase a parent)
      (.ofNat 64 parent.val.succ.size) (.ofNat 64 parent.val.pos) (.ofNat 64 (fullAccMask n))
      (.ofNat 64 parent.val.idx) low mask ⋆
    (Slices.memory p.ptr p.edges p.labels a.liveSuccs a.liveOpts p.bits ⋆
      statusAt p.ptr (status a.liveIndex a.dead) p.keys)) ⋆
    (wordAt (p.pass+96) (.ofNat 64 (1 <<< n)) ⋆ R)

/-- The reusable DFS frame retains all ten words, including the saved
cursors. The corresponding live slot is still part of the active SCC. -/
def childAt (a : StreettAuxF σ) (child : Frame σ Nat) (low mask : Nat) :=
  let f := p.frame + 80
  dfsSlot f (.ofNat 64 low) (.ofNat 64 mask) ⋆
    (wordAt (f+16) (.ofNat 64 child.val.idx) ⋆ (wordAt (f+24) (.ofNat 64 child.val.succ.size) ⋆
    (wordAt (f+32) (p.edgeBase a child) ⋆ (wordAt (f+40) (p.markBase a child) ⋆
    (wordAt (f+48) (endAt p.live child.val.pos 24) ⋆ (wordAt (f+56) (.ofNat 64 child.val.acc) ⋆
    (wordAt (f+64) (.ofNat 64 child.val.pos) ⋆ wordAt (f+72) p.childCapacity)))))))

def memory (a : StreettAuxF σ) (parent child : Frame σ Nat) (n childLow childMask : Nat)
    (low mask : W) (R : Mem 64 → Prop) :=
  p.ready a parent n low mask (p.childAt a child childLow childMask ⋆ R)

def pop (a : StreettAuxF σ) (child : Frame σ Nat) (low mask : W) : StreettAuxF σ :=
  { Recorded.row a child.val with dstack := a.dstack.pop.pop.push (low.toNat, mask.toNat) }

private theorem commit (a : StreettAuxF σ) (child : Frame σ Nat) (rest : List (Frame σ Nat))
    (earlier : ∀ f ∈ rest, f.val.pos < child.val.pos) (ds : Array (Nat × Nat)) :
    Recorded.materialize {Recorded.row a child.val with dstack := ds} rest =
      { Recorded.materialize a (child :: rest) with dstack := ds } := by
  induction rest with
  | nil => rfl
  | cons f rest ih =>
    have ne := Nat.ne_of_lt (earlier f List.mem_cons_self)
    rw [Recorded.materialize, ih (fun g hg => earlier g (List.mem_cons_of_mem _ hg))]
    simp only [Recorded.materialize, Recorded.row,
      Array.setIfInBounds_comm f.val.succ child.val.succ ne,
      Array.setIfInBounds_comm f.val.succOpts child.val.succOpts ne]

/-- Committing the row changes its logical owner but no physical row
or status word. The parent can therefore immediately redispatch. -/
theorem reuse (a : StreettAuxF σ) (child parent : Frame σ Nat) (rest : List (Frame σ Nat))
    (earlier : ∀ f ∈ parent :: rest, f.val.pos < child.val.pos)
    (n childLow childMask : Nat) (low mask : W) (R : Mem 64 → Prop) :
    p.memory (Recorded.materialize (pop a child low mask) (parent :: rest))
        parent child n childLow childMask low mask R =
      p.memory (Recorded.materialize a (child :: parent :: rest))
        parent child n childLow childMask low mask R := by
  rw [pop, commit _ _ _ earlier]
  rfl

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

set_option maxHeartbeats 1500000 in
theorem expose (cs : CompiledSpec σ L) (cr : Nat) (a resident : StreettAuxF σ)
    (child parent : Frame σ Nat) (childLow childMask : Nat)
    (done : child.val.idx = child.val.succ.size) (R : Mem 64 → Prop) :
    let i := Dispatch.input cs cr a child childLow childMask (p.frame+80+16)
      (p.edgeBase resident child) 0
    ∃ F, ∀ low mask,
      p.memory resident parent child cs.numMarks childLow childMask low mask R =
        i.memory i.idx ⋆ (i.header (p.frame+80) p.pass (p.markBase resident child) 0 ⋆
          (wordAt (p.frame+80+56) (.ofNat 64 child.val.acc) ⋆
            (Merge.frameAt p.frame p.pass low mask (.ofNat 64 (1 <<< cs.numMarks)) ⋆ F))) := by
  intro i
  have endCursor : i.idx = i.size := congrArg (BitVec.ofNat 64) done
  refine ⟨wordAt (p.frame+16) (.ofNat 64 parent.val.idx) ⋆
    (wordAt (p.frame+24) (.ofNat 64 parent.val.succ.size) ⋆
    (wordAt (p.frame+32) (p.edgeBase resident parent) ⋆
    (wordAt (p.frame+40) (p.markBase resident parent) ⋆
    (wordAt (p.frame+64) (.ofNat 64 parent.val.pos) ⋆
    (wordAt (p.frame+80+48) (endAt p.live child.val.pos 24) ⋆
    (wordAt (p.frame+80+72) p.childCapacity ⋆
    (Slices.memory p.ptr p.edges p.labels resident.liveSuccs resident.liveOpts p.bits ⋆
    (statusAt p.ptr (status resident.liveIndex resident.dead) p.keys ⋆ R)))))))), ?_⟩
  intro low mask
  simp only [Dispatch.Input.memory, Dispatch.Input.header, ite_eq_left endCursor, sep_emp]
  have combine (f pass l k bit : W) : Merge.frameAt f pass l k bit =
      wordAt f l ⋆ wordAt (f+8) k ⋆ wordAt (pass+96) bit := rfl
  simp only [i, Dispatch.input, memory, ready, Slices.frameAt, childAt, dfsSlot, combine]
  rw [show p.frame + 80 + 16 + 8 = p.frame + 80 + 24 by rw [BitVec.add_assoc (p.frame+80)]; rfl]
  ac_rfl

end Parent
end GenericLasso.Interned.Boundary
