module

public import PassInvariant
import all Kraken.Separation

/-! The concrete resources owned by one depth-first pass. Apart from the
status area and the root list, all stores use the two stack cursors and
the two packed buffer cursors. The unused suffixes are arbitrary storage
and the loop returns them to the same arena at a pop. -/
@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Scan Stack Flush Std.ExtHashMap

abbrev Region := Mem 64 → Prop

structure Arena (σ : Type u) (L : Type w) [BEq σ] [Hashable σ] where
  d : Space σ
  cs : CompiledSpec σ L
  committed : Nat
  prior : Nat
  counter : prior + d.keys.length < 2 ^ 64
  pass : W
  spec : W
  live : W
  dfs : W
  edges : W
  labels : W
  ptr : σ → W
  wf : cs.WF
  marks : cs.numMarks < 64
  width : cs.numOptions + cs.numOptMarks ≤ 64
  groups : cs.conjunctStart.size - 1 < 2^64

/-- All ten words of a frame are available for the next PUSH. -/
structure SpareFrame where
  low : W
  mask : W
  cursor : W
  size : W
  row : W
  labels : W
  slot : W
  incoming : W
  pos : W
  free : W

structure SpareLive where
  state : W
  ptr : W
  size : W

def SpareFrame.atMem (x : SpareFrame) (p : W) : Region :=
  dfsSlot p x.low x.mask ⋆
    (wordAt (p+16) x.cursor ⋆ (wordAt (p+24) x.size ⋆
    (wordAt (p+32) x.row ⋆ (wordAt (p+40) x.labels ⋆
    (wordAt (p+48) x.slot ⋆ (wordAt (p+56) x.incoming ⋆
    (wordAt (p+64) x.pos ⋆ wordAt (p+72) x.free)))))))

def SpareLive.atMem (x : SpareLive) (p : W) : Region :=
  liveSlot p x.state x.ptr x.size

def reserve {α : Type} (atMem : α → W → Region) (stride : W) (p : W) : Nat → Region
  | 0 => emp
  | n+1 => (fun m => ∃ x, atMem x p m) ⋆ reserve atMem stride (p + stride) n

theorem reserve_pop {α : Type} (atMem : α → W → Region) (stride p : W) (n : Nat)
    (x : α) (m : Mem 64) (h : (atMem x p ⋆ reserve atMem stride (p+stride) n) m) :
    reserve atMem stride p (n+1) m := by
  rw [reserve]
  exact sep_mono (fun _ a => ⟨x,a⟩) (fun _ a => a) h

theorem reserve_take {α : Type} (atMem : α → W → Region) (stride p : W) (n : Nat)
    (R : Region) (m : Mem 64) (h : (reserve atMem stride p (n+1) ⋆ R) m) :
    ∃ x, (atMem x p ⋆ (reserve atMem stride (p+stride) n ⋆ R)) m := by
  rw [reserve,sep_assoc] at h
  obtain ⟨a,b,c,d,⟨x,e⟩,f⟩ := h
  exact ⟨x,a,b,c,d,e,f⟩

abbrev idleFrames := reserve SpareFrame.atMem 80
abbrev idleLive := reserve SpareLive.atMem 24
abbrev idleLabels := reserve (fun (x : W) p => wordAt p x) 8
abbrev idleEdges := reserve (fun (x : W × W) p => wordAt p x.1 ⋆ wordAt (p+8) x.2) 16

theorem next (p : W) (n : Nat) (stride : W) : endAt p (n+1) stride = endAt p n stride + stride := by
  simp [endAt, BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]

theorem distinct (p : W) {n k : Nat} (stride : W) (positive : 0 < stride.toNat)
    (lt : k < n) (fit : n * stride.toNat < 2^64) : endAt p k stride ≠ endAt p n stride := by
  intro eq
  have h := congrArg (fun w : W => (w-p).toNat) eq
  have val (i : Nat) (le : i ≤ n) : (endAt p i stride - p).toNat = i * stride.toNat := by
    have mul := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right stride.toNat le) fit
    have small : i < 2^64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positive) mul
    rw [endAt,BitVec.add_comm,BitVec.add_sub_cancel, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt mul]
  rw [val _ (Nat.le_of_lt lt),val _ (Nat.le_refl _)] at h
  exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right lt positive)) h

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)

namespace Arena

def l : Layout σ := ⟨c.live,c.dfs,c.ptr,fun _ _ _ _ => True,fun _ => trivial⟩
def count := c.d.limit + 1
def capacity := c.count * c.d.degree
def frame (i : Nat) := endAt c.dfs i 80
def slot (i : Nat) := endAt c.live i 24
def edge (i : Nat) := endAt c.edges i 16
def label (i : Nat) := endAt c.labels i 8
def free (i : Nat) := BitVec.ofNat 64 (c.capacity - i)
def cursors (i : Nat) : Cursors := ⟨c.edge i, c.label i, c.free i⟩

theorem frame_ne {i j : Nat} (lt : i < j) (le : j ≤ c.count) : c.frame i ≠ c.frame j :=
  distinct _ _ (by decide) lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 80 le) c.d.vertices)

theorem slot_ne {i j : Nat} (lt : i < j) (le : j ≤ c.count) : c.slot i ≠ c.slot j := by
  have fit : c.count * 80 < 2^64 := c.d.vertices
  exact distinct _ _ (by decide) lt (by change j * 24 < 2^64; omega)

theorem frame_next (i : Nat) : c.frame (i+1) = c.frame i + 80 := next _ _ _
theorem slot_next (i : Nat) : c.slot (i+1) = c.slot i + 24 := next _ _ _

def spareSlots (height : Nat) := idleLive (c.slot height) (c.count - height)
def spareFrames (depth : Nat) := idleFrames (c.frame depth) (c.count - depth)
def spareRows (n : Nat) :=
  idleEdges (c.edge n) (c.capacity - n) ⋆ idleLabels (c.label n) (c.capacity - n)

def bounds (depth height n : Nat) : Region :=
  c.spareFrames depth ⋆ (c.spareSlots height ⋆ c.spareRows n)

def fixed (old : W) : Region :=
  wordAt (c.pass+24) c.dfs ⋆
    (wordAt (c.pass+96) (.ofNat 64 (1 <<< c.cs.numMarks)) ⋆
    (wordAt (c.pass+104) (.ofNat 64 (fullAccMask c.cs.numMarks)) ⋆
    (Select.inputAt c.pass c.spec (Select.options c.cs 0) (Select.groups c.cs 0)
      (.ofNat 64 c.committed) old ⋆ (wordAt (c.pass+120) (.ofNat 64 c.cs.numOptions) ⋆
    wordAt (c.pass+144) (.ofNat 64 ((1 <<< c.cs.numOptions) - 1))))))

def dynamic (height n explored : Nat) : Region :=
  wordAt (c.pass+40) (c.frame c.count) ⋆ (wordAt (c.pass+48) (c.slot height) ⋆
    (wordAt (c.pass+56) (c.slot c.count) ⋆ (wordAt (c.pass+64) (.ofNat 64 height) ⋆
    (wordAt (c.pass+72) (c.edge n) ⋆ (wordAt (c.pass+80) (c.label n) ⋆
    (wordAt (c.pass+88) (c.free n) ⋆ wordAt (c.pass+152) (.ofNat 64 (c.prior + explored))))))))

/-- The non-lowlink words of the frame directly above `depth` ancestors. -/
def metadata (depth : Nat) (f : Frame σ Nat) (n : Nat) : Region :=
  let p := c.frame depth
  wordAt (p+16) (.ofNat 64 f.val.idx) ⋆ (wordAt (p+24) (.ofNat 64 f.val.succ.size) ⋆
  (wordAt (p+32) (c.edge n) ⋆ (wordAt (p+40) (c.label n) ⋆
  (wordAt (p+48) (c.slot f.val.pos) ⋆ (wordAt (p+56) (.ofNat 64 f.val.acc) ⋆
  (wordAt (p+64) (.ofNat 64 f.val.pos) ⋆ wordAt (p+72) (c.free n)))))))



def ancestors (a : StreettAuxF σ) : Frames σ → Region
  | [] => emp
  | f::fs => c.metadata fs.length f (offset a.liveSuccs a.liveOpts f.val.pos) ⋆ ancestors a fs

def buffers (a : StreettAuxF σ) (bits : List W) :=
  memory c.ptr c.edges c.labels a.liveSuccs a.liveOpts bits

/-- Memory at dispatch, or at the root loop if `fs` is empty.
`b` is the state with the rows of all open frames already materialized. -/
def memoryAt (b : StreettAuxF σ) (fs : Frames σ) (bits : List W) (old : W) (R : Region) : Region :=
  stackAt c.l c.d.keys b ⋆ (c.ancestors b fs ⋆ (c.buffers b bits ⋆
  (c.dynamic b.live.size bits.length (b.live.size + b.dead.size) ⋆
  (c.fixed old ⋆ (c.bounds fs.length b.live.size bits.length ⋆ R)))))

def loop (a : StreettAuxF σ) (fs : Frames σ) (bits : List W) (old : W) (R : Region) :=
  c.memoryAt (Recorded.materialize a fs) fs bits old R

theorem meta_same (a b : StreettAuxF σ) (fs : Frames σ)
    (same : ∀ f ∈ fs, offset a.liveSuccs a.liveOpts f.val.pos =
      offset b.liveSuccs b.liveOpts f.val.pos) : c.ancestors a fs = c.ancestors b fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [ancestors,ancestors,same _ List.mem_cons_self,ih (fun g hg => same g (List.mem_cons_of_mem _ hg))]

end Arena
end GenericLasso.Interned.Loop
