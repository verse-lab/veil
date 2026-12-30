module

public import Trace
public import RootStack
public import PassRoots
import all Kraken.Separation

/-! Working storage for the latched crossing. Dijkstra needs each row
only while its DFS frame is active. The live stack retains the status
pointer for each vertex until that entire component is retired. -/
@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso GenericLace.Native Stack Loop Std.ExtHashMap

structure Search (σ : Type u) where
  d : Space σ
  pass : W
  spec : W
  live : W
  dfs : W
  edges : W
  labels : W
  ptr : σ → W

variable {σ : Type u}

def used : List (Step σ) → Nat
  | [] => 0
  | f::fs => used fs + f.succ.size

namespace Search
variable (c : Search σ)

def count := c.d.limit + 1
def capacity := c.count * c.d.degree
def frame (i : Nat) := endAt c.dfs i 80
def slot (i : Nat) := endAt c.live i 24
def edge (i : Nat) := endAt c.edges i 16
def label (i : Nat) := endAt c.labels i 8
def free (i : Nat) := BitVec.ofNat 64 (c.capacity - i)
def cursor (fs : List (Step σ)) := c.frame (fs.length-1)
def rootArray (base : W) (roots : List σ) := wordsAt base (roots.map c.ptr)
def unread (base : W) (roots : List σ) :=
  Roots.cursor c.pass base (endAt base roots.length 8) (c.rootArray base roots)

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

def row (n : Nat) (targets : Array σ) (marks : Array (Std.HashSet Nat)) :=
  Scan.packed c.ptr (c.edge n) (Scan.pairs targets #[] 0) ⋆
    wordsAt (c.label n) (marks.toList.map (fun x => BitVec.ofNat 64 (marksToBitmask x)))

def fields (n : Nat) (f : Step σ) : SpareFrame :=
  ⟨.ofNat 64 f.pos,0,.ofNat 64 f.idx,.ofNat 64 f.succ.size,
    c.edge n,c.label n,c.slot f.pos,.ofNat 64 f.acc,.ofNat 64 f.pos,c.free n⟩

def stack : List (Step σ) → Region
  | [] => emp
  | f::fs =>
    (c.fields (used fs) f).atMem (c.frame fs.length) ⋆
      (c.row (used fs) f.succ f.succMarks ⋆ stack fs)

def active : List σ → Region
  | [] => emp
  | q::qs => liveSlot (c.slot qs.length) (c.ptr q) 0 0 ⋆ active qs

def fixed (marks : Nat) :=
  wordAt (c.pass+24) c.dfs ⋆
    (wordAt (c.pass+40) (c.frame c.count) ⋆
    (wordAt (c.pass+56) (c.slot c.count) ⋆
    (wordAt (c.pass+96) c.spec ⋆
    (wordAt (c.pass+104) (.ofNat 64 ((1 <<< marks)-1)) ⋆
     wordAt (c.pass+120) (RootStack.top c.spec c.count)))))

def pool (n : Nat) :=
  wordAt (c.pass+72) (c.edge n) ⋆
    (wordAt (c.pass+80) (c.label n) ⋆ wordAt (c.pass+88) (c.free n))

def ticket (q : σ) (p : W) (height n : Nat) (size : W) : Region :=
  wordAt (p+24) size ⋆ (wordAt (p+48) (c.slot height) ⋆
    (liveSlot (c.slot height) (c.ptr q) 0 0 ⋆ c.pool n))

def request (q : σ) (p : W) (height n : Nat) : Region :=
  c.ticket q p height n 0 ⋆ c.spareRows n

def response (q : σ) (p : W) (height n : Nat) (r : Row σ) : Region :=
  c.ticket q p height n (.ofNat 64 r.1.size) ⋆
    (c.row n r.1 r.2.1 ⋆ c.spareRows (n+r.1.size))

variable [BEq σ] [Hashable σ]

def dynamic (a : DijkstraAux σ) :=
  wordAt (c.pass+48) (c.slot a.live.size) ⋆
    (wordAt (c.pass+64) (.ofNat 64 a.live.size) ⋆
    (wordAt (c.pass+112) (RootStack.top c.spec a.roots.size) ⋆
     wordAt (c.pass+152) (.ofNat 64 (a.live.size+a.dead.size))))

def states (a : DijkstraAux σ) :=
  statusAt c.ptr (status a.liveIndex a.dead) c.d.keys

def component (a : DijkstraAux σ) :=
  c.states a ⋆ (c.active a.live.toList.reverse ⋆
    (c.spareSlots a.live.size ⋆ RootStack.heap c.spec a.roots.toList.reverse c.count))

def loop (marks : Nat) (a : DijkstraAux σ) (fs : List (Step σ)) (R : Region) :=
  c.fixed marks ⋆ (c.dynamic a ⋆ (c.pool (used fs) ⋆
    (c.component a ⋆ (c.stack fs ⋆ (c.spareFrames fs.length ⋆ (c.spareRows (used fs) ⋆ R))))))

end Search
end GenericLasso.Interned.Cross
