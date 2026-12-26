module

public import WitnessSummary
import all Kraken.Separation

/-! The report walk asks for consecutive edge labels in order. A null
closing pointer ends the stem. The loop supplies its first vertex as the
closing pointer, so even a singleton loop requires a real self-edge. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Std.ExtHashMap

inductive Status | invalid | ask | done

def Status.word : Status → W
  | .invalid => 0
  | .ask => 1
  | .done => 2

structure Answer where
  present : Bool
  admitted : Bool
  edge : Summary

def Answer.init : Answer := ⟨true,true,⟨0,~~~(0:W),0⟩⟩

structure Walker where
  cur : Cursor
  tally : Summary

namespace Walker

def atMem (x : Walker) (c : W) : Region :=
  x.cur.atMem c ⋆ x.tally.atMem (c+32)

def advance (x : Walker) (target : W) : Walker :=
  {x with cur := {x.cur with head := x.cur.head + 8,probe := target}}

def next (x : Walker) (dst : W) : Walker × Status :=
  if x.cur.head = x.cur.stop then (x,.done)
  else if x.cur.head+8 = x.cur.stop then
    if x.cur.tail = 0 then (x,.done)
    else (x.advance x.cur.tail,.ask)
  else (x.advance dst,.ask)

def merge (x : Walker) (ans : Answer) : Walker :=
  {x with tally := x.tally.add ans.edge}

def step (x : Walker) (ans : Answer) (dst : W) : Walker × Status :=
  if ans.present && ans.admitted then (x.merge ans).next dst else (x,.invalid)

def Neighbor (x : Walker) (dst : W) (R : Region) : Prop :=
  x.cur.head ≠ x.cur.stop → x.cur.head + 8 ≠ x.cur.stop →
    ∃ T, R = wordAt (x.cur.head+8) dst ⋆ T

theorem merge_init (x : Walker) : x.merge .init = x := by
  have right : x.tally.alive &&& ~~~(0 : W) = x.tally.alive := BitVec.and_allOnes
  simp only [merge,Summary.add,Answer.init,right]
  simp

theorem step_init (x : Walker) (dst : W) : x.step .init dst = x.next dst := by
  rw [step,merge_init]
  rfl

theorem read_next {x : Walker} {c dst : W} {R : Region} {m : Mem 64}
    (mem : (x.atMem c ⋆ R) m) (h : x.Neighbor dst R)
    (open' : x.cur.head ≠ x.cur.stop) (two : x.cur.head+8 ≠ x.cur.stop) :
    Cell (x.cur.head+8) dst m := by
  obtain ⟨T,eq⟩ := h open' two
  rw [eq,sep_comm_l] at mem
  exact ⟨_,mem⟩

end Walker
end GenericLasso.Interned.Path.Validate
