module

public import WitnessCapacity
public import WitnessControl
import all Lasso.SCC.WitnessExtraction

/-! Relation between the physical continuation and the next requested
search on the exact Lean cycle-stitching route. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso Stack

def init (anchor base : W) (n : Nat) : Control :=
  ⟨anchor,lo (required n),hi (required n),base,0,0,base⟩

def Position (base : W) (n : Nat) (x : Control) :=
  x.base = base ∧ x.top = endAt base n 8

theorem Position.advance {base x n} (h : Position base n x) (m : Nat) :
    endAt x.top m 8 = endAt base (n+m) 8 := by rw [h.2,end_add]

theorem discard_tail (base : W) (n : Nat) (pos : n ≠ 0) :
    endAt base n 8 - 8 = endAt base (n-1) 8 := by
  cases n with
  | zero => contradiction
  | succ n => rw [end_next,BitVec.add_sub_cancel,Nat.add_sub_cancel]

theorem exit_miss {base x n} (h : Position base n x) (fit : n < 2 ^ 60) :
    (x.step .miss).2 = .done ∧ Position base (n-1) (x.step .miss).1 := by
  obtain ⟨hb,ht⟩ := h
  by_cases zero : n = 0
  · have eq : x.top = x.base := by simp [ht,hb,zero,endAt]
    rw [Control.step,ite_eq_left eq]
    exact ⟨rfl,hb,by simp [ht,zero]⟩
  have ne : x.top ≠ x.base := by
    intro eq
    have mul : n * (8 : W).toNat < 2^64 := by change n*8 < 2^64;omega
    rw [ht,hb] at eq
    have sub := congrArg (fun w : W => (w-base).toNat) eq
    rw [endAt,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.sub_self,BitVec.toNat_zero,
      BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt mul] at sub
    change n * 8 = 0 at sub
    omega
  rw [Control.step,ite_eq_right ne]
  refine ⟨rfl,hb,?_⟩
  change x.top - 8 = _
  rw [ht,discard_tail _ _ zero]

variable {σ : Type u} [BEq σ] [Hashable σ] (g : Graph σ) (ptr : σ → W)

def Aligned (x : Control × Phase) : Request σ → Prop
  | .first => x.2 = .any ∧ x.1.src = ptr g.anchor
  | .link a b => x.2 = .link ∧ x.1.src = ptr g.anchor ∧ x.1.first = ptr a ∧ x.1.second = ptr b
  | .seek cur need => x.2 = .seek ∧ x.1.src = ptr cur ∧ x.1.low = lo need ∧ x.1.high = hi need
  | .close cur => x.2 = .back ∧ x.1.src = ptr cur

theorem begin_aligned (base : W) (n : Nat) (fit : n ≤ 128) :
    let x := (init (ptr g.anchor) base n).step .init
    Position base 0 x.1 ∧ Aligned g ptr x (g.beginAt n) := by
  simp only [Control.step,init,Position,Graph.beginAt,empty_iff _ (required_fits fit),initial_empty]
  split <;> simp [Aligned,endAt]

def edgeAt (a b : σ) (p : W) : Edge :=
  ⟨p,ptr b,lo (g.labels a b),hi (g.labels a b)⟩

theorem marked_aligned {x : Control × Phase} {cur : σ} {need : MarkSet}
    (aligned : Aligned g ptr x (.seek cur need)) (fit : Fits need)
    (a b : σ) (top p : W) (nz : p ≠ 0) :
    Aligned g ptr (x.1.step (.marked top (edgeAt g ptr a b p) nz))
      (Graph.next b (remove need (g.labels a b))) := by
  obtain ⟨_,_,low,high⟩ := aligned
  simp only [Control.step,Control.take,edgeAt,low,high,clear_low,clear_high,Graph.next,
    empty_iff _ (fit.remove _)]
  split <;> exact by first | exact ⟨rfl,rfl⟩ | exact ⟨rfl,rfl,rfl,rfl⟩

end GenericLasso.Interned.Path.Stitch
