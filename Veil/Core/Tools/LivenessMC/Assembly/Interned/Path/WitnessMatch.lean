module

public import WitnessBuilder
import all Lasso.SCC.WitnessExtraction
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ]

def Request.mask : Request σ → MarkSet
  | .seek _ need => need
  | _ => ∅

namespace Network
variable [LawfulBEq σ] [LawfulHashable σ] (d : Network σ) (req : Request σ)

def selected (v : σ) (src addr : W) (frame : Region) : Prop :=
  match req with
  | .first => src = d.ptr v ∧ ∃ b, (d.g.succs v).toList.head? = some b ∧
        ∃ R, frame = wordAt addr (d.ptr b) ⋆ R
  | .seek _ need => ∃ b, d.g.pick need v = some b ∧ addr ≠ 0 ∧
        ∃ R, frame = (edgeAt d.g d.ptr v b addr).atMem ⋆ R
  | _ => True

def test (v : σ) (p : W) := probe (d.g.labels v) req.mask (d.g.succs v).toList p
    (if req.phase = 1 then 0 else d.ptr v) 0

def fromRow := req.phase = 1 ∨ req.phase = 2

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem rowMask (which : fromRow req) {x : Control} (ready : req.ready d.g d.ptr x) :
    x.low = lo req.mask ∧ x.high = hi req.mask := by
  cases req <;> first | exact ready.2 | simp [fromRow,Request.phase] at which

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem test_row (which : fromRow req) (valid : req.valid d.g)
    (v : σ) (known : v ∈ d.g.scc) (p : W)
    (nz : ∀ i < (d.g.succs v).toList.length, endAt p i 24 ≠ 0)
    (frame : Region) (held : ∃ T, frame = row d.ptr (d.g.labels v) p (d.g.succs v).toList ⋆ T) :
    let r := d.test req v p
    (BitVec.ofNat 64 r.2 ≠ 0 ↔ req.target d.g v) ∧
    (req.target d.g v → d.selected req v (d.ptr v) r.1 frame) := by
  obtain ⟨T,eq⟩ := held
  cases req with
  | first =>
    have work := d.g.any_probe v (d.degree v known) p
    refine ⟨work.1,?_⟩
    intro hit
    change (d.g.succs v).toList.head?.isSome at hit
    obtain ⟨b,head⟩ := Option.isSome_iff_exists.mp hit
    have same : (d.test .first v p).1 = p := work.2
    refine ⟨rfl,b,head,?_⟩
    rw [same,eq]
    cases h : (d.g.succs v).toList with
    | nil => simp [h] at head
    | cons a xs =>
      simp [h] at head
      subst a
      rw [row,sep_assoc]
      exact ⟨_,rfl⟩
  | seek cur need =>
    have work := d.g.marked_probe d.ptr v need valid.2 (d.filtered v known)
      (d.nonzero v known) (d.degree v known) p
    refine ⟨work.1,?_⟩
    intro hit
    obtain ⟨b,choice⟩ := Option.isSome_iff_exists.mp (show (d.g.pick need v).isSome from hit)
    obtain ⟨U,edge⟩ := work.2 b choice
    refine ⟨b,choice,?_,U ⋆ T,?_⟩
    · let xs := (d.g.succs v).toList
      let k := suffix (d.g.labels v) need xs
      have index : xs[xs.length-k]? = some b :=
        (Path.pick d.g.succs d.g.labels d.g.scc need v valid.2 (d.filtered v known)).trans choice
      have small : xs.length-k < xs.length := (List.getElem?_eq_some_iff.mp index).choose
      change (probe (d.g.labels v) need xs p (d.ptr v) 0).1 ≠ 0
      rw [probe,ite_eq_left rfl,ite_eq_right (d.nonzero v known)]
      exact nz _ small
    · rw [eq,edge,sep_assoc]
      rfl
  | link | close => simp [fromRow,Request.phase] at which

end Network

end GenericLasso.Interned.Path.Stitch
