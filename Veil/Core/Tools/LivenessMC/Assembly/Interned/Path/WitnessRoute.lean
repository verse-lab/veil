module

public import WitnessMatch
import all Lasso.SCC.WitnessExtraction
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

namespace Network

variable (d : Network σ)

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem initial (n : Nat) (fit : n ≤ 128) :
    let req := d.g.beginAt n
    let x := init (d.ptr d.g.anchor) d.base n
    req.valid d.g ∧ req.count ≤ n+3 ∧ cost req ≤ n+2 ∧
    (x.step .init).2.word = req.phase ∧ req.ready d.g d.ptr (x.step .init).1 := by
  intro req x
  have bound : (required n).size ≤ n := by
    simpa [required] using (Std.HashSet.size_ofList_le (l := List.range n))
  dsimp only [req,x,init,Control.step,Graph.beginAt]
  simp only [empty_iff _ (required_fits fit),initial_empty]
  by_cases zero : n = 0
  · subst n
    simp only [ite_true,Request.valid,Request.count,cost,Request.phase,Phase.word]
    refine ⟨d.inside,by decide,by decide,trivial,rfl,?_,?_⟩
    all_goals
      apply BitVec.eq_of_getLsbD_eq;intro i lt
      apply Bool.eq_iff_iff.mpr
      simp [lo,hi,BitVec.getLsbD_ofNat,Nat.testBit_shiftRight,testBit_marksToBitmask,mem_required]
  simp only [ite_eq_right zero,Request.valid,Request.count,cost,Request.phase,Phase.word]
  exact ⟨⟨d.inside,required_fits fit⟩,by omega,by omega,trivial,rfl,rfl,rfl⟩

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem nextReady (x : Control) (cur v y : σ) (need : MarkSet)
    (ready : (Request.seek cur need).ready d.g d.ptr x)
    (fit : Fits need) (choice : d.g.pick need v = some y)
    (p top : W) (nz : p ≠ 0) :
    let req := Graph.next y (remove need (d.g.labels v y))
    let out := x.step (.marked top (edgeAt d.g d.ptr v y p) nz)
    req.valid d.g ∧ req.count ≤ need.size ∧
    out.2.word = req.phase ∧ req.ready d.g d.ptr out.1 := by
  obtain ⟨_,inside,proof⟩ := pickMarkedNext_sound _ _ _ _ _ _ choice
  have mem := Std.HashSet.mem_iff_contains.mpr inside
  have dec : (remove need (d.g.labels v y)).size < need.size :=
    size_filter_not_contains_lt _ _ proof
  obtain ⟨_,l,h⟩ := ready
  simp only [Graph.next,Control.step,Control.take,edgeAt,l,h,clear_low,clear_high,
    empty_iff _ (fit.remove _)]
  split
  · exact ⟨⟨mem,d.inside⟩,show 1 ≤ need.size by omega,rfl,rfl,_,rfl,rfl⟩
  · exact ⟨⟨mem,fit.remove _⟩,dec,rfl,rfl,rfl,rfl⟩

end Network

omit [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ] in
theorem retainOutput (xs : List σ) (ptr : σ → W) (slots : List W) :
    ∃ extra, xs.map ptr ++ slots = xs.dropLast.map ptr ++ extra := by
  by_cases nil : xs = []
  · subst xs;exact ⟨slots,rfl⟩
  have eq := List.dropLast_concat_getLast nil
  refine ⟨[xs.getLast nil].map ptr ++ slots,?_⟩
  rw [←List.append_assoc,←List.map_append,eq]

end GenericLasso.Interned.Path.Stitch
