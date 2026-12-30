module

public import PassEdgeMemory
import all Kraken.Separation

/-! Freeing a component returns precisely its former live slots,
successor and label slices to the unused storage. No clearing of the
released words or assumption about their values is needed. -/
@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Scan Std.ExtHashMap

set_option maxHeartbeats 6000000

private theorem reclaim {α : Type u} {β : Type}
    (used : W → List α → Region) (spare : β → W → Region) (stride : W)
    (nil : ∀ p, used p [] = emp)
    (cell : ∀ p x xs m, used p (x::xs) m → ∃ v, (spare v p ⋆ used (p+stride) xs) m)
    (xs : List α) (p : W) (n : Nat) (m : Mem 64)
    (pre : (used p xs ⋆ reserve spare stride (endAt p xs.length stride) n) m) :
    reserve spare stride p (xs.length+n) m := by
  induction xs generalizing p m with
  | nil => simpa [nil,endAt,emp_sep] using pre
  | cons x xs ih =>
    rw [List.length_cons,endAt_succ] at pre
    obtain ⟨z,w,j,d,mem,rest⟩ := pre
    obtain ⟨v,hv⟩ := cell p x xs z mem
    have split : ((spare v p ⋆ used (p+stride) xs) ⋆
        reserve spare stride (endAt (p+stride) xs.length stride) n) m := ⟨z,w,j,d,hv,rest⟩
    rw [sep_assoc] at split
    rw [List.length_cons,Nat.succ_add]
    exact reserve_pop _ _ _ _ v _ (sep_mono (fun _ a => a) (ih (p+stride)) split)

private theorem shrink {α : Type u} {β : Type}
    (used : W → List α → Region) (spare : β → W → Region) (stride : W)
    (nil : ∀ p, used p [] = emp)
    (cell : ∀ p x xs m, used p (x::xs) m → ∃ v, (spare v p ⋆ used (p+stride) xs) m)
    (xs : List α) (p : W) (i j n : Nat) (size : i+xs.length = j) (bound : j ≤ n)
    (m : Mem 64) (pre : (used (endAt p i stride) xs ⋆
      reserve spare stride (endAt p j stride) (n-j)) m) :
    reserve spare stride (endAt p i stride) (n-i) m := by
  rw [show n-i = xs.length + (n-j) by omega]
  apply reclaim used spare stride nil cell xs
  simp only [←size,endAt,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc] at pre ⊢
  exact pre

namespace Arena
variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)

theorem reclaim_live (xs : List (σ × Array σ × Array Nat))
    (i j : Nat) (size : i+xs.length = j) (bound : j ≤ c.count)
    (m : Mem 64) (pre : (liveAt c.l (c.slot i) xs ⋆ c.spareSlots j) m) :
    c.spareSlots i m := by
  refine shrink (liveAt c.l) SpareLive.atMem 24 (by intro; rfl) ?_
    xs c.live i j c.count size bound m pre
  rintro p ⟨q,ss,os⟩ ys m ⟨z,w,j,d,⟨e,_,h⟩,rest⟩
  exact ⟨⟨c.ptr q,e,.ofNat 64 ss.size⟩,z,w,j,d,h,rest⟩

theorem reclaim_rows (xs : List (σ × Nat)) (ys : List W)
    (i j : Nat) (nx : i+xs.length = j) (ny : i+ys.length = j) (bound : j ≤ c.capacity)
    (m : Mem 64) (pre :
      ((packed c.ptr (c.edge i) xs ⋆ wordsAt (c.label i) ys) ⋆ c.spareRows j) m) :
    c.spareRows i m := by
  rw [spareRows,sep_assoc,sep_comm_l _ (idleEdges _ _),←sep_assoc] at pre
  refine sep_mono ?_ ?_ pre
  · intro m mem
    refine shrink (packed c.ptr) (fun (x : W × W) p => wordAt p x.1 ⋆ wordAt (p+8) x.2)
      16 (by intro; rfl) ?_ xs c.edges i j c.capacity nx bound m mem
    rintro p ⟨q,b⟩ zs mem block
    rw [packed,←sep_assoc] at block
    exact ⟨⟨c.ptr q,.ofNat 64 b⟩,block⟩
  · intro m mem
    refine shrink wordsAt (fun (x : W) p => wordAt p x) 8 (by intro; rfl) ?_
      ys c.labels i j c.capacity ny bound m mem
    intro p x zs mem block
    exact ⟨x,block⟩

theorem reclaim_bounds (xs : List (σ × Array σ × Array Nat))
    (es : List (σ × Nat)) (labels : List W) (x : SpareFrame)
    (depth i j n k : Nat) (len : i+xs.length = j) (ne : n+es.length = k)
    (nl : n+labels.length = k) (frameFit : depth < c.count)
    (slotFit : j ≤ c.count) (edgeFit : k ≤ c.capacity)
    (m : Mem 64) (pre :
      ((x.atMem (c.frame depth) ⋆ (liveAt c.l (c.slot i) xs ⋆
        (packed c.ptr (c.edge n) es ⋆ wordsAt (c.label n) labels))) ⋆
        c.bounds (depth+1) j k) m) :
    c.bounds depth i n m := by
  unfold bounds at pre
  rw [sep_assoc,sep_comm_l _ (c.spareFrames _),←sep_assoc,
    sep_assoc (liveAt _ _ _),sep_comm_l _ (c.spareSlots _),
    ←sep_assoc (liveAt _ _ _)] at pre
  refine sep_mono ?_ (fun _ => sep_mono (c.reclaim_live xs i j len slotFit)
    (c.reclaim_rows es labels n k ne nl edgeFit)) pre
  intro m mem
  rw [spareFrames,show c.count-depth = c.count-(depth+1)+1 by omega]
  rw [spareFrames,c.frame_next] at mem
  exact reserve_pop _ _ _ _ x _ mem

end Arena
end GenericLasso.Interned.Loop
