module

public import PendingSlice
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Prune.PendingJob
open GenericLace.Native Lasso Stack Loop Std.ExtHashMap

set_option maxHeartbeats 1500000

variable {σ : Type u} [BEq σ] [Hashable σ] (j : PendingJob σ) {R : Region} {m : Mem 64}

structure Reads (m : Mem 64) : Prop where
  top : Cell (j.pass+32) j.frame m
  count : Cell (j.pass+64) (.ofNat 64 j.live.size) m
  pos : Cell (j.frame+64) (.ofNat 64 j.lo) m
  limit : Cell (j.pass+232) (.ofNat 64 j.b.maxSlice) m
  batch : Cell (j.pass+192) j.fresh m
  batchEnd : Cell (j.pass+200) j.b.batchEnd m
  saved : Cell (j.pass+208) j.b.dst m
  savedEnd : Cell (j.pass+216) j.b.dstEnd m
  slot : Cell (j.frame+48) j.slot m
  buckets : Cell (j.pass+224) j.b.bucket m

theorem read (h : j.start R m) : j.Reads m := by
  simp only [start,preserved,fields,PendingSpace.pointers,sep_assoc] at h
  constructor
  · rw [sep_comm_l] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+64) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.frame+64) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+232) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+192) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+200) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+208) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+216) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.frame+48) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+224) _)] at h
    exact ⟨_,h⟩

private theorem update {p old : W} (x : W) (h : (wordAt p old ⋆ R) m) :
    (wordAt p x ⋆ R) (write m p x) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ _

private theorem reorder {P Q : Region} (h : P m) (eq : P = Q) : Q m := eq ▸ h

theorem prepare (h : j.captured R m) :
    let a := write m (j.pass+208) j.stop
    let b := write a (j.pass+192) (j.fresh+40)
    Cell (j.pass+192) j.fresh m ∧ Cell (j.fresh+32) j.stop m ∧
    Cell (j.pass+208) j.b.dst m ∧ Cell (j.pass+192) j.fresh a ∧
    Cell (j.pass+176) j.tail b ∧ Cell (j.pass+136) j.committed b ∧
    Cell (j.pass+160) j.mask b ∧ j.prepared R b := by
  simp only [captured,portion,Capture.input,Capture.area,preserved,fields,
    PendingSpace.pointers,sep_assoc] at h
  refine ⟨?_,?_,?_⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+192) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (j.fresh+32) _)] at h
    exact ⟨_,h⟩
  repeat rw [sep_comm_l _ (wordAt (j.pass+208) _)] at h
  have a := update j.stop h
  repeat rw [sep_comm_l _ (wordAt (j.pass+192) _)] at a
  have b := update (j.fresh+40) a
  refine ⟨⟨_,h⟩,⟨_,a⟩,?_,?_,?_,?_⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+176) _)] at b
    exact ⟨_,b⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+136) _)] at b
    exact ⟨_,b⟩
  · repeat rw [sep_comm_l _ (wordAt (j.pass+160) _)] at b
    exact ⟨_,b⟩
  · apply reorder b
    simp only [prepared,kept,portion,Capture.input,Capture.area,fields,PendingSpace.pointers]
    ac_rfl

theorem publish (h : j.offered j.tail R m) :
    Cell (j.pass+176) j.tail m ∧ j.finish R (write m (j.pass+176) j.last) := by
  simp only [offered,kept,PendingSpace.pointers,sep_assoc] at h
  repeat rw [sep_comm_l _ (wordAt (j.pass+176) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  apply reorder (update j.last h)
  simp only [finish,offered,kept,PendingSpace.pointers]
  ac_rfl

end GenericLasso.Interned.Prune.PendingJob
