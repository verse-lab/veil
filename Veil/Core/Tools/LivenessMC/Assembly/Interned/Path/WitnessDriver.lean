module

public import WitnessVerdict
public import Boundary
public import Input
import all Input
import all Kraken.Separation

/-! Memory at the report ABI. The first and fifth words are the same
phase and saved-register slots used by the pass wrapper. The remaining
fields describe two pointer ranges, the packed spec and one answer. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Lasso Stack Stitch Std.ExtHashMap

structure Job (σ : Type u) (L : Type w) where
  s : Snapshot σ L
  ptr : σ → W
  stem : List σ
  loop : List σ
  roots : W
  src : W
  dst : W
  spec : W

namespace Job
variable {σ : Type u} {L : Type w} (j : Job σ L)

def stemEnd := endAt j.src j.stem.length 8
def loopEnd := endAt j.dst j.loop.length 8

def arrays := vectors j.ptr j.roots j.src j.dst j.s.starts j.stem j.loop

def specAt : Region :=
  Select.packedAt j.spec (Select.options j.s.cs 0) (Select.groups j.s.cs 0)

def paths (p : W) : Region :=
  wordAt (p+8) j.roots ⋆ (wordAt (p+16) (.ofNat 64 j.s.starts.length) ⋆
    (wordAt (p+24) j.src ⋆ (wordAt (p+40) j.stemEnd ⋆
      (wordAt (p+48) j.dst ⋆ wordAt (p+56) j.loopEnd))))

def masks (p : W) : Region :=
  wordAt (p+64) j.spec ⋆ (wordAt (p+72) (.ofNat 64 j.s.cs.numOptions) ⋆
    (wordAt (p+80) (.ofNat 64 (j.s.cs.conjunctStart.size-1)) ⋆
      (wordAt (p+88) (mask j.s.cs.numMarks) ⋆ wordAt (p+96) (mask j.s.cs.numOptions))))

def inputs (p : W) : Region :=
  j.paths p ⋆ (j.masks p ⋆ (j.arrays ⋆ j.specAt))

def reply (p : W) (a : Answer) : Region :=
  wordAt (p+160) (.ofNat 64 a.present.toNat) ⋆ (wordAt (p+168) (.ofNat 64 a.admitted.toNat) ⋆
    (wordAt (p+176) a.edge.property ⋆ (wordAt (p+184) a.edge.alive ⋆ wordAt (p+192) a.edge.seen)))

def body (p : W) (x : Walker) (a : Answer) (R : Region) : Region :=
  x.atMem (p+104) ⋆ (j.inputs p ⋆ (reply p a ⋆ R))

variable [BEq σ] [Inhabited σ]

def eligible := shape j.s.starts j.stem j.loop

def start (phase : W) : Walker :=
  if phase = 1 then beginWalk j.s j.ptr j.src none j.stem
  else beginWalk j.s j.ptr j.dst j.loop.head? j.loop

def walkAt (phase : W) : Region :=
  if phase = 1 then wordsAt j.src (j.stem.map j.ptr)
  else wordsAt j.dst (j.loop.map j.ptr)

omit [BEq σ] [Inhabited σ] in
theorem split_walk (p phase : W) :
    ∃ T, j.inputs p = j.walkAt phase ⋆ T := by
  unfold inputs arrays vectors walkAt
  split
  · exact ⟨j.paths p ⋆ (j.masks p ⋆ (wordsAt j.roots (j.s.starts.map j.ptr) ⋆
          (wordsAt j.dst (j.loop.map j.ptr) ⋆ j.specAt))),by ac_rfl⟩
  · exact ⟨j.paths p ⋆ (j.masks p ⋆ (wordsAt j.roots (j.s.starts.map j.ptr) ⋆
          (wordsAt j.src (j.stem.map j.ptr) ⋆ j.specAt))),by ac_rfl⟩

structure Valid : Prop where
  fit : FitsSpec j.s
  roots : j.s.starts.length < 2 ^ 64
  stem : j.stem.length < 2 ^ 60
  loop : j.loop.length < 2 ^ 60
  initial : ∀ a ∈ j.s.starts, ∀ b ∈ j.stem, j.ptr a = j.ptr b ↔ a = b
  overlap : ∀ a ∈ j.stem, ∀ b ∈ j.loop, j.ptr a = j.ptr b ↔ a = b
  nonzero : ∀ v ∈ j.loop, j.ptr v ≠ 0

def validSummary (x : Summary) : Bool :=
  ((x.property &&& mask j.s.cs.numMarks) == mask j.s.cs.numMarks) &&
    (BitVec.ofNat 64 (selected j.s.cs x.alive x.seen).2 == 0)

omit [BEq σ] [Inhabited σ] in
theorem validSummary_iff (x : Summary) : j.validSummary x ↔ Summary.test j.s x := by
  simp [validSummary,Summary.test]

variable {j} {p : W} {m : Mem 64} {R : Region}

omit [BEq σ] [Inhabited σ] in
theorem read_paths (h : (j.paths p ⋆ R) m) :
    Cell (p+8) j.roots m ∧ Cell (p+16) (.ofNat 64 j.s.starts.length) m ∧
    Cell (p+24) j.src m ∧ Cell (p+40) j.stemEnd m ∧ Cell (p+48) j.dst m ∧ Cell (p+56) j.loopEnd m := by
  simp only [paths,sep_assoc] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+16) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+24) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+40) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+48) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+56) _)] at h
  exact ⟨_,h⟩

omit [BEq σ] [Inhabited σ] in
theorem read_masks (h : (j.masks p ⋆ R) m) :
    Cell (p+64) j.spec m ∧ Cell (p+72) (.ofNat 64 j.s.cs.numOptions) m ∧
    Cell (p+80) (.ofNat 64 (j.s.cs.conjunctStart.size-1)) m ∧
    Cell (p+88) (mask j.s.cs.numMarks) m ∧ Cell (p+96) (mask j.s.cs.numOptions) m := by
  simp only [masks,sep_assoc] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+72) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+80) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+88) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+96) _)] at h
  exact ⟨_,h⟩

omit [BEq σ] [Inhabited σ] in
theorem read_spec (h : (j.specAt ⋆ R) m) :
    Select.Readable m j.spec (Select.options j.s.cs 0) (Select.groups j.s.cs 0) :=
  Select.packed_read h

omit [BEq σ] [Inhabited σ] in
theorem read_reply {a : Answer} (h : (reply p a ⋆ R) m) :
    Cell (p+160) (.ofNat 64 a.present.toNat) m ∧ Cell (p+168) (.ofNat 64 a.admitted.toNat) m ∧
    Cell (p+176) a.edge.property m ∧ Cell (p+184) a.edge.alive m ∧ Cell (p+192) a.edge.seen m := by
  simp only [reply,sep_assoc] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+168) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+176) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+184) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+192) _)] at h
  exact ⟨_,h⟩

end Job
end GenericLasso.Interned.Path.Validate
