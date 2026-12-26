module

public import Select
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Select
open GenericLace.Native Std.ExtHashMap

def masksAt : W → List W → Mem 64 → Prop
  | _, [] => emp
  | p, g :: gs => wordAt p g ⋆ masksAt (p+8) gs

/-- Only the statically compiled property occupies this range. -/
def packedAt : W → List (W × W) → List W → Mem 64 → Prop
  | p, [], gs => masksAt p gs
  | p, (need, bit) :: rest, gs =>
    wordAt p need ⋆ (wordAt (p+8) bit ⋆ packedAt (p+16) rest gs)

/-- The controller reads the property address, conjunct count and committed
mask, and writes the result at byte 160. -/
def inputAt (pass spec : W) (opts : List (W × W)) (gs : List W)
    (committed selected : W) : Mem 64 → Prop :=
  wordAt (pass+160) selected ⋆ (wordAt (pass+112) spec ⋆
    (wordAt (pass+128) (.ofNat 64 gs.length) ⋆
      (wordAt (pass+136) committed ⋆ packedAt spec opts gs)))

variable {p pass spec committed selected : W} {m : Mem 64} {R : Mem 64 → Prop}
    {opts : List (W × W)} {gs : List W}

private theorem take {x : W} {tail : Mem 64 → Prop}
    (h : (wordAt p x ⋆ tail ⋆ R) m) : Cell p x m ∧ (tail ⋆ (wordAt p x ⋆ R)) m := by
  rw [sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rwa [sep_comm_l] at h

private theorem masks_read (h : (masksAt p gs ⋆ R) m) : GroupCells m p gs := by
  induction gs generalizing p R with
  | nil => trivial
  | cons g gs ih =>
    rw [masksAt] at h
    obtain ⟨first, rest⟩ := take h
    exact ⟨first, ih rest⟩

private theorem packed_read (h : (packedAt p opts gs ⋆ R) m) : Readable m p opts gs := by
  induction opts generalizing p R with
  | nil => exact masks_read h
  | cons pair opts ih =>
    rcases pair with ⟨need, bit⟩
    rw [packedAt] at h
    obtain ⟨a, rest⟩ := take h
    obtain ⟨b, rest⟩ := take rest
    exact ⟨a, b, ih rest⟩

theorem inputAt.read (h : (inputAt pass spec opts gs committed selected ⋆ R) m) :
    Cell (pass+112) spec m ∧ Cell (pass+128) (.ofNat 64 gs.length) m ∧
    Cell (pass+136) committed m ∧ Readable m spec opts gs := by
  rw [inputAt] at h
  obtain ⟨_, h⟩ := take h
  obtain ⟨ptr, h⟩ := take h
  obtain ⟨count, h⟩ := take h
  obtain ⟨bits, h⟩ := take h
  exact ⟨ptr, count, bits, packed_read h⟩

theorem inputAt.store (result : W) (h : (inputAt pass spec opts gs committed selected ⋆ R) m) :
    Cell (pass+160) selected m ∧
      (inputAt pass spec opts gs committed result ⋆ R) (write m (pass+160) result) := by
  rw [inputAt, sep_assoc] at h
  rw [inputAt, sep_assoc]
  exact ⟨⟨_, h⟩, Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _⟩

end GenericLasso.Interned.Select
