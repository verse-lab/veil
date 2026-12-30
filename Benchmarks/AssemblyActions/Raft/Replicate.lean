module

public import Vote
public import Append
import all Kraken.Separation

/-! Compact AppendEntries keys refer to the current source log. The
previous index determines the previous term and the slice of at most
one entry. The final field is the clipped commit index. -/

@[expose] public section

namespace RaftReplicate
open GenericLace.Native Std.ExtHashMap RaftVote

def prev (k : W) : W := if k = 0 then 0 else k - 1
def clip (a b : W) : W := if a < b then a else b

def packet (x : Key) (dest k : W) : Key :=
  { x with dest, index := prev k, last := clip (clip x.index k) x.last }

def replicate (role : W) (x : Key) (dest k : W) (keys : List Key) : W × Key :=
  if role = 2 ∧ x.source ≠ dest then
    if x.index < prev k then (3, x)
    else
      let y := packet x dest k
      (if y ∈ keys then 2 else 1, y)
  else (0, x)

variable {m : Mem 64} {p base : W} {x : Key} {ks : List Key} {R : Mem 64 → Prop}

theorem construct (dest idx commit : W) (mem : (memory p base x ks ⋆ R) m) :
    let m1 := write m p dest
    let m2 := write m1 (p+24) idx
    let m3 := write m2 (p+32) commit
    let y := { x with dest, index := idx, last := commit }
    readable m p x ∧ Cell (p+24) x.index m1 ∧ Cell (p+32) x.last m2 ∧
    readable m3 p y ∧ readableKeys m3 base ks ∧ (memory p base y ks ⋆ R) m3 := by
  have before := mem
  rw [memory, sep_assoc] at before
  obtain ⟨-, -, -, post⟩ := RaftVote.construct dest mem
  rw [memory, sep_assoc, keyAt, sep_assoc, sep_comm_l, sep_assoc, sep_comm_l,
    sep_assoc, sep_comm_l, sep_assoc] at post
  have m2 := Mem.storeInt_sep _ 8 _ _ _ ⟨post, Int.toBytes_length _ _⟩ idx.toInt
  rw [sep_comm_l] at m2
  have m3 := Mem.storeInt_sep _ 8 _ _ _ ⟨m2, Int.toBytes_length _ _⟩ commit.toInt
  have afterMem :
      (keyAt p { x with dest, index := idx, last := commit } ⋆ (keysAt base ks ⋆ R))
        (write (write (write m p dest) (p+24) idx) (p+32) commit) := by
    refine Eq.mp (congrFun ?_ _) m3
    simp only [keyAt, sep_assoc]
    rw [sep_comm_l, sep_comm_l _ (wordAt (p+16) _), sep_comm_l,
      sep_comm_l _ (wordAt (p+8) _), sep_comm_l _ (wordAt (p+8) _), sep_comm_l,
      sep_comm_l _ (wordAt p _), sep_comm_l _ (wordAt p _), sep_comm_l _ (wordAt p _), sep_comm_l]

  refine ⟨read before, ⟨_, post⟩, ⟨_, m2⟩, read afterMem, ?_, ?_⟩
  · rw [sep_comm_l] at afterMem
    exact readAll afterMem
  · rw [memory, sep_assoc]
    exact afterMem

theorem clip_small {a b : W} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    (clip a b).toNat < 2 ^ 63 := by
  unfold clip
  split <;> assumption

theorem prev_small {k : W} (h : k.toNat < 2 ^ 63) : (prev k).toNat < 2 ^ 63 := by
  unfold prev
  split
  · decide
  rename_i nz
  have pos : 1 ≤ k.toNat := Nat.pos_of_ne_zero (by simpa [← BitVec.toNat_inj] using nz)
  rw [BitVec.toNat_sub_of_le (by exact pos)]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) h

end RaftReplicate
