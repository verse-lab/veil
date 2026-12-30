module

public import Driver
import all Kraken.Separation

/-! RequestVote constructs a complete message key in a caller-provided
record, then tests membership in the active request keys of the message bag.
A present key saturates at two copies. -/

@[expose] public section

namespace RaftVote
open GenericLace.Native Std.ExtHashMap

structure Key where
  dest : W
  source : W
  term : W
  index : W
  last : W
  deriving DecidableEq

def send (role : W) (x : Key) (dest : W) (keys : List Key) : W × Key :=
  if role = 1 then
    let m := { x with dest }
    (if m ∈ keys then 2 else 1, m)
  else (0, x)

def keyAt (p : W) (x : Key) : Mem 64 → Prop :=
  wordAt p x.dest ⋆ (wordAt (p+8) x.source ⋆ (wordAt (p+16) x.term ⋆
    (wordAt (p+24) x.index ⋆ wordAt (p+32) x.last)))

def keysAt (base : W) : List Key → Mem 64 → Prop
  | [] => emp
  | k::ks => keyAt base k ⋆ keysAt (base+40) ks

def memory (p base : W) (x : Key) (ks : List Key) := keyAt p x ⋆ keysAt base ks

def readable (m : Mem 64) (p : W) (x : Key) : Prop :=
  Cell p x.dest m ∧ Cell (p+8) x.source m ∧ Cell (p+16) x.term m ∧
  Cell (p+24) x.index m ∧ Cell (p+32) x.last m

def readableKeys (m : Mem 64) (base : W) : List Key → Prop
  | [] => True
  | k::ks => readable m base k ∧ readableKeys m (base+40) ks

variable {m : Mem 64} {p base : W} {x : Key} {ks : List Key} {R : Mem 64 → Prop}

theorem read (h : (keyAt p x ⋆ R) m) : readable m p x := by
  rw [keyAt, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l] at h
  exact ⟨_, h⟩

theorem readAll (h : (keysAt base ks ⋆ R) m) : readableKeys m base ks := by
  induction ks generalizing base R with
  | nil => trivial
  | cons k ks ih =>
    rw [keysAt, sep_assoc] at h
    refine ⟨read h, ?_⟩
    rw [sep_comm_l] at h
    exact ih h

theorem construct (dest : W) (mem : (memory p base x ks ⋆ R) m) :
    let m' := write m p dest
    let y := { x with dest }
    Cell p x.dest m ∧ readable m' p y ∧ readableKeys m' base ks ∧
    (memory p base y ks ⋆ R) m' := by
  rw [memory, sep_assoc, keyAt, sep_assoc] at mem
  have post := Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ dest.toInt
  rw [← sep_assoc] at post
  refine ⟨⟨_, mem⟩, read post, ?_, ?_⟩
  · rw [sep_comm_l] at post
    exact readAll post
  · rw [memory, sep_assoc]
    exact post

def diff (x y : Key) : W :=
  (x.dest ^^^ y.dest) ||| (x.source ^^^ y.source) ||| (x.term ^^^ y.term) |||
    (x.index ^^^ y.index) ||| (x.last ^^^ y.last)

theorem diff_zero (x y : Key) : diff x y = 0 ↔ x = y := by
  cases x; cases y
  simp [diff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, Key.mk.injEq, and_assoc]

end RaftVote
