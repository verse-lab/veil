module

public import Stack
import all Kraken.Separation

/-!
The fields of Pass and Frame touched between pass_push and pass_return.
Fields at other offsets are owned by the caller's frame. The first two
frame words and the new live slot belong to the nested lasso_push call.
-/

@[expose] public section

namespace GenericLasso.Interned.Push
open GenericLace.Native Std.ExtHashMap

structure Fields where
  framesEnd : W
  next : W
  liveEnd : W
  liveSize : W
  edges : W
  marks : W
  capacity : W
  explored : W
  cursor : W
  size : W
  row : W
  labels : W
  slot : W
  incoming : W
  pos : W
  free : W

def Fields.prepare (t : Fields) (bits : W) : Fields :=
  {t with incoming := bits, slot := t.next, pos := t.liveSize}

def Fields.finish (t : Fields) : Fields :=
  {t with
    next := t.next + 24, liveSize := t.liveSize + 1, explored := t.explored + 1,
    row := t.edges, labels := t.marks, free := t.capacity, cursor := 0, size := 0}

def cells : List (W × W) → Mem 64 → Prop
  | [] => emp
  | (p,v) :: xs => wordAt p v ⋆ cells xs

def fieldsAt (p f : W) (t : Fields) := cells [
  (p+40, t.framesEnd), (p+48, t.next), (p+56, t.liveEnd), (p+64, t.liveSize),
  (p+72, t.edges), (p+80, t.marks), (p+88, t.capacity), (p+152, t.explored),
  (f+16, t.cursor), (f+24, t.size), (f+32, t.row), (f+40, t.labels),
  (f+48, t.slot), (f+56, t.incoming), (f+64, t.pos), (f+72, t.free)]

variable {R : Mem 64 → Prop} {m : Mem 64}

private theorem field {xs : List (W × W)} (i : Nat) (h : (cells xs ⋆ R) m)
    (hi : i < xs.length := by exact of_decide_eq_true rfl) :
    Cell xs[i].1 xs[i].2 m ∧ ∀ v, (cells (xs.set i (xs[i].1,v)) ⋆ R) (write m xs[i].1 v) := by
  induction xs generalizing i R with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨p, w⟩ := x
    rw [cells, sep_assoc] at h
    cases i with
    | zero =>
      refine ⟨⟨_, h⟩, fun v => ?_⟩
      simp only [List.set_cons_zero, List.getElem_cons_zero, cells, sep_assoc]
      exact Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _
    | succ i =>
      rw [sep_comm_l] at h
      obtain ⟨read, store⟩ := ih i h (by simpa using hi)
      refine ⟨read, fun v => ?_⟩
      rw [List.set_cons_succ, cells, sep_assoc, sep_comm_l]
      exact store v

variable {p f : W} {t : Fields}

theorem prepare (bits : W) (h : (fieldsAt p f t ⋆ R) m) :
    let m₁ := write m (f+56) bits
    let m₂ := write m₁ (f+48) t.next
    let m₃ := write m₂ (f+64) t.liveSize
    Cell (p+40) t.framesEnd m ∧ Cell (p+48) t.next m ∧ Cell (p+56) t.liveEnd m ∧
    Cell (f+56) t.incoming m ∧ Cell (f+48) t.slot m₁ ∧ Cell (p+64) t.liveSize m₂ ∧
    Cell (f+64) t.pos m₂ ∧ (fieldsAt p f (t.prepare bits) ⋆ R) m₃ := by
  unfold fieldsAt at h
  have a := (field 13 h).2 bits
  have b := (field 12 a).2 t.next
  exact ⟨(field 0 h).1, (field 1 h).1, (field 2 h).1, (field 13 h).1,
    (field 12 a).1, (field 3 b).1, (field 14 b).1, (field 14 b).2 t.liveSize⟩

theorem finish (h : (fieldsAt p f t ⋆ R) m) :
    let m₁ := write m (p+48) (t.next+24)
    let m₂ := write m₁ (p+64) (t.liveSize+1)
    let m₃ := write m₂ (p+152) (t.explored+1)
    let m₄ := write m₃ (f+32) t.edges
    let m₅ := write m₄ (f+40) t.marks
    let m₆ := write m₅ (f+72) t.capacity
    let m₇ := write m₆ (f+16) 0
    Cell (p+48) t.next m ∧ Cell (p+64) t.liveSize m₁ ∧ Cell (p+152) t.explored m₂ ∧
    Cell (p+72) t.edges m₃ ∧ Cell (f+32) t.row m₃ ∧ Cell (p+80) t.marks m₄ ∧
    Cell (f+40) t.labels m₄ ∧ Cell (p+88) t.capacity m₅ ∧ Cell (f+72) t.free m₅ ∧
    Cell (f+16) t.cursor m₆ ∧ Cell (f+24) t.size m₇ ∧
    (fieldsAt p f t.finish ⋆ R) (write m₇ (f+24) 0) := by
  unfold fieldsAt at h
  have a := (field 1 h).2 (t.next+24)
  have b := (field 3 a).2 (t.liveSize+1)
  have c := (field 7 b).2 (t.explored+1)
  have d := (field 10 c).2 t.edges
  have e := (field 11 d).2 t.marks
  have g := (field 15 e).2 t.capacity
  have j := (field 8 g).2 0
  exact ⟨(field 1 h).1, (field 3 a).1, (field 7 b).1, (field 4 c).1, (field 10 c).1,
    (field 5 d).1, (field 11 d).1, (field 6 e).1, (field 15 e).1,
    (field 8 g).1, (field 9 j).1, (field 9 j).2 0⟩

end GenericLasso.Interned.Push
