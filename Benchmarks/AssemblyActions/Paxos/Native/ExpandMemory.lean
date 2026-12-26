module

public import Expand
import all Kraken.Separation

@[expose] public section

namespace PaxosNative.Input
open GenericLace.Native Std.ExtHashMap

abbrev Heap := Mem 64 → Prop

/-- A read-only region can be used by more than one pointer. For instance
the promise and vote label for one acceptor point to the very same slot. -/
def Part (R P : Heap) : Prop := ∃ F, R = P ⋆ F
abbrev Word (R : Heap) (p x : W) := Part R (wordAt p x)

theorem Part.read {R P F : Heap} {m : Mem 64} (h : Part R P) (mem : (R ⋆ F) m) :
    ∃ G, (P ⋆ G) m := by
  obtain ⟨G, rfl⟩ := h
  rw [sep_assoc] at mem
  exact ⟨_,mem⟩

theorem Word.cell {R F : Heap} {m : Mem 64} {p x : W} (h : Word R p x) (mem : (R ⋆ F) m) :
    Cell p x m := h.read mem

def Chain {α} (R : Heap) (item : W → α → Prop) : W → List α → Prop
  | p, [] => p = 0
  | p, x :: xs => p ≠ 0 ∧ item p x ∧ ∃ q, Word R p q ∧ Chain R item q xs

def Required (R : Heap) : W → List Bool → Prop
  | _, [] => True
  | p, b :: bs => Word R (p+8) (bit b) ∧ Required R (p+16) bs

def Selected (R : Heap) : W → List (W × Bool) → Prop
  | _, [] => True
  | p, a :: tail => Word R p a.1 ∧ Word R (p+8) (bit a.2) ∧ Selected R (p+16) tail

def Quorum (R : Heap) (node : W) (q : List Bool) :=
  ∃ base, Word R (node + 8) base ∧ Required R base q

def Selection (R : Heap) (node : W) (c : List (W × Bool)) :=
  ∃ base, Word R (node + 8) base ∧ Selected R base c

def Label (R : Heap) (node : W) : Action → Prop
  | .prepare b => Word R (node+16) 1 ∧ Word R (node+8) b
  | .propose b => Word R (node+16) 2 ∧ Word R (node+8) b
  | .respond phase s => Word R (node+16) (phase+2) ∧
      ∃ slot, Word R (node+8) slot ∧ Part R (slotAt slot s)

abbrev Value (R : Heap) (node v : W) := Word R (node+8) v

structure View where
  header : W
  rows : W
  labels : W
  values : W
  quorums : W
  selections : W
  params : Parameters
  messages : List Row
  fields : Heap

namespace View

variable (d : View)

abbrev fixed := rowsAt d.rows d.messages ⋆ d.fields
abbrev live (dst : W) (spare : List Row) (F : Heap) :=
  d.fixed ⋆ (rowsAt dst spare ⋆ F)

structure Valid (ls : List Action) : Prop where
  wf : d.params.WellFormed d.messages ls
  source : Word d.fields d.header d.rows
  stop : Word d.fields (d.header+8) (endAt d.rows d.messages)
  count : Word d.fields (d.header+16) (.ofNat 64 d.messages.length)
  acceptors : Word d.fields (d.header+24) (.ofNat 64 d.params.count)
  firstLabel : Word d.fields (d.header+32) d.labels
  firstValue : Word d.fields (d.header+40) d.values
  firstQuorum : Word d.fields (d.header+48) d.quorums
  firstSelection : Word d.fields (d.header+56) d.selections
  labels : Chain d.fields (Label d.fields) d.labels ls
  values : Chain d.fields (Value d.fields) d.values d.params.values
  quorums : Chain d.fields (Quorum d.fields) d.quorums d.params.quorums
  selections : Chain d.fields (Selection d.fields) d.selections d.params.selections

variable {d} {dst x p : W} {spare : List Row} {F : Heap} {m : Mem 64}

theorem cell (mem : d.live dst spare F m) (h : Word d.fields p x) : Cell p x m := by
  rw [live, fixed, sep_assoc, sep_comm_l] at mem
  exact h.cell mem

theorem read (mem : d.live dst spare F m) : ReadRows m d.rows d.messages := by
  rw [live, fixed, sep_assoc] at mem
  exact read_rows mem

theorem expose {s : Slot} (h : Part d.fields (slotAt p s)) :
    ∃ G, ∀ rows, d.live dst rows F = buffer d.rows p dst s d.messages rows ⋆ G := by
  obtain ⟨G, eq⟩ := h
  refine ⟨G ⋆ F, fun rows => ?_⟩
  rw [live, fixed, eq, buffer]
  ac_rfl

end View

theorem rows_append (dst : W) (ys zs : List Row) :
    rowsAt dst (ys ++ zs) = rowsAt dst ys ⋆ rowsAt (endAt dst ys) zs := by
  induction ys generalizing dst with
  | nil => simp [rowsAt, endAt, emp_sep]
  | cons y ys ih => rw [List.cons_append, rowsAt, rowsAt, ih, sep_assoc, endAt_cons]

theorem endAt_append (dst : W) (ys zs : List Row) :
    endAt dst (ys ++ zs) = endAt (endAt dst ys) zs := by
  simp [endAt, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]

abbrev overwritten (spare ys : List Row) := ys ++ spare.drop ys.length

theorem filled (d : View) (dst : W) (spare ys : List Row) (F : Heap) :
    d.live dst (overwritten spare ys) F =
      d.live (endAt dst ys) (spare.drop ys.length) (rowsAt dst ys ⋆ F) := by
  rw [View.live, View.live, overwritten, rows_append]
  ac_rfl

theorem more (d : View) (dst : W) (spare ys zs : List Row) (F : Heap) :
    d.live dst (overwritten spare (ys ++ zs)) F =
      d.live (endAt dst ys) (overwritten (spare.drop ys.length) zs) (rowsAt dst ys ⋆ F) := by
  rw [View.live, View.live, overwritten, overwritten, List.append_assoc, rows_append,
    List.length_append, List.drop_drop]
  ac_rfl

end PaxosNative.Input
