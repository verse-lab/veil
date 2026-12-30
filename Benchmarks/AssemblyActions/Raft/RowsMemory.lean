module

public import Rows
import all Kraken.Separation

/-! Separate one indexed row from the rest of the table, execute seven
stores, and put the row back. The caller can frame arbitrary other memory. -/

@[expose] public section

namespace RaftRows
open GenericLace.Native Std.ExtHashMap

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {n : Nat}

def address (base : W) (i : Fin n) : W := base + (BitVec.ofNat 64 i.val <<< 6)

def rowAt (p : W) (x : Row) : Mem 64 → Prop :=
  wordAt p x.role ⋆ wordAt (p+8) x.term ⋆ wordAt (p+16) x.vote ⋆
  wordAt (p+24) x.sent ⋆ wordAt (p+32) x.grants ⋆ wordAt (p+40) x.voterLog ⋆
  wordAt (p+48) x.commit ⋆ wordAt (p+56) x.replication

def rowsAt (base : W) (rows : Fin n → Row) : List (Fin n) → Mem 64 → Prop
  | [] => emp
  | j :: js => rowAt (address base j) (rows j) ⋆ rowsAt base rows js

def tableAt (hist base : W) (t : Table n) : Mem 64 → Prop :=
  wordAt hist t.includeLogs ⋆ rowsAt base t.rows (List.finRange n)

private theorem focus (base : W) (rows : Fin n → Row) (i : Fin n) (xs : List (Fin n))
    (h : i ∈ xs) :
    rowsAt base rows xs =
      rowAt (address base i) (rows i) ⋆ rowsAt base rows (xs.erase i) := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    by_cases eq : j = i
    · subst j
      simp [rowsAt]
    · rw [List.erase_cons_tail (by simpa using eq), rowsAt, rowsAt, sep_comm_l]
      rw [ih (by simpa [Ne.symm eq] using h)]

private theorem unchanged (base : W) (t : Table n) (i : Fin n) (x : Row) (xs : List (Fin n))
    (h : i ∉ xs) : rowsAt base (change t i x).rows xs = rowsAt base t.rows xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [rowsAt, rowsAt, ih h.2]
    simp [change, h.1]

def region (hist p flag : W) (x : Row) : Mem 64 → Prop :=
  wordAt hist flag ⋆ rowAt p x

theorem separate (hist base : W) (t : Table n) (i : Fin n) (R : Mem 64 → Prop) :
    ∃ F, tableAt hist base t ⋆ R = region hist (address base i) t.includeLogs (t.rows i) ⋆ F ∧
      ∀ x, tableAt hist base (change t i x) ⋆ R = region hist (address base i) 1 x ⋆ F := by
  refine ⟨rowsAt base t.rows ((List.finRange n).erase i) ⋆ R, ?_, ?_⟩
  · rw [tableAt, focus _ _ i _ (List.mem_finRange i), region, sep_assoc, sep_assoc, sep_assoc]
  · intro x
    rw [tableAt, focus _ _ i _ (List.mem_finRange i),
      unchanged _ _ _ _ _ ((List.nodup_finRange n).not_mem_erase), region]
    simp only [change, ↓reduceIte, sep_assoc]

variable {hist p flag : W} {x : Row} {m : Mem 64} {R : Mem 64 → Prop}

theorem readRole (h : (region hist p flag x ⋆ R) m) : Cell p x.role m := by
  simp only [region, rowAt, sep_assoc] at h
  rw [sep_comm_l] at h
  exact ⟨_, h⟩

private theorem put (v : W) {a u : W} (h : (wordAt a u ⋆ R) m) :
    Cell a u m ∧ (wordAt a v ⋆ R) (write m a v) :=
  ⟨⟨_, h⟩, Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _⟩

def first : Op → W → W
  | .restart, a => a+48
  | .timeout, a => a+8

def second : Op → W → W
  | .restart, a => a+56
  | .timeout, a => a+16

def pair : Op → Row → W × W
  | .restart, r => (r.commit, r.replication)
  | .timeout, r => (r.term, r.vote)

def value : Op → Row → W
  | .restart, _ => 0
  | .timeout, r => r.term+1

private def stable : Op → W → Row → Mem 64 → Prop
  | .restart, a, r => wordAt (a+8) r.term ⋆ wordAt (a+16) r.vote
  | .timeout, a, r => wordAt (a+48) r.commit ⋆ wordAt (a+56) r.replication

theorem stores (op : Op) (h : (region hist p flag x ⋆ R) m) :
    let a := first op p
    let b := second op p
    let m1 := write m a (value op x)
    let m2 := write m1 b 0
    let m3 := write m2 p op.tag
    let m4 := write m3 (p+24) 0
    let m5 := write m4 (p+32) 0
    let m6 := write m5 (p+40) 0
    Cell a (pair op x).1 m ∧ Cell b (pair op x).2 m1 ∧ Cell p x.role m2 ∧
    Cell (p+24) x.sent m3 ∧ Cell (p+32) x.grants m4 ∧ Cell (p+40) x.voterLog m5 ∧
    Cell hist flag m6 ∧ (region hist p 1 (op.successor x) ⋆ R) (write m6 hist 1) := by
  have reorder : region hist p flag x ⋆ R =
      (wordAt (first op p) (pair op x).1 ⋆
        (wordAt (second op p) (pair op x).2 ⋆
          (wordAt p x.role ⋆ (wordAt (p+24) x.sent ⋆
            (wordAt (p+32) x.grants ⋆ (wordAt (p+40) x.voterLog ⋆ wordAt hist flag)))))) ⋆
      (stable op p x ⋆ R) := by
    cases op <;> simp only [region, rowAt, first, second, pair, stable] <;> ac_rfl
  rw [reorder, sep_assoc] at h
  obtain ⟨a, h⟩ := put (value op x) h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨b, h⟩ := put 0 h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨c, h⟩ := put op.tag h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨d, h⟩ := put 0 h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨e, h⟩ := put 0 h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨f, h⟩ := put 0 h
  rw [sep_comm_l] at h
  obtain ⟨g, h⟩ := put 1 h
  refine ⟨a, b, c, d, e, f, g, ?_⟩
  refine Eq.mp (congrFun ?_ _) h
  cases op <;> simp only [region, rowAt, first, second, value, Op.tag, stable, Op.successor] <;> ac_rfl

end RaftRows
