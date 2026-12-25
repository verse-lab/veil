module

public import Spec
public import Veil.Core.Tools.ModelChecker.Concrete.MapReduce

public section

namespace KeptMarks
open Veil.ModelChecker.Concrete

/-- Only complete words are read. The first byte in each word is the low byte. -/
def PackedLE (a : ByteArray) (words : Fin (a.size / 8) → BitVec 64) : Prop :=
  ∀ (i : Nat) (h : i / 8 < a.size / 8),
    (words ⟨i / 8, h⟩).extractLsb' (8 * (i % 8)) 8 = (a.get i (by omega)).toBitVec

private def pack (b : Fin 8 → BitVec 8) : BitVec 64 :=
  b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0

/-- A reference implementation using eight bounded reads. -/
def loadLE (a : ByteArray) (q : Fin (a.size / 8)) : BitVec 64 :=
  pack fun k => (a.get (8 * q.val + k.val) (by omega)).toBitVec

theorem loadLE_packed (a : ByteArray) : PackedLE a (loadLE a) := by
  have lane (b : Fin 8 → BitVec 8) (k : Fin 8) :
      (pack b).extractLsb' (8 * k.val) 8 = b k := by
    unfold pack
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with h|h|h|h|h|h|h|h <;> subst k
    all_goals
      repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_eq_self
  intro i h
  simpa only [loadLE, Nat.div_add_mod] using
    lane (fun k => (a.get (8 * (i / 8) + k.val) (by omega)).toBitVec) ⟨i % 8, by omega⟩

/-- Use the word mask in full blocks and a scalar comparison for the tail. -/
def selected {n : Nat} (marks : {a : ByteArray // a.size = n})
    (words : Fin (marks.val.size / 8) → BitVec 64) (i : Fin n) : Bool :=
  if h : i.val / 8 < marks.val.size / 8 then
    (mask (words ⟨i.val / 8, h⟩)).extractLsb' (8 * (i.val % 8)) 8 == 128
  else marks.val.get i.val (marks.property.symm ▸ i.isLt) == 1

/-- The frontier is identical to Veil's, including its order and accumulated suffix. -/
theorem selected_eq_keptInOrder {σₕ σ κ : Type} (items : Array (MapReduceQueueItem σₕ σ κ))
    (marks : {a : ByteArray // a.size = items.size}) (init : List (MapReduceQueueItem σₕ σ κ))
    (words : Fin (marks.val.size / 8) → BitVec 64) (packed : PackedLE marks.val words) :
    ((List.finRange items.size).filter (selected marks words)).reverse.map (items[·]) ++ init =
      keptInOrder items marks init := by
  rw [keptInOrder_eq]
  suffices selected marks words = fun i => marks.val.get i.val (marks.property.symm ▸ i.isLt) == 1 by
    rw [this]
  funext i
  unfold selected
  split
  · rw [mask_byte _ _ (by omega), packed]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt8.toBitVec_inj]
    simp
  · rfl

end KeptMarks
