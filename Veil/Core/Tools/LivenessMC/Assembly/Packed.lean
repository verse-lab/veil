module

/-!
Pack requests and model replies without allocating a Lean object per word.
The compiled checker targets little-endian x86-64 and ARM64. The native
implementation copies all bits, including arbitrary hash and mask values.
-/

public section
namespace Veil.LivenessMC.Assembly.Rows

/-- Append a little-endian word. The caller normally reserves the whole row.
When the buffer is shared or full, preserve the original using Lean's
copy-on-write operation before appending. -/
@[extern c inline "({
  lean_object *a = #1;
  size_t n = lean_sarray_size(a);
  size_t end = lean_usize_add_checked(n, 8);
  size_t cap = lean_sarray_capacity(a);
  if (!lean_is_exclusive(a) || end > cap)
    a = lean_copy_sarray(a, end > cap ? lean_usize_add_checked(n, end) : cap);
  uint64_t word = #2;
  __builtin_memcpy(lean_sarray_cptr(a) + n, &word, 8);
  lean_sarray_set_size(a, end);
  a;
})"]
def pushWord (a : ByteArray) (u : UInt64) : ByteArray :=
  let a := (a.push u.toUInt8).push (u >>> 8).toUInt8
  let a := (a.push (u >>> 16).toUInt8).push (u >>> 24).toUInt8
  let a := (a.push (u >>> 32).toUInt8).push (u >>> 40).toUInt8
  (a.push (u >>> 48).toUInt8).push (u >>> 56).toUInt8

private def loadLE (a : ByteArray) (i : Nat) : UInt64 :=
  a[i]!.toUInt64 ||| a[i+1]!.toUInt64 <<< 8 ||| a[i+2]!.toUInt64 <<< 16 |||
    a[i+3]!.toUInt64 <<< 24 ||| a[i+4]!.toUInt64 <<< 32 ||| a[i+5]!.toUInt64 <<< 40 |||
    a[i+6]!.toUInt64 <<< 48 ||| a[i+7]!.toUInt64 <<< 56

/-- Index a packed request in words. The check precedes multiplication so
even an out-of-range index cannot overflow the native byte offset. -/
@[extern c inline "({
  uint64_t word = 0;
  if (lean_is_scalar(#2) && lean_unbox(#2) < lean_sarray_size(#1) / 8)
    __builtin_memcpy(&word, lean_sarray_cptr(#1) + 8 * lean_unbox(#2), 8);
  word;
})"]
def readWord (a : @& ByteArray) (i : @& Nat) : UInt64 :=
  if i < a.size / 8 then loadLE a (8 * i) else 0

private theorem loadLE_last (a : ByteArray) (x : UInt64) :
    loadLE (pushWord a x) a.size = x := by
  simp (disch := omega) only
    [loadLE, pushWord, ByteArray.getElem!_push, ByteArray.size_push, ite_eq_right]
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp [-UInt64.toUInt64_toUInt8]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with h|h|h|h|h|h|h|h <;>
    simp (disch := omega) [decide_eq_true, decide_eq_false, BitVec.getLsbD_eq_getElem]

private theorem loadLE_before (a : ByteArray) (x : UInt64) (i : Nat) (h : i + 8 ≤ a.size) :
    loadLE (pushWord a x) i = loadLE a i := by
  have eq (j : Nat) (hj : j < a.size) : (pushWord a x)[j]! = a[j]! := by
    simp (disch := first | assumption | simp only [ByteArray.size_push] <;> omega) only
      [pushWord, ByteArray.getElem!_push_lt]
  simp (disch := omega) only [loadLE, eq]

/-- Every request field, including masks with bit 63 set, and the number
of fields agree with the original array of 64-bit words. -/
theorem packedRequest_eq (xs : Array UInt64) :
    let a := xs.foldl pushWord ByteArray.empty
    a.size = 8 * xs.size ∧ readWord a = fun i => xs[i]! := by
  have h := Array.foldl_induction (as := xs) (f := pushWord) (init := ByteArray.empty)
    (fun n a => a.size = 8 * n ∧ ∀ i, i < n → loadLE a (8 * i) = xs[i]!)
    (by simp) (by
      intro n a ih
      obtain ⟨len, prev⟩ := ih
      refine ⟨by simp only [pushWord, ByteArray.size_push]; omega, ?_⟩
      intro i hi
      by_cases last : i = n.val
      · subst i
        rw [← len, loadLE_last, getElem!_pos xs n.val n.isLt]
        rfl
      · rw [loadLE_before a _ _ (by omega)]
        exact prev _ (by omega))
  refine ⟨h.1, ?_⟩
  funext i
  simp only [readWord, h.1, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  split
  · exact h.2 _ ‹_›
  · rw [getElem!_neg xs i ‹_›]
    rfl

end Veil.LivenessMC.Assembly.Rows
