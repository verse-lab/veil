module

public import Bitmap
public import Contract

/-!
Connect a single word update under Kraken to membership in a bitmap.
The caller supplies the address of the selected word and its bit mask.
The separation frame may include every other word in the bitmap.
-/

@[expose] public section

namespace GenericLace.Bitmap
open LaceSpec

abbrev wordAt (p value : Word) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 value.toInt).At p)

variable (cpu : Target) (prog : cpu.Program) [Kraken.WellFormedLayout prog]
  (entry : "lace_mark" ∈ Kraken.Program.labels prog)

def WordUpdate : Prop := ∀ p old bits R ra,
  Kraken.CallSpec cpu.step prog "lace_mark" ra
    (fun t => cpu.call 0 (wordAt p old ⋆ R) ra t ∧ cpu.first t p ∧ cpu.second t bits)
    (fun t u => cpu.ret 0 (wordAt p (old ||| bits) ⋆ R) ra t u ∧
      cpu.result u (old &&& bits)) entry

/-- On every in-range key, the nonzero return test means "already seen".
The selected word after the call represents insertion of exactly that key. -/
def MarksKey : Prop := ∀ (words : Words) (k : Key) (limit : Nat), k.toNat < limit →
  index k < (limit + 63) / 64 ∧ offset k < 64 ∧
  (∀ q, contains (insert words k) q ↔ contains words q ∨ q = k) ∧
  ∀ p R ra, Kraken.CallSpec cpu.step prog "lace_mark" ra
    (fun t => cpu.call 0 (wordAt p (words (index k)) ⋆ R) ra t ∧
      cpu.first t p ∧ cpu.second t (mask k))
    (fun t u => cpu.ret 0 (wordAt p (insert words k (index k)) ⋆ R) ra t u ∧
      cpu.result u (words (index k) &&& mask k) ∧
      (words (index k) &&& mask k ≠ 0 ↔ contains words k)) entry

theorem marksKey (call : WordUpdate cpu prog entry) : MarksKey cpu prog entry := by
  intro words k limit valid
  obtain ⟨idx, off, hit, updated⟩ := discover words k valid
  refine ⟨idx, off, updated, ?_⟩
  intro p R ra
  have seen : words (index k) &&& mask k ≠ 0 ↔ contains words k := by
    simpa [test] using hit
  simp only [insert, ite_true, seen, iff_self, and_true]
  exact call p (words (index k)) (mask k) R ra

end GenericLace.Bitmap

-- One encoding for each instruction in the two fixed mark procedures.
def GenericLace.Bitmap.encodingX64 : List UInt8 := [
  0x48, 0x8b, 0x07, 0x48, 0x89, 0xc1, 0x48, 0x09, 0xf1,
  0x48, 0x89, 0x0f, 0x48, 0x21, 0xf0, 0xc3]

def GenericLace.Bitmap.encodingArm64 : List UInt8 := [
  0x02, 0x00, 0x40, 0xf9, 0x43, 0x00, 0x01, 0xaa,
  0x03, 0x00, 0x00, 0xf9, 0x40, 0x00, 0x01, 0x8a,
  0xc0, 0x03, 0x5f, 0xd6]
