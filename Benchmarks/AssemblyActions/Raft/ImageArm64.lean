module

public import ImageWidths
public import EncodingArm64

/-! Resolve labels once in the full program. This optimization is proved
equal to the original encoder, including undefined and repeated labels. -/
@[expose] public section

namespace RaftImage.Arm64
open Kraken.AArch64 GenericLace.Native.Arm64 Encoding

def offsets : Program → Nat → List (String × Nat)
  | [], _ => []
  | .label l :: ds, pc => (l,pc) :: offsets ds pc
  | .instr _ :: ds, pc => offsets ds (pc+1)
  | _, _ => []

theorem offsets_eq (p : Program) (l : String) (pc : Nat) :
    labelIndex l p pc = (offsets p pc).lookup l := by
  induction p generalizing pc with
  | nil => rfl
  | cons d p ih =>
    cases d with
    | label name =>
      rw [labelIndex, offsets, List.lookup_cons, ih]
      by_cases h : name = l
      · subst name; simp
      · simp [h, show (l == name) = false by exact beq_eq_false_iff_ne.mpr (Ne.symm h)]
    | _ => simp [labelIndex, offsets, ih]

def displacement (labels : List (String × Nat)) (pc width : Nat) (label : String) :
    Option Nat := do
  let target ← labels.lookup label
  let half := 2^(width - 1)
  guard (target < pc + half && pc ≤ target + half)
  return (target + 2^width - pc) % 2^width

def op (labels : List (String × Nat)) (pc : Nat) : Operation .W64 → Option Nat
  | .MOVZ d (.int64 i) .LSL0 => do return 0xd2800000 + (← field 16 i) * 32 + zr d
  | .ADD_e d n (.imm ⟨.int64 i, .S0⟩) => arithmetic 0x91000000 d n i
  | .ADD_s d n m => do
    guard (m.shift.ctorIdx < 3)
    shifted 0x8b000000 d n m
  | .SUB_e d n (.imm ⟨.int64 i, .S0⟩) => arithmetic 0xd1000000 d n i
  | .SUB_s d n m => do
    guard (m.shift.ctorIdx < 3)
    shifted 0xcb000000 d n m
  | .AND_i d n (.int64 i) => logical 0x92000000 d n i
  | .ORR_i d n (.int64 i) => logical 0xb2000000 d n i
  | .EOR_i d n (.int64 i) => logical 0xd2000000 d n i
  | .AND_s d n m => shifted 0x8a000000 d n m
  | .ORR_s d n m => shifted 0xaa000000 d n m
  | .EOR_s d n m => shifted 0xca000000 d n m
  | .LDR d (.addr a) => memory true d a
  | .STR n a => memory false n a
  | .CBZ r (.label l) => do return 0xb4000000 + (← displacement labels pc 19 l) * 32 + zr r
  | .CBNZ r (.label l) => do return 0xb5000000 + (← displacement labels pc 19 l) * 32 + zr r
  | .B (.label l) => do return 0x14000000 + (← displacement labels pc 26 l)
  | .BL (.label l) => do return 0x94000000 + (← displacement labels pc 26 l)
  | .RET .X30 => some 0xd65f03c0
  | _ => none

theorem op_eq (p : Program) (pc : Nat) (x : Operation .W64) :
    word p pc x = op (offsets p 0) pc x := by
  simp only [word, op, branch, displacement, offsets_eq]
  rfl

def emit (labels : List (String × Nat)) : Program → Nat → Option (List UInt8)
  | [], _ => some []
  | .label _ :: ds, pc => emit labels ds pc
  | .instr ⟨.W64, x⟩ :: ds, pc => do
    let x ← op labels pc x
    return x.toUInt8 :: (x / 2^8).toUInt8 :: (x / 2^16).toUInt8 ::
      (x / 2^24).toUInt8 :: (← emit labels ds (pc + 1))
  | _, _ => none

theorem emit_eq (p ds : Program) (pc : Nat) :
    Encoding.emit p ds pc = emit (offsets p 0) ds pc := by
  induction ds generalizing pc with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | instr x =>
      cases x with
      | mk w x => cases w <;> try rfl
                  rw [Encoding.emit, emit, op_eq, ih]
    | label => rw [Encoding.emit, emit, ih]
    | _ => rfl

theorem encoded (p : Program) (ok : (Kraken.Program.labels p).Nodup) :
    encoding p = emit (offsets p 0) p 0 := by
  rw [encoding, ite_eq_left ok, emit_eq]

def length : Program → Nat
  | [] => 0
  | .instr _ :: ds => length ds + 1
  | _ :: ds => length ds

private theorem length_join (p q : Program) : length (p ++ q) = length p + length q := by
  induction p with
  | nil => simp [length]
  | cons d p ih => cases d <;> simp [length, ih, Nat.add_right_comm]

private theorem join (labels : List (String × Nat)) (p q : Program) (i : Nat)
    (bytes : List UInt8) (left : emit labels p i = some bytes) :
    emit labels (p ++ q) i = (emit labels q (i + length p)).map (bytes ++ ·) := by
  induction p generalizing i bytes with
  | nil =>
    simp [emit] at left
    subst bytes
    simp [length]
  | cons d p ih =>
    cases d with
    | label =>
      simp only [List.cons_append, length, emit] at left ⊢
      exact ih _ _ left
    | instr x =>
      cases x with
      | mk w x =>
        cases w <;> try simp [emit] at left
        cases h : op labels i x <;> simp [h] at left
        cases e : emit labels p (i+1) <;> simp [e] at left
        subst bytes
        simp only [List.cons_append, emit, length, h, ih _ _ e, Nat.add_comm (length p) 1,
          ← Nat.add_assoc]
        cases emit labels q (i+1+length p) <;> rfl
    | _ => simp [emit] at left

structure Segment (labels : List (String × Nat)) (p : Program) (i j : Nat)
    (bytes : List UInt8) : Prop where
  size : i + length p = j
  output : emit labels p i = some bytes

theorem Segment.append {labels : List (String × Nat)} {p q : Program}
    {i j k : Nat} {xs ys : List UInt8}
    (a : Segment labels p i j xs) (b : Segment labels q j k ys) :
    Segment labels (p ++ q) i k (xs ++ ys) := by
  constructor
  · rw [length_join, ← Nat.add_assoc, a.size, b.size]
  · rw [join _ _ _ _ _ a.output, a.size, b.output]
    rfl

end RaftImage.Arm64
