module

public import ExampleArm64

/-!
A small trusted AArch64 encoder for linking Kraken syntax to ELF text.
It accepts only the 64-bit instruction forms below. Label locations and
the PC count instructions, which is exactly the unit of both branch
immediates. The layout assigns four bytes to each instruction.
-/

@[expose] public section

namespace GenericLace.Native.Arm64

open Kraken (WellFormedLayout)

set_option maxRecDepth 8192

namespace Encoding

def zr : RegOrZr .W64 → Nat
  | .low (.reg r) _ => r.ctorIdx
  | .low .XZR _ => 31

def sp : RegOrSp .W64 → Nat
  | .low (.reg r) _ => r.ctorIdx
  | .low .SP _ => 31

def field (width : Nat) (x : Int64) : Option Nat := do
  let v := x.toBitVec.toNat
  guard (v < 2^width)
  return v

def arithmetic (op : Nat) (dst src : RegOrSp .W64) (imm : Int64) : Option Nat := do
  return op + (← field 12 imm) * 2^10 + sp src * 32 + sp dst

/-- A single contiguous run of ones, encoded using 64-bit element size
(N = 1), a right rotation and run length minus one. -/
def logical (op : Nat) (dst : RegOrSp .W64) (src : RegOrZr .W64)
    (imm : Int64) : Option Nat := do
  let value := imm.toBitVec.toNat
  let lo := (value &&& (2^64 - value)).log2
  let len := value.log2 + 1 - lo
  guard (0 < len && len < 64 && value == (2^len - 1) * 2^lo)
  let rot := (64 - lo) % 64
  return op + 2^22 + rot * 2^16 + (len - 1) * 2^10 + zr src * 32 + sp dst

def shifted (op : Nat) (dst src : RegOrZr .W64)
    (other : ShiftRegExpr .W64) : Option Nat := do
  let amount ← field 6 other.amount
  return op + other.shift.ctorIdx * 2^22 + zr other.reg * 2^16 +
    amount * 2^10 + zr src * 32 + zr dst

def memory (load : Bool) (reg : RegOrZr .W64) (a : AddrExpr) : Option Nat := do
  let suffix := load.toNat * 2^22 + sp a.base * 32 + zr reg
  match a.off with
  | .imm ⟨.int64 off, none⟩ =>
    let bytes ← field 15 off
    guard (bytes % 8 == 0)
    return 0xf9000000 + (bytes / 8) * 2^10 + suffix
  | .reg ⟨⟨.W64, idx⟩, ⟨.UXTX, .E0⟩⟩ =>
    return 0xf8206800 + zr idx * 2^16 + suffix
  | _ => none

def labelIndex (label : String) : Program → Nat → Option Nat
  | [], _ => none
  | .instr _ :: ds, pc => labelIndex label ds (pc + 1)
  | .label s :: ds, pc => if s == label then some pc else labelIndex label ds pc
  | _, _ => none

def branch (p : Program) (pc width : Nat) (label : String) : Option Nat := do
  let target ← labelIndex label p 0
  let half := 2^(width - 1)
  guard (target < pc + half && pc ≤ target + half)
  return (target + 2^width - pc) % 2^width

def word (p : Program) (pc : Nat) : Operation .W64 → Option Nat
  | .MOVZ d (.int64 i) .LSL0 => do return 0xd2800000 + (← field 16 i) * 32 + zr d
  | .ADD_e d n (.imm ⟨.int64 i, .S0⟩) => arithmetic 0x91000000 d n i
  | .SUB_e d n (.imm ⟨.int64 i, .S0⟩) => arithmetic 0xd1000000 d n i
  | .AND_i d n (.int64 i) => logical 0x92000000 d n i
  | .ORR_i d n (.int64 i) => logical 0xb2000000 d n i
  | .EOR_i d n (.int64 i) => logical 0xd2000000 d n i
  | .ORR_s d n m => shifted 0xaa000000 d n m
  | .EOR_s d n m => shifted 0xca000000 d n m
  | .LDR d (.addr a) => memory true d a
  | .STR n a => memory false n a
  | .CBZ r (.label l) => do return 0xb4000000 + (← branch p pc 19 l) * 32 + zr r
  | .CBNZ r (.label l) => do return 0xb5000000 + (← branch p pc 19 l) * 32 + zr r
  | .B (.label l) => do return 0x14000000 + (← branch p pc 26 l)
  | .RET .X30 => some 0xd65f03c0
  | _ => none

def emit (p : Program) : Program → Nat → Option (List UInt8)
  | [], _ => some []
  | .label _ :: ds, pc => emit p ds pc
  | .instr ⟨.W64, op⟩ :: ds, pc => do
    let x ← word p pc op
    return x.toUInt8 :: (x / 2^8).toUInt8 :: (x / 2^16).toUInt8 ::
      (x / 2^24).toUInt8 :: (← emit p ds (pc + 1))
  | _, _ => none

end Encoding

/-- Little-endian AArch64 instruction bytes. Undefined or duplicate labels,
out-of-range branches, data directives and unsupported forms are rejected. -/
def encoding (p : Program) : Option (List UInt8) :=
  if (Kraken.Program.labels p).Nodup then Encoding.emit p p 0 else none

@[instance_reducible]
def safeLayout (address : Int64) : WellFormedLayout (prog exampleCode) where
  start := address
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by
    change @Kraken.Program.size _ _ (prog exampleCode) ⟨0, fun _ => 4, fun _ => by decide⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

@[instance_reducible]
def faultLayout (address : Int64) : WellFormedLayout (prog faultCode) where
  start := address
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by
    change @Kraken.Program.size _ _ (prog faultCode) ⟨0, fun _ => 4, fun _ => by decide⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

end GenericLace.Native.Arm64
