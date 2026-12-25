module

public import ExampleX64

/-!
Trusted AT&T x86-64 encoding for the linked examples. Only the addressing
modes, immediate ranges and branch sizes below are accepted. Each instruction
is checked against the size used by Kraken. Labels consume no bytes.
-/

@[expose] public section

namespace GenericLace.Native.X64

open Kraken (WellFormedLayout)
open Kraken.X64

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Encoding

def reg : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
  | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def le32 (x : Nat) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

/-- REX.W, opcode, ModR/M and optional SIB for our displacement-free operands. -/
def modRM (op : UInt8) (r : Nat) (dst : RegOrMem .W64) : Option (List UInt8) := do
  let rex := 0x48 + (r / 8) * 4
  let middle := (r % 8) * 8
  match dst with
  | .reg (.low rd _) =>
    let d := reg rd
    return [(rex + d / 8).toUInt8, op, (0xc0 + middle + d % 8).toUInt8]
  | .mem ⟨some (.reg base), idx, .int64 disp⟩ =>
    let b := reg base
    guard (disp == 0 && b % 8 != 5)
    let rex := rex + b / 8
    match idx with
    | none =>
      guard (b % 8 != 4)
      return [rex.toUInt8, op, (middle + b % 8).toUInt8]
    | some ⟨index, .W8⟩ =>
      let i := reg index
      guard (i != 4)
      return [(rex + 2 * (i / 8)).toUInt8, op, (middle + 4).toUInt8,
        (8 * (i % 8) + b % 8).toUInt8]
    | _ => none
  | _ => none

def alu (opcode : UInt8) (ext : Nat) (dst : RegOrMem .W64) (src : Operand .W64) :
    Option (List UInt8) := do
  match src with
  | .regOrMem (.reg (.low r _)) => modRM opcode (reg r) dst
  | .imm (.int64 x) =>
    let n := x.toBitVec.toNat
    if n < 128 then return (← modRM 0x83 ext dst) ++ [n.toUInt8]
    guard (n < 2^31)
    let .reg (.low .rax _) := dst | none
    return 0x48 :: (opcode + 4) :: le32 n
  | _ => none

def branch (op : UInt8) (label : String) (labels : List (String × Nat))
    (endPC width : Nat) : Option (List UInt8) := do
  let target ← labels.lookup label
  let offset := (target : Int) - endPC
  if width == 2 then
    guard (-128 ≤ offset ∧ offset < 128)
    return [op, (offset % 256).toNat.toUInt8]
  guard (op == 0xeb && width == 5)
  guard (-2^31 ≤ offset ∧ offset < 2^31)
  return 0xe9 :: le32 (offset % 2^32).toNat

def instruction (labels : List (String × Nat)) (endPC width : Nat) :
    Operation .W64 → Option (List UInt8)
  | .ret => some [0xc3]
  | .mov dst (.imm (.int64 x)) => do
    guard (x.toBitVec.toNat < 2^31)
    return (← modRM 0xc7 0 dst) ++ le32 x.toBitVec.toNat
  | .mov dst (.regOrMem (.reg (.low r _))) => modRM 0x89 (reg r) dst
  | .mov (.reg (.low r _)) (.regOrMem (.mem a)) => modRM 0x8b (reg r) (.mem a)
  | .add dst src => alu 0x01 0 dst src
  | .or  dst src => alu 0x09 1 dst src
  | .and dst src => alu 0x21 4 dst src
  | .sub dst src => alu 0x29 5 dst src
  | .xor dst src => alu 0x31 6 dst src
  | .cmp dst src => alu 0x39 7 dst src
  | .shr dst (.imm8 (.int64 x)) => do
    guard (x.toBitVec.toNat < 256)
    return (← modRM 0xc1 5 dst) ++ [x.toBitVec.toNat.toUInt8]
  | .jcc .z l => branch 0x74 l labels endPC width
  | .jcc .nz l => branch 0x75 l labels endPC width
  | .jmp (.rel (.sub (.label l) .after_current_instruction)) => branch 0xeb l labels endPC width
  | _ => none

def positions (sizes : Nat → Nat) : Program → Nat → Nat → List (String × Nat)
  | [], _, _ => []
  | .label l :: ds, i, pc => (l, pc) :: positions sizes ds (i+1) pc
  | _ :: ds, i, pc => positions sizes ds (i+1) (pc + sizes i)

def encode (labels : List (String × Nat)) (sizes : Nat → Nat) :
    Program → Nat → Nat → Option (List UInt8)
  | [], _, _ => some []
  | .label _ :: ds, i, pc => encode labels sizes ds (i+1) pc
  | .instr (.regular .W64 .W64 instr) :: ds, i, pc => do
    let width := sizes i
    let bytes ← instruction labels (pc + width) width instr
    guard (bytes.length == width)
    return bytes ++ (← encode labels sizes ds (i+1) (pc + width))
  | _ :: _, _, _ => none

def widths (fault : Bool) : List Nat :=
  [0,3,3,3,7, 0,4,2,3,4,4,2,8,4,3,4, 0,4,4,2,
    0,7,4,2,3,3,2,4,3,4,7,2, 0,4,2,4,2,4,4,2,8,3,4,4, 0,4,2, 0,1, 0] ++
    (if fault then [3,4,4,2,7,2] else []) ++
    [0,4,2,4,2,7,2, 0,3,4,2, 0,3,3,4,3,4,4,3,6, if fault then 5 else 2]

def width (fault : Bool) (i : Nat) := max 1 ((widths fault)[i]?.getD 0)

end Encoding

def encoding (p : Program) [l : Kraken.Layout p] : Option (List UInt8) :=
  Encoding.encode (Encoding.positions l.instrSize p 0 0) l.instrSize p 0 0

@[instance_reducible] def safeLayout (address : Int64) : WellFormedLayout (prog exampleCode) where
  start := address
  instrSize := Encoding.width false
  instrSize_pos i := Nat.le_max_left _ _
  no_overflow := by
    change @Kraken.Program.size _ _ (prog exampleCode) ⟨0, Encoding.width false, fun _ => Nat.le_max_left _ _⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

@[instance_reducible] def faultLayout (address : Int64) : WellFormedLayout (prog faultCode) where
  start := address
  instrSize := Encoding.width true
  instrSize_pos i := Nat.le_max_left _ _
  no_overflow := by
    change @Kraken.Program.size _ _ (prog faultCode) ⟨0, Encoding.width true, fun _ => Nat.le_max_left _ _⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

end GenericLace.Native.X64
