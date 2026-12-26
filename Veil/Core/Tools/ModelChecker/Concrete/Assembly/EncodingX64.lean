module

public import CodeX64

/-!
Trusted AT&T x86-64 encoding for linked Lace routines. Only the addressing
modes, immediate ranges and branch sizes below are accepted. Each instruction
is checked against the size used by Kraken. Labels consume no bytes.
-/

@[expose] public section

namespace GenericLace.Native.X64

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

/-- REX.W, opcode, ModR/M, optional SIB and optional positive disp8 or disp32. -/
def modRM (op : UInt8) (r : Nat) (dst : RegOrMem .W64) : Option (List UInt8) := do
  let rex := 0x48 + (r / 8) * 4
  let middle := (r % 8) * 8
  match dst with
  | .reg (.low rd _) =>
    let d := reg rd
    return [(rex + d / 8).toUInt8, op, (0xc0 + middle + d % 8).toUInt8]
  | .mem ⟨some (.reg base), idx, .int64 disp⟩ =>
    let b := reg base
    let d := disp.toBitVec.toNat
    guard (d < 2^31 && (d != 0 || b % 8 != 5))
    let middle := if d == 0 then middle else middle + (if d < 128 then 0x40 else 0x80)
    let suffix := if d == 0 then [] else if d < 128 then [d.toUInt8] else le32 d
    let rex := rex + b / 8
    match idx with
    | none =>
      guard (b % 8 != 4)
      return [rex.toUInt8, op, (middle + b % 8).toUInt8] ++ suffix
    | some ⟨index, scale⟩ =>
      let i := reg index
      guard (i != 4)
      let scaleBits ← match scale with
        | .W8 => some 0
        | .W64 => some 192
        | _ => none
      return [(rex + 2 * (i / 8)).toUInt8, op, (middle + 4).toUInt8,
        (scaleBits + 8 * (i % 8) + b % 8).toUInt8] ++ suffix
  | _ => none

def alu (opcode : UInt8) (ext : Nat) (dst : RegOrMem .W64) (src : Operand .W64) :
    Option (List UInt8) := do
  match src with
  | .regOrMem (.reg (.low r _)) => modRM opcode (reg r) dst
  | .imm (.int64 x) =>
    let n := x.toBitVec.toNat
    if n < 128 then return (← modRM 0x83 ext dst) ++ [n.toUInt8]
    guard (n < 2^31)
    if let .reg (.low .rax _) := dst then return 0x48 :: (opcode + 4) :: le32 n
    return (← modRM 0x81 ext dst) ++ le32 n
  | _ => none

def branch (op : UInt8) (label : String) (labels : List (String × Nat))
    (endPC width : Nat) : Option (List UInt8) := do
  let target ← labels.lookup label
  let offset := (target : Int) - endPC
  if width == 2 then
    guard (op != 0xe8)
    guard (-128 ≤ offset ∧ offset < 128)
    return [op, (offset % 256).toNat.toUInt8]
  guard (-2^31 ≤ offset ∧ offset < 2^31)
  let rel32 := le32 (offset % 2^32).toNat
  if op == 0xeb || op == 0xe8 then
    guard (width == 5)
    return (if op == 0xe8 then 0xe8 else 0xe9) :: rel32
  guard (width == 6)
  return 0x0f :: (op + 0x10) :: rel32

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
  | .shl dst (.imm8 (.int64 x)) => do
    guard (x.toBitVec.toNat < 256)
    return (← modRM 0xc1 4 dst) ++ [x.toBitVec.toNat.toUInt8]
  | .shr dst (.imm8 (.int64 x)) => do
    if x.toBitVec.toNat == 1 then return ← modRM 0xd1 5 dst
    guard (x.toBitVec.toNat < 256)
    return (← modRM 0xc1 5 dst) ++ [x.toBitVec.toNat.toUInt8]
  | .jcc .z l => branch 0x74 l labels endPC width
  | .jcc .nz l => branch 0x75 l labels endPC width
  | .jcc .s l => branch 0x78 l labels endPC width
  | .jmp (.rel (.sub (.label l) .after_current_instruction)) => branch 0xeb l labels endPC width
  | .call (.rel (.sub (.label l) .after_current_instruction)) => branch 0xe8 l labels endPC width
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

end Encoding

def encoding (p : Program) [l : Kraken.Layout p] : Option (List UInt8) :=
  Encoding.encode (Encoding.positions l.instrSize p 0 0) l.instrSize p 0 0

end GenericLace.Native.X64
