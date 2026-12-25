module

public import Kraken.AArch64.Syntax

/-!
Partial decoder for little-endian AArch64 scalar instructions. The opcode masks
and field interpretations are trusted. A successful reduction relates concrete
bytes to a Kraken program independently of how those bytes were produced.
-/

@[expose] public section

namespace LaceSpec.Binary.Arm64

-- These instruction forms interpret register 31 as XZR.
def reg (n : Nat) : RegOrZr .W64 :=
  let regs : List (RegOrZr .W64) :=
    [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11,
     .X12, .X13, .X14, .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22,
     .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30]
  regs.getD (n % 32) .XZR

/-- Decode one 32-bit instruction. Only 64-bit register forms are supported. -/
def instruction (word : Nat) : Option (Operation .W64) := do
  let rd := reg word
  let rn := reg (word >>> 5)
  let rm := reg (word >>> 16)
  -- Move-wide instructions encode a halfword index in bits 22:21.
  let wide := word &&& 0xff800000
  if wide = 0xd2800000 ∨ wide = 0xf2800000 then
    let imm := ConstExpr.int64 (Int64.ofBitVec (BitVec.ofNat 64 ((word >>> 5) % 65536)))
    let shift : MovShift .W64 := match (word >>> 21) % 4 with
      | 0 => .LSL0 | 1 => .LSL16 | 2 => .LSL32 | _ => .LSL48
    return if wide = 0xd2800000 then .MOVZ rd imm shift else .MOVK rd imm shift
  -- Unshifted register forms. CMP is SUBS with XZR as its destination.
  let op := word &&& 0xffe0fc00
  if op = 0xeb000000 then return .SUBS_s rd rn ⟨rm, 0, .LSL⟩
  if op = 0x8a000000 then return .AND_s rd rn ⟨rm, 0, .LSL⟩
  if op = 0xaa000000 then return .ORR_s rd rn ⟨rm, 0, .LSL⟩
  if word &&& 0xfffffc1f = 0xd65f0000 then return .RET rn
  -- CSET is CSINC with two zero registers and the inverse condition.
  -- Leave condition 0xf unsupported.
  let conds : List CondCode := [.EQ, .NE, .CS, .CC, .MI, .PL, .VS, .VC,
                                .HI, .LS, .GE, .LT, .GT, .LE, .AL]
  let cc ← conds[(word >>> 12) % 16]?
  let sel := word &&& 0xffe00c00
  if sel = 0x9a800000 then return .CSEL rd rn rm cc
  if sel = 0x9a800400 then return .CSINC rd rn rm cc
  if sel = 0xda800000 then return .CSINV rd rn rm cc
  none

def body : List UInt8 → Option (Program × List Nat)
  | [] => some ([], [])
  | a :: b :: c :: d :: rest => do
    let word := a.toNat + (b.toNat <<< 8) + (c.toNat <<< 16) + (d.toNat <<< 24)
    let op ← instruction word
    let (tail, sizes) ← body rest
    return (.instr ⟨.W64, op⟩ :: tail, 4 :: sizes)
  | _ => none

/-- Decode a complete nonempty instruction stream, naming its entry `lace`.
    There is no size entry for the synthetic label. -/
def decode (code : List UInt8) : Option (Program × List Nat) := do
  if code.isEmpty then none else
    let (instructions, sizes) ← body code
    return (.label "lace" :: instructions, sizes)

end LaceSpec.Binary.Arm64
