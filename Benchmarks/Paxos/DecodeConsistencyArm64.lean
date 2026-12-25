module

public import ConsistencyArm64

/-!
Partial AArch64 decoder for the register-only consistency checker. The
instruction fields are interpreted independently of the Kraken quotation.
Matching a decoded file against the quotation checks every instruction.
The opcode definitions and correspondence to hardware remain trusted.
-/

@[expose] public section

namespace PaxosVotes.Arm64

def dataRegister (n : Nat) : Option XReg :=
  match n % 32 with
  | 0 => some .X0
  | 1 => some .X1
  | 2 => some .X2
  | _ => none

/-- Decode a 64-bit scalar operation. Apart from RET X30, the leaf uses
    only X0, X1 and X2. All other register encodings fail. -/
def decodeWord (word : Nat) : Option (Operation .W64) := do
  guard (word < 2 ^ 32)
  if word == 0xd65f03c0 then return .RET XReg.X30
  let rd ← dataRegister word
  let rn ← dataRegister (word >>> 5)
  -- SUB immediate, no shift.
  if word &&& 0xffc00000 == 0xd1000000 then
    return .SUB_e rd rn (Int64.ofNat ((word >>> 10) % 4096))
  let amount := (word >>> 10) % 64
  -- AND immediate with N=1 and immr=0 encodes imms+1 low ones.
  if word &&& 0xffff0000 == 0x92400000 then
    guard (amount < 63)
    return .AND_i rd rn (.int64 (Int64.ofNat ((1 <<< (amount + 1)) - 1)))
  let rm ← dataRegister (word >>> 16)
  let shift ← match (word >>> 22) % 4 with
    | 0 => some ShiftType.LSL
    | 1 => some ShiftType.LSR
    | _ => none
  let operand : ShiftRegExpr .W64 := ⟨rm, Int64.ofNat amount, shift⟩
  match word &&& 0xff200000 with
  | 0x8a000000 => return .AND_s rd rn operand
  | 0xaa000000 => return .ORR_s rd rn operand
  | _ => none

def decodeBody : List UInt8 → Option Program
  | [] => some []
  | a :: b :: c :: d :: rest => do
    let word := a.toNat + (b.toNat <<< 8) + (c.toNat <<< 16) + (d.toNat <<< 24)
    let op ← decodeWord word
    return .instr ⟨.W64, op⟩ :: (← decodeBody rest)
  | _ => none

/-- Read the whole little-endian function body. The entry label takes zero bytes. -/
def decode (bytes : List UInt8) : Option Program := do
  guard (!bytes.isEmpty)
  return .label "paxos_consistency" :: (← decodeBody bytes)

end PaxosVotes.Arm64
