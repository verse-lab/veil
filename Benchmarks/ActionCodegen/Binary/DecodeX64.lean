module

public import Kraken.X64.Parser

/-!
A partial register-only decoder for x86-64 long mode. The opcode and register
tables are handwritten. Reduction checks the entire byte stream against this
decoder. Its correspondence to hardware decoding remains a trust assumption.
-/

@[expose] public section

namespace LaceSpec.Binary.X64

open Kraken.X64 Kraken.X64.Parser

namespace Internal

-- Three-bit register numbers, without REX.R or REX.B extensions.
def reg (n : Nat) : Reg64 :=
  match n % 8 with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | _ => .rdi

def le32 (a b c d : UInt8) : Nat :=
  a.toNat + (b.toNat <<< 8) + (c.toNat <<< 16) + (d.toNat <<< 24)

abbrev Result := Option (Program × List Nat)

def emit (n : Nat) (i : Instr) (rest : Result) : Result := do
  let (p, sizes) ← rest
  return (.instr i :: p, n :: sizes)

-- Only ModR/M mode 11 denotes two registers. The opcode selects their roles.
def modRM (n : Nat) (w : Width) (m : UInt8)
    (op : Reg w → Reg w → Instr) (rest : Result) : Result :=
  if m.toNat < 0xc0 then none
  else emit n (op (.low (reg (m.toNat / 8)) w) (.low (reg m.toNat) w)) rest

def instructions : List UInt8 → Result
  | [] => some ([], [])
  | 0xc3 :: bs => emit 1 ⸨instr| ret ⸩ (instructions bs)
  | 0x31 :: m :: bs =>
    modRM 2 .W32 m (fun r rm => ⸨instr| xorl %❰r❱, %❰rm❱ ⸩) (instructions bs)
  | 0x48 :: 0x39 :: m :: bs =>
    modRM 3 .W64 m (fun r rm => ⸨instr| cmpq %❰r❱, %❰rm❱ ⸩) (instructions bs)
  | 0x48 :: 0x89 :: m :: bs =>
    modRM 3 .W64 m (fun r rm => ⸨instr| movq %❰r❱, %❰rm❱ ⸩) (instructions bs)
  | 0x48 :: 0x0f :: 0x43 :: m :: bs =>
    modRM 4 .W64 m (fun r rm => ⸨instr| cmovae %❰rm❱, %❰r❱ ⸩) (instructions bs)
  | 0x0f :: 0x93 :: m :: bs =>
    -- Accept only AL, CL, DL and BL, with a zero ModR/M reg field.
    if 0xc0 ≤ m.toNat ∧ m.toNat < 0xc4 then
      let dst : Reg .W8 := .low (reg m.toNat) .W8
      emit 3 ⸨instr| setae %❰dst❱ ⸩ (instructions bs)
    else none
  | 0x48 :: op :: a :: b :: c :: d :: e :: f :: g :: h :: bs =>
    if 0xb8 ≤ op.toNat ∧ op.toNat ≤ 0xbf then
      let dst : Reg .W64 := .low (reg op.toNat) .W64
      let imm := BitVec.ofNat 64 (le32 a b c d + (le32 e f g h <<< 32))
      emit 10 ⸨instr| movabsq $❰.int64 (.ofBitVec imm)❱, %❰dst❱ ⸩ (instructions bs)
    else none
  | _ => none

end Internal

/-- Decode a nonempty stream, returning instruction lengths in order. The synthetic
    entry label occupies no bytes and has no element in the length list. -/
def decode (code : List UInt8) : Option (Program × List Nat) := do
  guard (!code.isEmpty)
  let (p, sizes) ← Internal.instructions code
  return (.label "lace" :: p, sizes)

end LaceSpec.Binary.X64
