module

public import Init

/-!
Expected little-endian encodings of the scalar action leaves. These are
handwritten tables. The kernel can compare them with literal bytes by reduction,
but their correspondence to the instruction semantics is a separate assumption.
-/

@[expose] public section

namespace ActionCodegen.Bytes

-- Construct the list directly so reduction never needs to traverse an append.
def le32 (n : Nat) (rest : List UInt8) : List UInt8 :=
  n.toUInt8 :: (n >>> 8).toUInt8 :: (n >>> 16).toUInt8 :: (n >>> 24).toUInt8 :: rest

def imm64 (x : BitVec 64) (rest : List UInt8) : List UInt8 :=
  le32 x.toNat (le32 (x.toNat >>> 32) rest)

def x86Tail : List UInt8 :=
  [0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff, -- mov $-1, %rdx
   0x48, 0x0f, 0x45, 0xc2,                  -- cmovne %rdx, %rax
   0xc3]                                    -- ret

/-- x86-64 leaf with four MOVABS instructions and a conditional move. -/
def x86_64 (g v w b : BitVec 64) : List UInt8 :=
  0x48 :: 0xb8 :: imm64 w (
  0x48 :: 0x21 :: 0xf8 ::
  0x48 :: 0xb9 :: imm64 b (
  0x48 :: 0x09 :: 0xc8 ::
  0x48 :: 0xb9 :: imm64 g (
  0x48 :: 0x21 :: 0xf9 ::
  0x48 :: 0xba :: imm64 v (
  0x48 :: 0x39 :: 0xd1 :: x86Tail)))) -- cmp %rdx, %rcx

/-- Select the sign-extended imm8 form where possible. With imm32, the
    accumulator opcodes omit the ModR/M byte used by opcode 0x81. -/
def aluImm (x : BitVec 64) (modRM op : UInt8) (rest : List UInt8) : List UInt8 :=
  if x.toNat < 128 then
    0x48 :: 0x83 :: modRM :: x.toNat.toUInt8 :: rest
  else if op.toNat = 0x81 then
    0x48 :: op :: modRM :: le32 x.toNat rest
  else
    0x48 :: op :: le32 x.toNat rest

/-- Compact x86-64 leaf for nonnegative literals below 2^31. -/
def short_x86_64 (g v w b : BitVec 64) : List UInt8 :=
  let ops := aluImm w 0xe0 0x25 <|  -- and w, %rax
             aluImm g 0xe1 0x81 <|  -- and g, %rcx
             aluImm b 0xc8 0x0d <|  -- or b, %rax
             aluImm v 0xf9 0x81 x86Tail -- cmp v, %rcx
  0x48 :: 0x89 :: 0xf8 :: 0x48 :: 0x89 :: 0xf9 :: ops

/-- MOVZ followed by MOVK at shifts 16, 32 and 48. -/
def loadWide (rd : Nat) (x : BitVec 64) (rest : List UInt8) : List UInt8 :=
  let word := fun (op hw : Nat) =>
    let imm := (x.toNat >>> (16 * hw)) % 0x10000
    -- The four fields occupy disjoint bits for x1 through x4.
    op + (hw <<< 21) + (imm <<< 5) + rd
  le32 (word 0xd2800000 0) <|
  le32 (word 0xf2800000 1) <|
  le32 (word 0xf2800000 2) <|
  le32 (word 0xf2800000 3) rest

/-- AArch64 leaf with four wide literal loads and a conditional select-invert. -/
def aarch64 (g v w b : BitVec 64) : List UInt8 :=
  loadWide 1 g <| loadWide 2 v <| loadWide 3 w <| loadWide 4 b <|
  le32 0x8a010001 <| -- and x1, x0, x1
  le32 0x8a030000 <| -- and x0, x0, x3
  le32 0xaa040000 <| -- orr x0, x0, x4
  le32 0xeb02003f <| -- cmp x1, x2
  le32 0xda9f0000 <| -- csinv x0, x0, xzr, eq
  le32 0xd65f03c0 [] -- ret

end ActionCodegen.Bytes
