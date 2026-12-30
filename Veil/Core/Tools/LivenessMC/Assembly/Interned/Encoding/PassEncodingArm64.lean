module

public import EncodingArm64

/-!
The linked AAPCS64 Lasso pass also uses BL to its component routines.
As for B, the signed label distance is measured in instruction words
from the current instruction.
-/

@[expose] public section

namespace GenericLasso.Interned.Arm64

open Kraken.AArch64 GenericLace.Native.Arm64.Encoding

namespace PassEncoding

def instruction (p : Program) (pc : Nat) : Operation .W64 → Option Nat
  | .BL (.label label) => do return 0x94000000 + (← branch p pc 26 label)
  | op => word p pc op

def emit (p : Program) : Program → Nat → Option (List UInt8)
  | [], _ => some []
  | .label _ :: ds, pc => emit p ds pc
  | .instr ⟨.W64, op⟩ :: ds, pc => do
    let x ← instruction p pc op
    return x.toUInt8 :: (x / 2^8).toUInt8 :: (x / 2^16).toUInt8 ::
      (x / 2^24).toUInt8 :: (← emit p ds (pc + 1))
  | _, _ => none

end PassEncoding

def encoding (p : Program) : Option (List UInt8) :=
  if (Kraken.Program.labels p).Nodup then PassEncoding.emit p p 0 else none

end GenericLasso.Interned.Arm64
