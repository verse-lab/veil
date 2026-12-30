module

public import EncodingX64

/-!
Extra encodings used by the linked System V Lasso pass. Calls use a
signed rel32 from the end of the instruction. The frame pointer in r12
and saved registers on rsp need a SIB byte even without an index.
The large fields of the pass record need a full disp32.
-/

@[expose] public section

namespace GenericLasso.Interned.X64

open Kraken.X64 GenericLace.Native.X64.Encoding

namespace PassEncoding

/-- Only unindexed, nonnegative displacements. The caller first tries
the existing encoder, including its indexed address forms. -/
def memory (opcode : UInt8) (r base : Reg64) (off : Int64) : Option (List UInt8) := do
  let d := off.toBitVec.toNat
  guard (d < 2^31)
  let b := reg base
  let rm := b % 8
  let rex := 0x48 + (reg r / 8) * 4 + b / 8
  let sib : List UInt8 := if rm == 4 then [0x24] else []
  let mode := if d == 0 && rm != 5 then 0 else if d < 128 then 1 else 2
  let disp := if mode == 0 then [] else if mode == 1 then [d.toUInt8] else le32 d
  let modrm := mode * 64 + (reg r % 8) * 8 + rm
  return [rex.toUInt8, opcode, modrm.toUInt8] ++ sib ++ disp

def extra (labels : List (String × Nat)) (endPC : Nat) :
    Operation .W64 → Option (List UInt8)
  | .call (.rel (.sub (.label label) .after_current_instruction)) => do
    let dest ← labels.lookup label
    let delta := (dest : Int) - endPC
    guard (-2^31 ≤ delta ∧ delta < 2^31)
    return 0xe8 :: le32 (delta % 2^32).toNat
  | .mov (.reg (.low r _)) (.regOrMem (.mem ⟨some (.reg b), none, .int64 d⟩)) =>
    memory 0x8b r b d
  | .mov (.mem ⟨some (.reg b), none, .int64 d⟩) (.regOrMem (.reg (.low r _))) =>
    memory 0x89 r b d
  | _ => none

def emit (labels : List (String × Nat)) (sizes : Nat → Nat) :
    Program → Nat → Nat → Option (List UInt8)
  | [], _, _ => some []
  | .label _ :: ds, i, pc => emit labels sizes ds (i+1) pc
  | .instr (.regular .W64 .W64 op) :: ds, i, pc => do
    let width := sizes i
    let endPC := pc + width
    let bytes ← instruction labels endPC width op <|> extra labels endPC op
    guard (bytes.length == width)
    return bytes ++ (← emit labels sizes ds (i+1) endPC)
  | _ :: _, _, _ => none

end PassEncoding

def encoding (p : Program) [l : Kraken.Layout p] : Option (List UInt8) :=
  PassEncoding.emit (positions l.instrSize p 0 0) l.instrSize p 0 0

end GenericLasso.Interned.X64
