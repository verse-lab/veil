module

public import ConsistencyX64

open Kraken.X64

@[expose] public section

namespace PaxosVotes.X64

namespace Decoder

def reg (n : Nat) : Reg .W64 :=
  let regs : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi]
  .low (regs.getD (n % 8) .rax) .W64

def instr (op : Operation .W64) : Directive :=
  .instr (.regular .W64 .W64 op)

/-- Recognize a single leaf ending in RET. Only REX.W with no extension bits
and register-direct ModR/M are supported. The two AND immediates must be
nonnegative so that sign extension preserves their values. -/
def body : List UInt8 → Option Program
  | [0xc3] => some [instr .ret]
  | 0x48 :: 0x25 :: a :: b :: c :: d :: rest => do
    guard (d < 128)
    let n := a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))
    return instr (.and (.reg .rax) (.imm (.int64 (.ofNat n)))) :: (← body rest)
  | 0x48 :: op :: m :: rest => do
    guard (m ≥ 0xc0)
    let dst : Dst .W64 := .reg (reg m.toNat)
    let src : Operand .W64 := .reg (reg (m.toNat / 8))
    let ext := (m.toNat / 8) % 8
    match op with
    | 0x89 => return instr (.mov dst src) :: (← body rest)
    | 0x21 => return instr (.and dst src) :: (← body rest)
    | 0x09 => return instr (.or dst src) :: (← body rest)
    | 0xff =>
      guard (ext == 1)
      return instr (.dec dst) :: (← body rest)
    | 0xc1 =>
      let n :: more := rest | none
      guard (ext == 5)
      return instr (.shr dst (.imm8 (.int64 (.ofNat n.toNat)))) :: (← body more)
    | 0x83 =>
      let n :: more := rest | none
      guard (ext == 4 && n < 128)
      return instr (.and dst (.imm (.int64 (.ofNat n.toNat)))) :: (← body more)
    | _ => none
  | _ => none

end Decoder

/-- Decode the entire symbol payload and restore its zero-width entry label.
The correspondence between these opcode rules and hardware is trusted. -/
def decode (bytes : List UInt8) : Option Program := do
  return .label "paxos_consistency" :: (← Decoder.body bytes)

end PaxosVotes.X64
