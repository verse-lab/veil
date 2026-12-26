module

public import Protocol
import Kraken.AArch64.Parser
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser

@[expose] public section

namespace GenericLace.Native.Arm64

/-- AAPCS64 arguments are fuel, queue boundary, marker table, initial-key
array and its length. Store the remaining count for each new root and
the parent key with the success index for each newly discovered child.
Return the verdict in x0 and the failing key (zero otherwise) in x1.
The provider is appended at lace_next. Its two inputs are x5 and x6.
It jumps back to lace_accept with its output in x7. -/
def fixed : Program := ⸨prog|
lace:
  mov x5, x3
  mov x6, x4
  mov x3, x1
  mov x4, #2
lace_seed:
  cbz x6, lace_loop
  ldr x7, [x5]
  ldr x8, [x2, x7]
  cbnz x8, lace_advance
  str x6, [x2, x7]
  sub x1, x1, #8
  str x7, [x1]
  add x4, x4, #1
lace_advance:
  add x5, x5, #8
  sub x6, x6, #1
  b lace_seed
lace_loop:
  cbz x0, lace_done
  eor x8, x1, x3
  cbz x8, lace_empty
  sub x0, x0, #1
  ldr x5, [x1]
  add x1, x1, #8
  mov x6, #0
  b lace_next
lace_empty:
  mov x0, x4
lace_done:
  mov x1, #0
lace_return:
  ret
lace_accept:
  cbz x7, lace_loop
  eor x8, x7, #1
  cbz x8, lace_failed
  ldr x8, [x2, x7]
  cbnz x8, lace_skip
  add x8, x6, x5, lsl #24
  str x8, [x2, x7]
  str x7, [x3]
  add x3, x3, #8
  add x4, x4, #1
lace_skip:
  add x6, x6, #1
  b lace_next
lace_failed:
  mov x0, #1
  mov x1, x5
  b lace_return
lace_next:⸩

def prog (provider : Program) := fixed ++ provider
variable (provider : Program) [WellFormedLayout (prog provider)]

/-- The caller supplies the initial keys in enumeration order and a zeroed arena. -/
abbrev Inputs (keys roots : List W) (fuel head base ptr : W) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) : Prop :=
  AAPCS64.Call 0 (InputsMem base head ptr keys roots R) ra t ∧
  AAPCS64.ArgU64 t fuel ∧ t.regs.X1.toBitVec = head ∧
  t.regs.X2.toBitVec = base ∧ t.regs.X3.toBitVec = ptr ∧
  t.regs.X4.toBitVec = BitVec.ofNat 64 roots.length

abbrev frame (orig t : MachineData) : Prop :=
  t.regs.SP = orig.regs.SP ∧ t.regs.X30 = orig.regs.X30 ∧ AAPCS64.SavedRegs orig t

abbrev regs (v : V) (t : MachineData) : Prop :=
  t.regs.X0.toBitVec = v.fuel ∧ t.regs.X1.toBitVec = v.head ∧
  t.regs.X2.toBitVec = v.base ∧ t.regs.X3.toBitVec = v.tail ∧
  t.regs.X4.toBitVec = v.count

/-- Arguments to addrOf count directives, including labels. The link register and
SP must survive all calls into the provider. -/
def driver (orig : MachineData) : Driver (Kraken.MachineState MachineData) where
  step := step1 (prog provider).toExecutable
  entry f h b p n m s := s.pc = (prog provider).toExecutable.addrOf 0 ∧
    s.data.dmem = m ∧ frame orig s.data ∧
    s.data.regs.X0.toBitVec = f ∧ s.data.regs.X1.toBitVec = h ∧
    s.data.regs.X2.toBitVec = b ∧ s.data.regs.X3.toBitVec = p ∧ s.data.regs.X4.toBitVec = n
  seed v p n m s := s.pc = (prog provider).toExecutable.addrOf 5 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
    s.data.regs.X5.toBitVec = p ∧ s.data.regs.X6.toBitVec = n
  loop v m s := s.pc = (prog provider).toExecutable.addrOf 18 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data
  ask v k i m s := s.pc = (prog provider).toExecutable.addrOf 51 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
    s.data.regs.X5.toBitVec = k ∧ s.data.regs.X6.toBitVec = i
  accept v k i x m s := s.pc = (prog provider).toExecutable.addrOf 33 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
    s.data.regs.X5.toBitVec = k ∧ s.data.regs.X6.toBitVec = i ∧ s.data.regs.X7.toBitVec = x
  exit x bad m s := s.pc = (prog provider).toExecutable.addrOf 31 ∧
    s.data.dmem = m ∧ frame orig s.data ∧
    s.data.regs.X0.toBitVec = x ∧ s.data.regs.X1.toBitVec = bad

end GenericLace.Native.Arm64
