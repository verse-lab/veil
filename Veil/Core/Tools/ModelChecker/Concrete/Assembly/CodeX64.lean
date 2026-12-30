module

public import Protocol
import Kraken.X64.Parser
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV

@[expose] public section

namespace GenericLace.Native.X64

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.SysV

/-- System V arguments are fuel, queue, marker table, initial-key
array and array length. The queue pointer divides the initial-state
prefix from the storage for newly discovered keys.
The provider is appended at lace_next. Its two inputs are r9 and r10.
It jumps back to lace_accept with its output in rax.
On first discovery, record the remaining root count or the parent
key and success position. Return the verdict in rax and the failing
key in rdx (zero for every other outcome). -/
def fixed : Program := ⸨prog|
lace:
  movq %rcx, %r9
  movq %r8, %r10
  movq %rsi, %rcx
  movq $2, %r8
lace_seed:
  cmpq $0, %r10
  jz lace_loop
  movq (%r9), %rax
  movq (%rdx,%rax), %r11
  cmpq $0, %r11
  jnz lace_advance
  movq %r10, (%rdx,%rax)
  subq $8, %rsi
  movq %rax, (%rsi)
  addq $1, %r8
lace_advance:
  addq $8, %r9
  subq $1, %r10
  jmp lace_seed
lace_loop:
  movq $0, %rax
  cmpq $0, %rdi
  jz lace_done
  movq %r8, %rax
  cmpq %rcx, %rsi
  jz lace_done
  subq $1, %rdi
  movq (%rsi), %r9
  addq $8, %rsi
  movq $0, %r10
  jmp lace_next
lace_accept:
  cmpq $0, %rax
  jz lace_loop
  cmpq $1, %rax
  jz lace_fail
  movq (%rdx,%rax), %r11
  cmpq $0, %r11
  jnz lace_skip
  movq %r9, %r11
  shlq $24, %r11
  addq %r10, %r11
  movq %r11, (%rdx,%rax)
  movq %rax, (%rcx)
  addq $8, %rcx
  addq $1, %r8
lace_skip:
  addq $1, %r10
  jmp lace_next
lace_fail:
  movq %r9, %rdx
  jmp lace_return
lace_done:
  xorq %rdx, %rdx
lace_return:
  ret
lace_next:⸩

def prog (provider : Program) := fixed ++ provider
variable (provider : Program) [WellFormedLayout (prog provider)]

/-- The caller owns a zeroed arena and an arbitrary disjoint frame. -/
abbrev Inputs (keys roots : List W) (fuel head base ptr : W) (R : Mem 64 → Prop)
    (ra : Int64) (t : MachineData) : Prop :=
  SysV.Call 0 (InputsMem base head ptr keys roots R) ra t ∧
  SysV.ArgU64 t fuel ∧ t.regs.rsi.toBitVec = head ∧
  t.regs.rdx.toBitVec = base ∧ t.regs.rcx.toBitVec = ptr ∧
  t.regs.r8.toBitVec = BitVec.ofNat 64 roots.length

abbrev frame (orig t : MachineData) : Prop :=
  t.regs.rsp = orig.regs.rsp ∧ t.df = orig.df ∧ SysV.SavedRegs orig t

abbrev regs (v : V) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = v.fuel ∧ t.regs.rsi.toBitVec = v.head ∧
  t.regs.rdx.toBitVec = v.base ∧ t.regs.rcx.toBitVec = v.tail ∧
  t.regs.r8.toBitVec = v.count

def driver (orig : MachineData) : Driver (Kraken.MachineState MachineData) where
  step := step1 (prog provider).toExecutable
  entry f h b p n m s := s.pc = (prog provider).toExecutable.addrOf 0 ∧
    s.data.dmem = m ∧ frame orig s.data ∧
    s.data.regs.rdi.toBitVec = f ∧ s.data.regs.rsi.toBitVec = h ∧
    s.data.regs.rdx.toBitVec = b ∧ s.data.regs.rcx.toBitVec = p ∧
    s.data.regs.r8.toBitVec = n
  seed v p n m s := s.pc = (prog provider).toExecutable.addrOf 5 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
    s.data.regs.r9.toBitVec = p ∧ s.data.regs.r10.toBitVec = n
  loop v m s := s.pc = (prog provider).toExecutable.addrOf 20 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data
  ask v k i m s := s.pc = (prog provider).toExecutable.addrOf 57 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
    s.data.regs.r9.toBitVec = k ∧ s.data.regs.r10.toBitVec = i
  accept v k i x m s := s.pc = (prog provider).toExecutable.addrOf 32 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
    s.data.regs.r9.toBitVec = k ∧ s.data.regs.r10.toBitVec = i ∧ s.data.regs.rax.toBitVec = x
  exit x bad m s := s.pc = (prog provider).toExecutable.addrOf 55 ∧
    s.data.dmem = m ∧ frame orig s.data ∧ s.data.regs.rax.toBitVec = x ∧
    s.data.regs.rdx.toBitVec = bad

end GenericLace.Native.X64
