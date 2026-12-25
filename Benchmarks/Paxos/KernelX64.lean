module

import Kraken.Tactics
import Kraken.X64.Parser
public import Kraken.X64.OmniSemantics

/-!
The six register instructions that finish constructing a successor in the
four-ballot x86-64 loop. The check script compares an assembly of this
fragment with the linked bytes in run_worker and with codeBytes. Lean
checks those literals against a partial decoder. ELF extraction and the
decoder's correspondence to hardware are trusted. Setup loads, the
subsequent BLSR and the store of the entry are outside the proof.
-/

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser

@[expose] public section

namespace PaxosKernel.X64

def block : Program := ⸨prog|
  orq %r12, %r14
  shlq $36, %r15
  movl %r9d, %ecx
  incl %r9d
  addl $2, %r13d
  addq %r14, %r15⸩

/-- Instructions grouped by their actual widths in the linked loop. -/
def codeBytes : List (List UInt8) := [
  [0x4d, 0x09, 0xe6],
  [0x49, 0xc1, 0xe7, 0x24],
  [0x44, 0x89, 0xc9],
  [0x41, 0xff, 0xc1],
  [0x41, 0x83, 0xc5, 0x02],
  [0x4d, 0x01, 0xf7]]

def register (extended : Bool) (n : Nat) : Reg64 :=
  let regs : List Reg64 := if extended then
    [.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  else [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi]
  regs.getD (n % 8) .rax

/-- Register-direct ModR/M with the REX prefixes used here. For immediate
ADD, accept only positive signed bytes and zero to avoid sign extension. -/
def decode (bytes : List UInt8) : Option Directive := do
  let rex :: op :: m :: tail := bytes | none
  guard (m ≥ 0xc0)
  let r := register (rex.toNat.testBit 2) (m.toNat / 8)
  let rm := register (rex.toNat.testBit 0) m.toNat
  let dst (w : Width) : Dst w := .reg (.low rm w)
  let src (w : Width) : Operand w := .reg (.low r w)
  let ext := (m.toNat / 8) % 8
  match rex, op, tail with
  | 0x4d, 0x09, [] => return .instr (.regular .W64 .W64 (.or (dst _) (src _)))
  | 0x4d, 0x01, [] => return .instr (.regular .W64 .W64 (.add (dst _) (src _)))
  | 0x44, 0x89, [] => return .instr (.regular .W64 .W32 (.mov (dst _) (src _)))
  | 0x41, 0xff, [] =>
    guard (ext == 0)
    return .instr (.regular .W64 .W32 (.inc (dst _)))
  | 0x49, 0xc1, [n] =>
    guard (ext == 4)
    return .instr (.regular .W64 .W64 (.shl (dst _) (.imm8 (.int64 (.ofNat n.toNat)))))
  | 0x41, 0x83, [n] =>
    guard (ext == 0 && n < 128)
    return .instr (.regular .W64 .W32 (.add (dst _) (.imm (.int64 (.ofNat n.toNat)))))
  | _, _, _ => none

@[instance_reducible] def placement (pc : Int64) : WellFormedLayout block where
  start := pc
  instrSize i := if i = 1 ∨ i = 4 then 4 else 3
  instrSize_pos i := by split <;> decide
  no_overflow := by
    simp [block, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
  unique_labels := by decide +kernel

theorem widths (pc : Int64) :
    block.mapIdx (fun i _ => (placement pc).instrSize i) = codeBytes.map List.length := by
  rfl

/-- The mask update and packed-key delta in discovery.h. -/
def successor (entry keep set enabled unlessEnabled : BitVec 64) (delta : BitVec 32) :=
  ((entry &&& keep) ||| set ||| (~~~enabled &&& unlessEnabled)) +
    (delta.setWidth 64 <<< 36)

variable (entry keep set enabled unlessEnabled : BitVec 64) (delta size : BitVec 32)

/-- R14 and R12 already contain the two mask terms. R15 holds the
precomputed delta. The output buffer length and its double are in R9/R13. -/
def ready (s : MachineData) : Prop :=
  s.regs.r14.toBitVec = ((entry &&& keep) ||| set) ∧
  s.regs.r12.toBitVec = (~~~enabled &&& unlessEnabled) ∧
  s.regs.r15.toBitVec = delta.setWidth 64 ∧
  s.regs.r9.toBitVec = size.setWidth 64 ∧
  s.regs.r13.toBitVec = (size + size).setWidth 64

def updated (s t : MachineData) : Prop :=
  t.regs.r15.toBitVec = successor entry keep set enabled unlessEnabled delta ∧
  t.regs.rcx.toBitVec = size.setWidth 64 ∧
  t.regs.r9.toBitVec = (size + 1).setWidth 64 ∧
  t.regs.r13.toBitVec = ((size + 1) + (size + 1)).setWidth 64 ∧
  t.dmem = s.dmem

theorem correct [WellFormedLayout block] :
    FragmentSpec block (ready entry keep set enabled unlessEnabled delta size)
      (updated entry keep set enabled unlessEnabled delta size) := by
  rintro s ⟨h14, h12, h15, h9, h13⟩
  kprologue block with s
  dsimp only at h14 h12 h15 h9 h13
  sym => kstep; tactic =>
  rename_i count
  have shift : count = 36 := rfl
  simp only [shift, show 36 < 64 by decide, show (36 == (0 : Nat)) = false by decide,
    show (36 == (1 : Nat)) = false by decide, Bool.false_eq_true, ite_true, ite_false]
  intro af oflag
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, h14, h12, h15, h9, h13, successor]
  · change BitVec.setWidth 64 (BitVec.ofNat 32 r9.toBitVec.toNat) = _
    rw [h9, BitVec.ofNat_toNat]
    simp
  · simp
  · simp
    grind

theorem worker_bytes_correct :
    ∃ p, codeBytes.mapM decode = some p ∧
      ∀ [WellFormedLayout p], FragmentSpec p
        (ready entry keep set enabled unlessEnabled delta size)
        (updated entry keep set enabled unlessEnabled delta size) :=
  ⟨block, by rfl, fun [_] => correct entry keep set enabled unlessEnabled delta size⟩

end PaxosKernel.X64

#print axioms PaxosKernel.X64.worker_bytes_correct
