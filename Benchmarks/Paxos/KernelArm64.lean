module

public import Kraken.AArch64.OmniSemantics
import Kraken.AArch64.Parser
import Kraken.Tactics

/-!
Straight-line code inside the four-ballot ARM64 worker, after its table
loads and capacity check, immediately before the store to the next range.
The result holds for every register file and memory. It assumes no facts
about the event table. The choice of event, the table contents, the store,
the surrounding loop and thread synchronization are outside this proof.

check-block-arm64.py compares the instruction words to the linked executable
and to Clang's assembly of the quotation. The ELF extraction and the
correspondence of the partial decoder to hardware remain trusted.
-/

open Kraken (WellFormedLayout)
open Kraken.AArch64.Parser

@[expose] public section

namespace PaxosArm64

def block : Program := ⸨prog|
  and x8, x13, x27
  and x9, x28, x23
  add w25, w25, #2
  orr x8, x8, x21
  orr x8, x8, x9
  sub x9, x24, #1
  add x10, x8, x19, lsl #36
  add w8, w22, #1
  ands x24, x9, x24⸩

/-- Use the linked block's address and the AArch64 instruction width. -/
@[instance_reducible] def placement (pc : Int64) : WellFormedLayout block where
  start := pc
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by
    simp [block, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
  unique_labels := by decide +kernel

/-- Little-endian AArch64 instruction words from the linked run_worker. -/
def codeWords : List Nat := [
  0x8a1b01a8, 0x8a170389, 0x11000b39, 0xaa150108, 0xaa090108,
  0xd1000709, 0x8b13910a, 0x110006c8, 0xea180138]

def generalRegister (n : Nat) : Option XReg :=
  let regs : List XReg :=
    [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14,
     .X15, .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27,
     .X28, .X29, .X30]
  regs[n % 32]?

/-- Only the instruction forms used here. Reject SP and zero-register encodings. -/
def decodeWord (w : Nat) : Option Directive := do
  guard (w < 2 ^ 32)
  let rd ← generalRegister w
  let rn ← generalRegister (w >>> 5)
  let imm := Int64.ofNat ((w >>> 10) % 4096)
  match w &&& 0xffc00000 with
  | 0x11000000 => return .instr ⟨.W32, .ADD_e rd rn imm⟩
  | 0xd1000000 => return .instr ⟨.W64, .SUB_e rd rn imm⟩
  | _ => pure ()
  let rm ← generalRegister (w >>> 16)
  let shifted : ShiftRegExpr .W64 := ⟨rm, Int64.ofNat ((w >>> 10) % 64), .LSL⟩
  match w &&& 0xffe00000 with
  | 0x8a000000 => return .instr ⟨.W64, .AND_s rd rn shifted⟩
  | 0xaa000000 => return .instr ⟨.W64, .ORR_s rd rn shifted⟩
  | 0x8b000000 => return .instr ⟨.W64, .ADD_s rd rn shifted⟩
  | 0xea000000 => return .instr ⟨.W64, .ANDS_s rd rn shifted⟩
  | _ => none

abbrev Word := BitVec 64

/-- The worker's successor equation. In discovery.h, the table masks preserve
    the high 28 bits and the precomputed delta increments those bits. -/
def successor (entry enabled keep setBits unlessEnabled delta : Word) : Word :=
  ((entry &&& keep) ||| setBits ||| (~~~enabled &&& unlessEnabled)) + (delta <<< 36)

def clearFirst (pending : Word) : Word := pending &&& (pending - 1)

/-- X27 is the parent entry. X23 contains the complement of the enabled
    event mask. X13, X21, X28 and X19 hold the event's table values.
    X24 contains pending discoveries in least-significant-bit first order. -/
def workerStep (before after : MachineData) : Prop :=
  let r := before.regs
  let pending := clearFirst r.X24.toBitVec
  after.regs.X10.toBitVec =
    successor r.X27.toBitVec (~~~r.X23.toBitVec) r.X13.toBitVec r.X21.toBitVec
      r.X28.toBitVec r.X19.toBitVec ∧
  after.regs.X24.toBitVec = pending ∧
  after.status.z = (pending == 0) ∧
  after.regs.X8.toBitVec = (r.X22.toBitVec.extractLsb' 0 32 + 1).zeroExtend 64 ∧
  after.regs.X25.toBitVec = (r.X25.toBitVec.extractLsb' 0 32 + 2).zeroExtend 64 ∧
  after.dmem = before.dmem

theorem successor_correct [WellFormedLayout block] :
    FragmentSpec block (fun _ => True) workerStep := by
  intro s _
  kprologue block with s
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [workerStep, successor, clearFirst,
    show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero,
    show (Int64.toInt 36).toNat = 36 from rfl, BitVec.extractLsb'_eq_self,
    BitVec.not_not, BitVec.and_comm, BitVec.zero]
  exact ⟨trivial, rfl, rfl, rfl, rfl, trivial⟩

/-- The concrete words decode successfully and the resulting fragment
    implements the worker step at every well-formed placement. -/
theorem worker_words_correct :
    ∃ p : Program, codeWords.mapM decodeWord = some p ∧
      ∀ [WellFormedLayout p], FragmentSpec p (fun _ => True) workerStep :=
  ⟨block, by rfl, @successor_correct⟩

end PaxosArm64
