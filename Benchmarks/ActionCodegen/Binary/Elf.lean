module

public import Contract
public meta import Lean

/-!
A deliberately small Linux ELF64 profile. There is one static executable mapping.
The checker occupies the bytes immediately after the headers up to the process
entry point. The entry point itself is a Linux test driver, outside the proof.
See https://gabi.xinuos.com/elf/07-pheader.html for the ELF program header format.
-/

@[expose] public section

namespace LaceSpec.Binary

abbrev File := List UInt8

/-- Little-endian ELF fields. The caller checks the header extent first. -/
def field (file : File) (offset width : Nat) : Nat :=
  ((file.drop offset).take width).foldr (fun b n => b.toNat + 256 * n) 0

/-- This profile fixes the location of the procedure independently of the submitter.
No symbol lookup, disassembly or section-name matching is delegated to the linker. -/
def checkerBytes (machine : Nat) (file : File) : Option File := do
  guard (120 ≤ file.length)
  guard (file.take 7 == [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1])
  guard (field file 16 2 == 2 && field file 18 2 == machine && field file 20 4 == 1)
  let entry := field file 24 8
  guard (field file 32 8 == 64 && field file 52 2 == 64 &&
    field file 54 2 == 56 && field file 56 2 == 1)
  -- PT_LOAD, R-X, file offset 0, fixed virtual address and page alignment.
  guard (field file 64 4 == 1 && field file 68 4 == 5 && field file 72 8 == 0 &&
    field file 80 8 == 0x400000 && field file 112 8 == 4096)
  let fileSize := field file 96 8
  guard (fileSize == field file 104 8 && fileSize ≤ file.length)
  guard (0x400078 < entry && entry < 0x400000 + fileSize)
  return (file.drop 120).take (entry - 0x400078)

/-- Instruction lengths and addresses come from the file and decoder. -/
structure Image (cpu : Target) where
  program : cpu.Program
  widths : List Nat

abbrev Decoder (cpu : Target) := File → Option (cpu.Program × List Nat)

def load {cpu : Target} (machine : Nat) (decode : Decoder cpu) (file : File) :
    Option (Image cpu) := do
  let code ← checkerBytes machine file
  let (program, widths) ← decode code
  guard (widths.length + 1 == program.length && widths.sum == code.length &&
    widths.all (fun n => decide (0 < n)))
  return ⟨program, widths⟩

namespace Image
variable {cpu : Target} (img : Image cpu)

/-- Index zero is the zero-sized entry label. Kraken only consults instrSize
for instruction directives. The fallback makes the function total. -/
@[instance_reducible] def placement : Kraken.Layout img.program where
  start := 0x400078
  instrSize i := max 1 (img.widths[i-1]?.getD 1)
  instrSize_pos _ := by omega

def valid : Prop :=
  letI := img.placement
  Kraken.Program.size img.program < 2^64 ∧
  (Kraken.Program.labels img.program).Nodup ∧
  (Kraken.Program.toExecutable img.program).directivesAtAddress 0 = []

@[instance_reducible] def layout (h : img.valid) : Kraken.WellFormedLayout img.program :=
  { toLayout := img.placement, no_overflow := h.1, unique_labels := h.2.1 }

/-- No directive can be at the witness return address zero if the loaded
procedure ends below the address-space limit. -/
theorem valid_of_size
    (size : 0x400078 + @Kraken.Program.size _ _ img.program img.placement < 2 ^ 64)
    (labels : (Kraken.Program.labels img.program).Nodup) : img.valid := by
  letI := img.placement
  refine ⟨by omega, labels, ?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  obtain ⟨i, _, ha⟩ := Kraken.Program.mem_directivesAtAddress img.program hd
  have bound := img.program.toExecutable.sizeBefore_le i
  rw [Kraken.Program.map_size_toExecutable_eq] at bound
  change Int64.ofNat 0x400078 + Int64.ofNat (img.program.toExecutable.sizeBefore i) = 0 at ha
  rw [← Int64.ofNat_add] at ha
  have bad := congrArg (fun x : Int64 => x.toBitVec.toNat) ha
  change (0x400078 + img.program.toExecutable.sizeBefore i) % (2 ^ 64) = 0 at bad
  rw [Nat.mod_eq_of_lt (by omega)] at bad
  omega

end Image
end LaceSpec.Binary
end

public meta section
open Lean Elab Term Meta

/-- Embed the complete file in the theorem. Only this IO-to-literal step reads
the filesystem. All header parsing and instruction decoding happen in Lean. -/
elab "elf_bytes " path:str : term => do
  let base := (System.FilePath.mk (← getFileName)).parent.getD "."
  let bytes ← IO.FS.readBinFile (base / path.getString)
  mkListLit (mkConst ``UInt8) (bytes.data.toList.map toExpr)
