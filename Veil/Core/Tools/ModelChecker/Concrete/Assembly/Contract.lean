module

public import LaceSpec
public import Kraken.OmniSemantics
public import Kraken.Mem
public import Kraken.Separation

/-!
Contracts for independently supplied assembly. The model owner fixes the target,
model and external data format. The submitter supplies any Kraken program and proof.
-/

@[expose] public section

namespace LaceSpec

open Kraken (WellFormedLayout)
open ActionCodegen

/-- Only the operational semantics and calling convention depend on the target.
Kraken's two ISA parsers require separate Lean imports. -/
structure Target where
  instruction : Type
  constant : Type
  registers : Type
  step : Kraken.Executable instruction constant → Kraken.MachineState registers →
    @Post (Kraken.MachineState registers) → Prop
  call : Nat → (Mem 64 → Prop) → Int64 → registers → Prop
  ret : Nat → (Mem 64 → Prop) → Int64 → registers → registers → Prop
  first : registers → Word → Prop
  second : registers → Word → Prop
  result : registers → Word → Prop

abbrev Target.Program (cpu : Target) := Kraken.Program cpu.instruction cpu.constant

/-- An independent memory interface. The caller supplies the arena address as the
second argument. The implementation is free to use any private working representation.
The decoder sees only the address and returned memory, never the input or reference. -/
structure Buffer (Input Output : Type) where
  stackBytes : Nat
  argument : Input → Word
  prepare : Input → Word → Mem 64 → Prop
  read : Word → Mem 64 → Option Output

variable {ρ σ κ : Type} (model : Model ρ σ κ) (cpu : Target)

/-- A single entry point can compute all outputs, with arbitrary internal control flow.
Require a valid layout and at least one legal call for each input. -/
def Target.computesInMemory {I O : Type} (cpu : Target) (entry : String) (io : Buffer I O)
    (expected : I → O) (program : cpu.Program) : Prop :=
  Nonempty (WellFormedLayout program) ∧
  ∃ h : entry ∈ Kraken.Program.labels program, ∀ i : I,
    let ready := fun addr R ra t =>
      cpu.call io.stackBytes (io.prepare i addr ⋆ R) ra t ∧
      cpu.first t (io.argument i) ∧ cpu.second t addr
    let done := fun addr m => io.read addr m = some (expected i)
    (∃ addr R ra t, ready addr R ra t) ∧
    ∀ [WellFormedLayout program] addr R ra,
      Kraken.CallSpec cpu.step program entry ra (ready addr R ra)
        (fun t u => cpu.ret io.stackBytes (done addr ⋆ R) ra t u) h

/-- The full bounded Lace result, including violations, counts, traces and picks.
Every 64-bit fuel value is covered. Exhausting fuel is a distinct observation. -/
def ImplementsLace (io : Buffer Word model.Result) (program : cpu.Program) : Prop :=
  cpu.computesInMemory "lace" io (fun fuel => model.check fuel.toNat) program

/-- A single call must produce every ordered labelled successor and failure. -/
def ImplementsActions (io : Buffer model.State model.Edges) (program : cpu.Program) : Prop :=
  cpu.computesInMemory "actions" io model.actions program

/-- A simpler convention for register-to-register routines without a scratch stack. -/
def Target.returnsWord (cpu : Target) (entry : String) (program : cpu.Program)
    (input output : Word) : Prop :=
  Nonempty (WellFormedLayout program) ∧
  ∃ h : entry ∈ Kraken.Program.labels program,
    ∀ [WellFormedLayout program] (R : Mem 64 → Prop) (ra : Int64),
      Kraken.CallSpec cpu.step program entry ra
        (fun t => cpu.call 0 R ra t ∧ cpu.first t input)
        (fun t u => cpu.ret 0 R ra t u ∧ cpu.result u output) h

/-- A fixed register ABI for just the verdict. This deliberately discards traces and counts. -/
def ReturnsLaceVerdict (program : cpu.Program) : Prop :=
  ∀ fuel : Word, cpu.returnsWord "lace" program fuel (Search.verdict (model.check fuel.toNat))

/-- The entire public result must fit the owner's register format, for every
fuel bound. A program cannot silently replace a violation with a success tag. -/
def ReturnsLaceResult (decode : Word → model.Result) (program : cpu.Program) : Prop :=
  ∀ fuel : Word, ∃ result : Word,
    cpu.returnsWord "lace" program fuel result ∧ decode result = model.check fuel.toNat

/-- A fixed compact format for clean exhaustive searches. Zero denotes unfinished
search. Otherwise the register contains one plus the exact number of distinct states.
A proof against this decoder must exclude all violations, cutoffs and count overflow. -/
def decodeCleanCount (result : Word) : model.Result :=
  if result = 0 then none
  else some (.noViolationFound (result.toNat - 1) .exploredAllReachableStates)

/-- For small results the caller may fix a register format instead of a buffer. -/
structure WordFormat (model : Model ρ σ κ) where
  encode : model.State → Word
  decode : Word → Option model.Edges

def ImplementsWordActions (io : WordFormat model) (program : cpu.Program) : Prop :=
  ∃ output : model.State → Word, ∀ s,
    cpu.returnsWord "actions" program (io.encode s) (output s) ∧
    io.decode (output s) = some (model.actions s)

/-- This theorem only needs the public contract. It applies to any submitted
program and makes no assumptions about how it computed its answer. -/
theorem word_actions_preserve_lace {io : WordFormat model} {program : cpu.Program}
    (correct : ImplementsWordActions model cpu io program) :
    ∃ output : model.State → Word,
      (∀ s, cpu.returnsWord "actions" program (io.encode s) (output s)) ∧
      (∀ s, (io.decode (output s)).isSome) ∧
      ∀ fuel, model.checkWith
        (fun s => (io.decode (output s)).getD ⟨[], []⟩) fuel = model.check fuel := by
  obtain ⟨output, h⟩ := correct
  refine ⟨output, fun s => (h s).1, fun s => ?_, fun fuel => model.replace_actions _ ?_ fuel⟩
  · rw [(h s).2]
    rfl
  · intro s
    rw [(h s).2]
    rfl

end LaceSpec
