module

public import Binary.Elf
public import Binary.Unique

/-!
The left side of the final equivalence depends only on the file, the ISA and
the meaning of the return register. It does not evaluate the reference model.
-/

@[expose] public section

namespace LaceSpec.Binary
open Std.ExtHashMap (emp)

variable {cpu : Target}

/-- The fixed, file-derived placement is used for every call. -/
def Image.returns (image : Image cpu) (x y : Word) : Prop :=
  ∃ h : image.valid, ∃ entry : "lace" ∈ Kraken.Program.labels image.program,
    letI := image.layout h
    ∀ R ra, Kraken.CallSpec cpu.step image.program "lace" ra
      (fun t => cpu.call 0 R ra t ∧ cpu.first t x)
      (fun t u => cpu.ret 0 R ra t u ∧ cpu.result u y) entry

/-- Each ISA supplies these facts about Kraken, independently of any candidate. -/
structure Semantics (cpu : Target) where
  effects : Kraken.Executable cpu.instruction cpu.constant →
    Kraken.MachineState cpu.registers → Kraken.Effects cpu.registers
  step : cpu.step = fun e s post => (effects e s).All post
  stop : ∀ e s, e.directivesAtAddress s.pc = [] → ∀ post, (effects e s).All post → post s
  legal : ∀ x ra, ∃ t, cpu.call 0 emp ra t ∧ cpu.first t x
  single : ∀ t x y, cpu.result t x → cpu.result t y → x = y

/-- The two call proofs apply to the same legal caller, with a return address
outside the loaded function. Even Kraken's nondeterministic effects admit a
common successor, and the return register has a unique value there. -/
theorem Image.unique (sem : Semantics cpu) {image : Image cpu} {fuel x y : Word}
    (hx : image.returns fuel x) (hy : image.returns fuel y) : x = y := by
  obtain ⟨valid, entry, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  letI := image.layout valid
  let e := Kraken.Program.toExecutable image.program
  obtain ⟨t, ready⟩ := sem.legal fuel 0
  have px := hx emp 0 t ready
  have py := hy emp 0 t ready
  rw [sem.step] at px py
  have stop : ∀ s : Kraken.MachineState cpu.registers, s.pc = 0 →
      ∀ post, (sem.effects e s).All post → post s := by
    intro s h
    exact sem.stop e s (by rw [h]; exact valid.2.2)
  obtain ⟨u, ⟨_, hux⟩, ⟨_, huy⟩⟩ := common_return (sem.effects e) 0 stop
    (fun u => cpu.ret 0 emp 0 t u ∧ cpu.result u x)
    (fun u => cpu.ret 0 emp 0 t u ∧ cpu.result u y) _ px py
  exact sem.single u x y hux huy

/-- All outcomes of calling the checker in this file. Malformed files and
unsupported instructions have no outcome, including no out-of-fuel outcome. -/
def returns {Answer : Type} (loadFile : File → Option (Image cpu))
    (decode : Word → Answer) (file : File) (fuel : Word) (answer : Answer) : Prop :=
  ∃ image, loadFile file = some image ∧
    ∃ word, image.returns fuel word ∧ decode word = answer

/-- A proof about assembly transfers to a two-way statement about an actual
ELF file after checking its instructions, sizes and placement. -/
theorem returns_iff {ρ σ κ : Type} {model : Model ρ σ κ} {decode : Word → model.Result}
    (sem : Semantics cpu) {loadFile : File → Option (Image cpu)}
    {file : File} {image : Image cpu}
    (loaded : loadFile file = some image) (valid : image.valid)
    (correct : ReturnsLaceResult model cpu decode image.program)
    (fuel : Word) (answer : model.Result) :
    returns loadFile decode file fuel answer ↔ answer = model.check fuel.toNat := by
  obtain ⟨word, ⟨_, entry, calls⟩, agrees⟩ := correct fuel
  have returnsWord : image.returns fuel word :=
    ⟨valid, entry, @calls (image.layout valid)⟩
  constructor
  · rintro ⟨other, ho, value, hv, rfl⟩
    obtain rfl := Option.some.inj (ho.symm.trans loaded)
    rw [Image.unique sem hv returnsWord]
    exact agrees
  · rintro rfl
    exact ⟨image, loaded, word, returnsWord, agrees⟩

end LaceSpec.Binary
