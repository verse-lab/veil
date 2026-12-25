module

public import VoteSpec
public import Binary.Equality

/-!
A call to the actual consistency function on a represented state. Interpret
all the supplied bytes with the target decoder. The calling convention and
result register come from the same Kraken targets used by the Lace contract.
-/

@[expose] public section

namespace PaxosVotes
open LaceSpec LaceSpec.Binary
open Std.ExtHashMap (emp)

variable {cpu : Target}

/-- Address zero is outside a non-wrapping function at a positive address. -/
theorem outside_zero {ι κ : Type} (p : Kraken.Program ι κ) [l : Kraken.WellFormedLayout p]
    (pc : Nat) (pos : 0 < pc) (start : l.start = Int64.ofNat pc)
    (size : pc + Kraken.Program.size p < 2 ^ 64) :
    p.toExecutable.directivesAtAddress 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  obtain ⟨i, _, ha⟩ := Kraken.Program.mem_directivesAtAddress p hd
  have bound := p.toExecutable.sizeBefore_le i
  rw [Kraken.Program.map_size_toExecutable_eq] at bound
  change l.start + Int64.ofNat (p.toExecutable.sizeBefore i) = 0 at ha
  rw [start, ← Int64.ofNat_add] at ha
  have bad := congrArg (fun x : Int64 => x.toBitVec.toNat) ha
  change (pc + p.toExecutable.sizeBefore i) % (2 ^ 64) = 0 at bad
  rw [Nat.mod_eq_of_lt (by omega)] at bad
  omega

def returns (cpu : Target) (decode : List UInt8 → Option cpu.Program)
    (bytes : List UInt8) (input output : Word) : Prop :=
  ∃ p, decode bytes = some p ∧ cpu.returnsWord "paxos_consistency" p input output

/-- Two return proofs must agree for a legal caller with a return address
outside this function, even when some machine effects are nondeterministic. -/
private theorem unique_output (sem : Semantics cpu) (p : cpu.Program)
    [Kraken.WellFormedLayout p] (outside : (Kraken.Program.toExecutable p).directivesAtAddress 0 = [])
    (input a b : Word) (ha : cpu.returnsWord "paxos_consistency" p input a)
    (hb : cpu.returnsWord "paxos_consistency" p input b) : a = b := by
  obtain ⟨_, _, ha⟩ := ha
  obtain ⟨_, _, hb⟩ := hb
  obtain ⟨t, ready⟩ := sem.legal input 0
  have pa := ha emp 0 t ready
  have pb := hb emp 0 t ready
  rw [sem.step] at pa pb
  let e := Kraken.Program.toExecutable p
  have stop : ∀ s : Kraken.MachineState cpu.registers, s.pc = 0 →
      ∀ post, (sem.effects e s).All post → post s := by
    intro s h
    exact sem.stop e s (by rw [h]; exact outside)
  obtain ⟨u, ⟨_, ua⟩, ⟨_, ub⟩⟩ := common_return (sem.effects e) 0 stop
    (fun u => cpu.ret 0 emp 0 t u ∧ cpu.result u a)
    (fun u => cpu.ret 0 emp 0 t u ∧ cpu.result u b) _ pa pb
  exact sem.single u a b ua ub

theorem returns_iff_check (sem : Semantics cpu)
    {decode : List UInt8 → Option cpu.Program} {bytes : List UInt8}
    {p : cpu.Program} [Kraken.WellFormedLayout p] (linked : decode bytes = some p)
    (outside : (Kraken.Program.toExecutable p).directivesAtAddress 0 = [])
    (correct : ∀ x, cpu.returnsWord "paxos_consistency" p x (check x))
    (x y : Word) :
    returns cpu decode bytes x y ↔ y = check x := by
  constructor
  · rintro ⟨q, hq, ret⟩
    obtain rfl := Option.some.inj (hq.symm.trans linked)
    exact unique_output sem _ outside _ _ _ ret (correct x)
  · rintro rfl
    exact ⟨p, linked, correct x⟩

end PaxosVotes
