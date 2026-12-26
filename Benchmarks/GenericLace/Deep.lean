module

public import Example
public meta import Example

/-!
Run the same linked fault routine with two equal initial states. These
have different picks, so exact recovery must keep the first occurrence.
From this root, ToggleRotate reaches a violation after three transitions.
-/

set_option veil.deferVCGeneration true

veil module ToggleRotateDeep

individual b0 : Bool
individual b1 : Bool
individual b2 : Bool
individual b3 : Bool

#gen_state

after_init {
  let a <- pick Bool
  b0 := a && !a
  b1 := false
  b2 := false
  b3 := false
}

action toggle { b0 := !b0 }

action rotate {
  let high := b3
  b3 := b2
  b2 := b1
  b1 := b0
  b0 := high
}

safety [noPair] ¬(b0 = true ∧ b1 = true)

#gen_spec
#gen_executable

end ToggleRotateDeep

@[expose] public section

namespace GenericLace.Native.Deep

#lace_spec generated := ToggleRotateDeep {} {}

abbrev S := generated.State

def roots : List S := ((reference generated).initial ()).states

def pack (s : S) : W := Example.pack ⟨s.b0, s.b1, s.b2, s.b3⟩

@[instance_reducible] def fingerprint : Veil.ModelChecker.Concrete.StateFingerprint S Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := (pack s).toNat

def model := { generated with fingerprint := fingerprint }

theorem initial : roots.map pack = [128, 128] := by rfl

theorem member : roots.map pack ⊆ Example.keys := by
  rw [initial]
  simp only [List.cons_subset, List.nil_subset, and_true]
  decide

theorem fits : (roots.map pack).length < 2^24 := by rw [initial]; decide
theorem small : (roots.map pack).length < 2^40 := by rw [initial]; decide

theorem implements : ImplementsRows model pack Example.faultRows roots := by
  refine ⟨rfl, rfl, fun _ _ _ _ => BitVec.toNat_inj.symm, ?_⟩
  rintro ⟨a,b,c,d⟩ _
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Two inputs with one representative. The root keeps the first pick
and all three first-discovery records point to the exact success position. -/
theorem records :
    let out := logged Example.faultRows 4 (roots.map pack)
    out.code = 1 ∧ out.bad = 152 ∧ out.marks 128 = 2 ∧
    out.marks 136 = stepWord 128 0 ∧ out.marks 144 = stepWord 136 1 ∧
    out.marks 152 = stepWord 144 0 := by
  rw [initial]
  decide +kernel

#guard (model.check 3).isNone
/-- Shared by tests of the reference answer, simulated log, and live machine output. -/
def expected (result : model.Result) : Bool :=
  match result with
  | some (.foundViolation k (.safetyFailure names) (some tr) picks) =>
    k == 152 && names == [`noPair] && pack tr.initialState == 128 &&
    tr.steps.map (fun (s : Veil.ModelChecker.Step S ToggleRotateDeep.Label) =>
      (s.transitionLabel, pack s.nextState)) == #[(.toggle, 136), (.rotate, 144), (.toggle, 152)] &&
    tr.failingStep.isNone && picks.failingStep.isNone &&
    picks.steps.map (·.map List.length) == #[some 0, some 0, some 0] &&
    (match picks.initialState with
      | some [a] => a.name == some "a" && a.value == .bool true
      | _ => false)
  | _ => false

#guard expected (model.check 4)

end GenericLace.Native.Deep
