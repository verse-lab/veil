import Flip

open Veil.ModelChecker Veil.ModelChecker.Concrete
namespace GenericLace.Fast

/-- Decode the two packed states directly. Flip has one transition label.
Recover the reason, fingerprint and picks with the owner's model. -/
def recoverEdge (pair : BitVec 64 × BitVec 64) :
    Option (ModelCheckingResult Flip.Theory (Flip.State Flip.FieldConcreteType) Flip.Label Nat) :=
  let (parent, bad) := pair
  if bad = 0 then none else
    let m := Flip.assemblyModel
    letI := m.fingerprint
    let p : Flip.State Flip.FieldConcreteType := ⟨parent == 16⟩
    let s : Flip.State Flip.FieldConcreteType := ⟨bad == 16⟩
    let key := m.fingerprint.view s
    let names := violatedInvariantNames m.params m.theoryValue s
    let trace : Trace _ _ _ := ⟨m.theoryValue, p, #[⟨Flip.Label.toggle, s⟩], none⟩
    let src := (m.picks ()).restrictByStateConstraints m.params m.theoryValue
    let picks : TracePicks := {
      initialState := picksOfInit src 0 (m.fingerprint.view p)
      steps := stepPicksOf src trace [⟨key, Flip.Label.toggle, 0⟩] }
    some (.foundViolation key (.safetyFailure names) (some trace) picks)

end GenericLace.Fast
