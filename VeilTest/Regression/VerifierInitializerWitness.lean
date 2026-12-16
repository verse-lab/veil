module

public import Veil

/-! Checking `@[veil]` on an initializer theorem used to unfold `initializer.ext`
while looking for implicit arguments. With eight indexed fields, this exhausted
the default heartbeat budget of a Veil module before it could accept the witness. -/

veil module InitWitness

type node
function f0 : node → Nat
function f1 : node → Nat
function f2 : node → Nat
function f3 : node → Nat
function f4 : node → Nat
function f5 : node → Nat
function f6 : node → Nat
function f7 : node → Nat

after_init {
  f0 N := 0
  f1 N := 1
  f2 N := 2
  f3 N := 3
  f4 N := 4
  f5 N := 5
  f6 N := 6
  f7 N := 7
}
action step (n : node) { f0 n := f0 n + 1 }
invariant [ok] ∀ n, f1 n = 1

set_option veil.solver "custom"
#gen_spec

@[veil]
theorem initializer_ok (ρ : Type) (σ : Type) (node : Type) [node_dec_eq : DecidableEq.{1} node]
    [node_inhabited : Inhabited.{1} node] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain node __veil_f) (State.Label.toCodomain node __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain node __veil_f) (State.Label.toCodomain node __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory node) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming (@initializer.ext ρ σ node node_dec_eq node_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ node node_dec_eq node_inhabited ρ_sub) (fun _ _ => True) (@ok ρ σ node node_dec_eq node_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) :=
  by
  unveil

-- A rejected witness is recorded on the VC even if the theorem itself elaborates.
run_cmd do
  let mgr ← Veil.Verifier.readVCManager
  let some vc := mgr.nodes.valuesArray.find? (·.name == `initializer_ok)
    | throwError "missing initializer VC"
  unless vc.hasInteractiveDischarger && mgr._doneWith[vc.uid]? == some .proven do
    throwError "initializer witness was not accepted"

end InitWitness
