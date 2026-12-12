module

public import Veil

/-! `@[veil]` on an initializer theorem must not unfold the initializer. Checking the
witness used to elaborate the bare theorem name, and the app elaborator `whnf`ed the
reducible specification in its type into `initializer.ext`; with a few fields indexed
by a sort that exceeds any reasonable budget. The heartbeat limit makes that an error. -/

veil module InitWitness

type node
function f0 : node → Nat
function f1 : node → Nat
function f2 : node → Nat
function f3 : node → Nat
function f4 : node → Nat
function f5 : node → Nat
after_init {
  f0 N := 0
  f1 N := 1
  f2 N := 2
  f3 N := 3
  f4 N := 4
  f5 N := 5
}
action step (n : node) { f0 n := f0 n + 1 }
invariant [ok] ∀ n, f1 n = 1

set_option veil.solver "custom"
#gen_spec

set_option maxHeartbeats 20000 in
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

end InitWitness
