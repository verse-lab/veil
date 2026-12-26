module

public import SccCall
public import SccCertificate

/-! Composition across initial vertices. Each native call may have its own
caller, allocation address, and frame. The table and serial are threaded
through the calls in order. A nonzero anchor ends the search immediately. -/

@[expose] public section

namespace GenericLasso.SCC
open GenericLace.Native GenericLasso.Packed Std.ExtHashMap Veil.LivenessMC

abbrev Calls := W → W → Array W → Result → Prop

def Executes (returns : Calls) (edges : Edges) : Prop :=
  ∀ {out fuel root count words},
    run program edges 0 fuel 0 (initial 0 root count) words = some out →
    returns root count words out

variable {returns : Calls} {edges : Edges}

inductive Search (returns : Calls) : List W → W → Array W → Result → Prop where
  | done {serial words} : Search returns [] serial words ⟨0, serial, words⟩
  | stop {root roots serial words out} (call : returns root serial words out) (bad : out.v ≠ 0) :
      Search returns (root :: roots) serial words out
  | step {root roots serial words tmp out} (call : returns root serial words tmp)
      (ok : tmp.v = 0) (rest : Search returns roots tmp.t tmp.words out) :
      Search returns (root :: roots) serial words out

def search (edges : Edges) (fuel : Nat) : List W → W → Array W → Option Result
  | [], serial, words => some ⟨0, serial, words⟩
  | root :: roots, serial, words => do
    let out ← run program edges 0 fuel 0 (initial 0 root serial) words
    if out.v = 0 then search edges fuel roots out.t out.words else return out

/-- Every load and store is bounds checked. No instruction grows the arena. -/
theorem run_size {ops : List Op} {base : W} {fuel pc : Nat} {r : Reg}
    {words : Array W} {out : Result}
    (h : run ops edges base fuel pc r words = some out) :
    out.words.size = words.size := by
  induction fuel generalizing pc r words with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at h
    cases hp : ops[pc]? with
    | none => rw [hp] at h; contradiction
    | some op =>
      rw [hp] at h
      cases op with
      | «calc» _ | branch _ _ | jump _ | edge => exact ih h
      | load _ _ =>
        dsimp only at h
        split at h
        · exact ih h
        contradiction
      | store _ _ =>
        dsimp only at h
        split at h
        · exact (ih h).trans (Array.size_set ..)
        contradiction
      | ret =>
        cases Option.some.inj h
        rfl

/-- All initial states share exactly the original arena, including when
a failure ends the search before reaching the remaining roots. -/
theorem search_size {fuel : Nat} {roots : List W} {serial : W} {words : Array W} {out : Result}
    (h : search edges fuel roots serial words = some out) :
    out.words.size = words.size := by
  induction roots generalizing serial words with
  | nil => cases Option.some.inj h; rfl
  | cons root roots ih =>
    rw [search] at h
    obtain ⟨mid, ok, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact (ih h).trans (run_size ok)
    · cases Option.some.inj h
      exact run_size ok

theorem search_correct (engine : Executes returns edges)
    {fuel : Nat} {roots : List W} {serial : W} {words : Array W} {out : Result}
    (h : search edges fuel roots serial words = some out) :
    Search returns roots serial words out := by
  induction roots generalizing serial words with
  | nil =>
    cases Option.some.inj h
    exact .done
  | cons root roots ih =>
    rw [search] at h
    cases runEq : run program edges 0 fuel 0 (initial 0 root serial) words with
    | none => rw [runEq] at h; contradiction
    | some tmp =>
      have call : returns root serial words tmp := engine runEq
      rw [runEq] at h
      change (if tmp.v = 0 then _ else some tmp) = _ at h
      split at h
      · exact .step call (by assumption) (ih h)
      · cases Option.some.inj h
        exact .stop call (by assumption)

variable {ρ σ κ : Type} {m : LassoSpec.Model ρ σ κ} {good : Vertex → Prop}
    {init : Lean.Name → List W} {view : W → σ} {next : Adj}

/-- Result of the actual word program with a proposed witness in case of failure.
A missing result means there is no proof at these space and instruction bounds
or the proposed certificate was rejected. -/
def check (edges : Edges) (next : Adj) (view : W → σ) (init : Lean.Name → List W)
    (name : Lean.Name) (capacity fuel : Nat) (walk : List W) :
    Option (Lasso.EmptinessResult σ) := do
  let out ← search edges fuel (init name) 1 (Array.replicate (8 * capacity) 0)
  report view next (init name) name out.v (ranks out.words) walk

/-- The verified code can be called for each initial state. Its final memory
and return value give a checked verdict about the original Veil property. -/
def Proves (returns : Calls) (m : LassoSpec.Model ρ σ κ)
    (init : Lean.Name → List W) (view : W → σ) (next : Adj)
    (p : LivenessProperty ρ σ κ) (capacity : Nat) (walk : List W)
    (answer : Lasso.EmptinessResult σ) : Prop :=
  ∃ out, Search returns (init p.name) 1 (Array.replicate (8 * capacity) 0) out ∧
    report view next (init p.name) p.name out.v (ranks out.words) walk = some answer ∧
    m.Sound p answer

theorem check_correct (engine : Executes returns edges)
    (spec : Solution m good init view next edges)
    (p : LivenessProperty ρ σ κ) (hp : p ∈ m.properties) (capacity fuel : Nat)
    (walk : List W) (answer : Lasso.EmptinessResult σ)
    (h : check edges next view init p.name capacity fuel walk = some answer) :
    Proves returns m init view next p capacity walk answer := by
  obtain ⟨out, searchEq, reportEq⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨out, search_correct engine searchEq, reportEq, report_sound spec p hp _ _ _ _ reportEq⟩

end GenericLasso.SCC
