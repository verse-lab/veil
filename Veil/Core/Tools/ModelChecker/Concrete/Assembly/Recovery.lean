module

public import History

/-!
Counterexample recovery from the marker words left by the native search.
Lace's tail-recursive `retrace` reads one word per ancestor. The forward
pass evaluates only the states along the resulting path. It reconstructs
the labels and fingerprints that the assembly omitted from the log.
-/

@[expose] public section

namespace GenericLace.Native
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec

variable {ρ σ κ : Type}

/-- An initial entry is the number of roots remaining when it was first
seen. Every other entry stores a parent and a constrained success index. -/
def compactLookup (count : Nat) (marks : Marks) : LogLookup W Unit := fun key =>
  let word := (marks key).toNat
  if word = 0 then none
  else if word < 2^24 then some (.init (count - word))
  else some (.step (.ofNat 64 (word / 2^24)) () (word % 2^24))

/-- Re-execute each success and keep its path entry for Lace's pick recovery. -/
def follow (m : Model ρ σ κ) (i : Nat) (path : List (RetracedStep W Unit)) :
    Option (Trace ρ σ κ × Array (RetracedStep Nat κ)) := do
  let root ← (system m).initStates[i]?
  let init : Trace ρ σ κ := ⟨m.theoryValue, root, #[], none⟩
  path.foldlM (init := (init, #[])) fun (t, log) step => do
    let (label, s) ← ((system m).tr m.theoryValue t.lastState).successes[step.idx]?
    return (t.push ⟨label, s⟩, log.push ⟨m.fingerprint.view s, label, step.idx⟩)

/-- Select the first transition that failed with this exception, using
the same equality on exception identifiers as Lace's `failingStepOf`. -/
def failingStep? (m : Model ρ σ κ) (s : σ) : ViolationKind → Option (Step σ κ)
  | .assertionFailure e =>
    letI : BEq Int := Int.instLinearOrderPackage.toBEq
    let failures := ((system m).tr m.theoryValue s).failures
    (failures.find? (·.error == e)).map fun f => ⟨f.label, f.state⟩
  | _ => none

/-- Use Lace's constrained pick source, preserving the distinction between
a missing pick record and a known empty choice list. -/
def completeTrace (m : Model ρ σ κ) (kind : ViolationKind) (i : Nat)
    (t : Trace ρ σ κ) (path : List (RetracedStep Nat κ)) : Trace ρ σ κ × TracePicks :=
  letI := m.fingerprint
  let src := (m.picks ()).restrictByStateConstraints m.params m.theoryValue
  let failure := failingStep? m t.lastState kind
  ({ t with failingStep := failure },
   { initialState := picksOfInit src i (m.fingerprint.view t.initialState)
     steps := stepPicksOf src t path
     failingStep := match kind, failure with
       | .assertionFailure e, some step => picksOfFailure src t.lastState e (m.fingerprint.view step.nextState)
       | _, _ => none })

/-- Decode a violation using only its key, the marker array, the initial
array length and the model. As for Lace's `retrace`, termination depends on
the log coming from a valid search. `recover_eq` proves this case. -/
def recover (m : Model ρ σ κ) (count : Nat) (marks : Marks) (bad : W) : m.Result := do
  let (i, path) ← retrace (compactLookup count marks) bad []
  let (t, log) ← follow m i path
  let kind := issue ((reference m).expand t.lastState)
  let r := completeTrace m kind i t log.toList
  return .foundViolation (m.fingerprint.view t.lastState) kind (some r.1) r.2

private theorem readRoot {count i : Nat} {marks : Marks} {key : W}
    (hi : i < count) (small : count < 2^24)
    (stored : marks key = .ofNat 64 (count-i)) :
    compactLookup count marks key = some (.init i) := by
  unfold compactLookup
  rw [stored, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : count - i < 2^64)]
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show count - (count - i) = i by omega]

private theorem readStep {count i : Nat} {marks : Marks} {key parent : W}
    (nz : parent ≠ 0) (bound : parent.toNat < 2^40) (small : i < 2^24)
    (stored : marks key = stepWord parent (.ofNat 64 i)) :
    compactLookup count marks key = some (.step parent () i) := by
  have hp : parent.toNat ≠ 0 := fun h => nz (BitVec.toNat_inj.mp h)
  have he : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold compactLookup
  rw [stored, stepWord_value bound (show (BitVec.ofNat 64 i).toNat < 2^24 by omega), he]
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show (parent.toNat * 2^24 + i) / 2^24 = parent.toNat by omega,
    show (parent.toNat * 2^24 + i) % 2^24 = i by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable {m : Model ρ σ κ} {pack : σ → W} {count : Nat}
  {look : LogLookup Nat κ} {marks : Marks} {s : σ}

/-- A first-discovery path in both logs. The forward fold reconstructs
even the omitted label and fingerprint at every success. -/
private theorem paths (history : History m pack count look marks s)
    (acc : List (RetracedStep Nat κ)) (tail : List (RetracedStep W Unit)) :
    ∃ i path packed t,
      retrace look (m.fingerprint.view s) acc = some (i, path ++ acc) ∧
      retrace (compactLookup count marks) (pack s) tail = some (i, packed ++ tail) ∧
      rebuild (system m) i path = some t ∧
      follow m i packed = some (t, path.toArray) ∧
      t.lastState = s := by
  induction history generalizing acc tail with
  | @init s i index small state entry word =>
    refine ⟨i, [], [], ⟨m.theoryValue, s, #[], none⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [retrace, entry]; rfl
    · rw [retrace, readRoot index small word]; rfl
    · simp [rebuild, state, rebuildFrom]
    · simp [follow, state]
    · simp
  | @step p s label i _ nz bound small success entry word ih =>
    let edge : RetracedStep Nat κ := ⟨m.fingerprint.view s, label, i⟩
    let pos : RetracedStep W Unit := ⟨pack s, (), i⟩
    obtain ⟨j, path, packed, t, ret, compact, built, followed, last⟩ :=
      ih (edge :: acc) (pos :: tail)
    refine ⟨j, path ++ [edge], packed ++ [pos], t.push ⟨label, s⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [retrace, entry]
      simpa using ret
    · rw [retrace, readStep nz bound small word]
      simpa using compact
    · simp only [rebuild, Option.bind_eq_bind, Option.bind_eq_some_iff] at built ⊢
      obtain ⟨root, init, built⟩ := built
      refine ⟨root, init, ?_⟩
      unfold rebuildFrom at built ⊢
      rw [List.foldlM_append, built]
      simp [edge, last, success]
    · simp only [follow, Option.bind_eq_bind, Option.bind_eq_some_iff] at followed ⊢
      obtain ⟨root, init, followed⟩ := followed
      refine ⟨root, init, ?_⟩
      rw [List.foldlM_append, followed]
      simp [edge, pos, last, success, List.push_toArray]
    · simp

private theorem failingStep_eq {e : Int}
    (h : ∃ f ∈ ((system m).tr m.theoryValue s).failures, f.error = e) :
    failingStep? m s (.assertionFailure e) = some (failingStepOf (system m) s e h) := by
  letI : BEq Int := Int.instLinearOrderPackage.toBEq
  have found : (((system m).tr m.theoryValue s).failures.find? (·.error == e)).isSome := by
    simpa [List.find?_isSome] using h
  exact Option.map_eq_some_iff.mpr ⟨_, Option.eq_some_of_isSome found, rfl⟩

/-- A recorded violation decodes to exactly the trace, failing step and
best-effort picks produced by sequential Lace for this discovery log. -/
theorem recover_eq (history : History m pack count look marks s) (kind : ViolationKind)
    (why : issue ((reference m).expand s) = kind)
    (h : letI := m.fingerprint
         ∃ rep dep, LogInvariants (system m) look rep dep ∧
           ViolationSound (system m) m.params rep (m.fingerprint.view s, kind)) :
    letI := m.fingerprint
    let r := recoverViolationTrace (system m)
      ((m.picks ()).restrictByStateConstraints m.params m.theoryValue)
      m.params look (m.fingerprint.view s) kind h
    recover m count marks (pack s) =
      some (.foundViolation (m.fingerprint.view s) kind (some r.1) r.2) := by
  letI := m.fingerprint
  obtain ⟨i, path, packed, t, ret, compact, built, followed, last⟩ := paths history [] []
  rw [List.append_nil] at ret compact
  have inv : ∃ rep dep, LogInvariants (system m) look rep dep := by
    obtain ⟨rep, dep, ok, _⟩ := h
    exact ⟨rep, dep, ok⟩
  have has : (look (m.fingerprint.view s)).isSome := by
    obtain ⟨rep, dep, ok, st, present, _⟩ := h
    exact ok.rep_mem _ (by simp [present])
  let r := recoverTrace (system m) look (m.fingerprint.view s) inv has
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ret.symm.trans r.retrace_eq))
  have same := Option.some.inj (built.symm.trans r.rebuild_eq)
  subst t
  simp only [recover, compact, Option.bind_eq_bind, Option.bind_some, followed, last, why]
  cases kind with
  | assertionFailure e =>
    obtain ⟨rep, dep, ok, hv⟩ := h
    have failed : ∃ f ∈ ((system m).tr m.theoryValue r.trace.lastState).failures, f.error = e :=
      r.exhibitsViolation (system m) ok hv
    unfold completeTrace
    rw [failingStep_eq failed]
    rfl
  | _ => rfl

end GenericLace.Native

#print axioms GenericLace.Native.recover_eq
