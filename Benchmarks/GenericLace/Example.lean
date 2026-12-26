module

public import Veil
public import Decode
public import Protocol

/-!
Two Boolean picks produce three distinct initial states and one duplicate.
The two actions include self-loops and edges back
to earlier discoveries. The same actions run with a safety check switched
on or off. Each row computes its successors directly from the requested key.
-/

set_option veil.deferVCGeneration true

veil module ToggleRotate

immutable individual hasInitial : Bool
immutable individual checkPair : Bool
individual b0 : Bool
individual b1 : Bool
individual b2 : Bool
individual b3 : Bool

#gen_state

after_init {
  assume hasInitial = true
  let a <- pick Bool
  let b <- pick Bool
  b0 := a ^^ b
  b1 := !a && b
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

safety [noPair] ¬(checkPair = true ∧ b0 = true ∧ b1 = true)

#gen_spec
#gen_executable

end ToggleRotate

@[expose] public section

namespace GenericLace.Native.Example

#lace_spec generated := ToggleRotate {} { hasInitial := true, checkPair := false }
#lace_spec faultGenerated := ToggleRotate {} { hasInitial := true, checkPair := true }
#lace_spec emptyGenerated := ToggleRotate {} { hasInitial := false, checkPair := false }

abbrev S := generated.State

/-- Two choices yield the all-false state. Their positions distinguish
deduplication by first occurrence from deduplication by last occurrence. -/
def roots : List S := ((reference generated).initial ()).states

def pack (s : S) : W :=
  128 ||| (if s.b0 then 8 else 0) ||| (if s.b1 then 16 else 0) |||
    (if s.b2 then 32 else 0) ||| (if s.b3 then 64 else 0)

def keys : List W := (List.range 16).map (fun i => BitVec.ofNat 64 (128 + 8 * i))

def rows (k : W) : Option (List W) :=
  some [k ^^^ 8, 128 ||| ((k <<< 1) &&& 112) ||| ((k >>> 3) &&& 8)]

def faultRows (k : W) : Option (List W) :=
  if k &&& 24 == 24 then none else rows k

theorem initial : roots.map pack = [128, 136, 152, 128] := by rfl

theorem member : roots.map pack ⊆ keys := by
  rw [initial]
  simp only [List.cons_subset, List.nil_subset, and_true]
  decide

theorem small : (roots.map pack).length < 2^40 := by rw [initial]; decide
theorem fits : (roots.map pack).length < 2^24 := by rw [initial]; decide

theorem queueOrder : (start (roots.map pack)).queue = [152, 136, 128] := by
  rw [initial]
  decide +kernel

theorem size : keys.length < 2^40 := by decide

theorem bounds : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40 := by
  intro k hk
  simp only [keys, List.mem_map, List.mem_range] at hk
  obtain ⟨i, hi, rfl⟩ := hk
  rw [BitVec.toNat_ofNat]
  omega

theorem valid : Valid keys rows := by
  constructor
  · decide
  · decide
  · intro k hk
    have checked : keys.all (fun k => decide (k ≠ 0 ∧ k ≠ 1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp checked k hk)
  · intro k hk xs h
    obtain rfl := Option.some.inj h
    have closed : keys.all (fun k => decide (k ^^^ 8 ∈ keys ∧
        128 ||| ((k <<< 1) &&& 112) ||| ((k >>> 3) &&& 8) ∈ keys)) = true := by decide
    simp [List.cons_subset]
    exact of_decide_eq_true (List.all_eq_true.mp closed k hk)
  · exact fun k hk => (bounds k hk).2

theorem faultValid : Valid keys faultRows := by
  refine ⟨valid.nodup, valid.size, valid.codes, ?_, valid.bounds⟩
  intro k hk xs h
  unfold faultRows at h
  split at h
  · contradiction
  · exact valid.closed k hk xs h

/-- Exact, collision-free keys for Lace. Its default hash uses the opaque
primitive `mixHash`, so we instantiate its public fingerprint parameter. -/
@[instance_reducible] def fingerprint : Veil.ModelChecker.Concrete.StateFingerprint S Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := (pack s).toNat

def model := { generated with fingerprint := fingerprint }
def faultModel := { faultGenerated with fingerprint := fingerprint }
def emptyModel := { emptyGenerated with fingerprint := fingerprint }

private def unpack (k : W) : S :=
  ⟨k.getLsbD 3, k.getLsbD 4, k.getLsbD 5, k.getLsbD 6⟩

theorem pack_injective (s t : S) (h : pack s = pack t) : s = t := by
  have inv : ∀ s, unpack (pack s) = s := by
    rintro ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  exact (inv s).symm.trans ((congrArg unpack h).trans (inv t))

private theorem keysAgree (s t : S) :
    pack s = pack t ↔ model.fingerprint.view s = model.fingerprint.view t :=
  BitVec.toNat_inj.symm

theorem implements : ImplementsRows model pack rows roots := by
  refine ⟨rfl, rfl, fun s t _ _ => keysAgree s t, ?_⟩
  intro s _
  cases s with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem faultImplements : ImplementsRows faultModel pack faultRows roots := by
  refine ⟨rfl, rfl, fun s t _ _ => keysAgree s t, ?_⟩
  intro s _
  cases s with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem emptyImplements : ImplementsRows emptyModel pack rows [] := by
  refine ⟨rfl, rfl, fun s t _ _ => keysAgree s t, ?_⟩
  intro s _
  cases s with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Even an empty initial queue needs fuel for the final observation. -/
theorem emptyCompletes :
    emptyModel.check 0 = none ∧
    emptyModel.check 1 = some (.noViolationFound 0 .exploredAllReachableStates) := by
  rw [← decode_logged valid (List.nil_subset _) (by decide) emptyImplements 0,
    ← decode_logged valid (List.nil_subset _) (by decide) emptyImplements 1]
  exact ⟨rfl, rfl⟩

/-- The seventeenth step observes an empty FIFO after sixteen expansions. -/
theorem completes :
    model.check 16 = none ∧
    model.check 17 = some (.noViolationFound 16 .exploredAllReachableStates) := by
  have exhausted : search rows 16 (start (roots.map pack)) = 0 := by rw [initial]; decide +kernel
  have done : search rows 17 (start (roots.map pack)) = 18 := by rw [initial]; decide +kernel
  rw [← decode_logged valid member fits implements 16,
    ← decode_logged valid member fits implements 17,
    decode, logged_code, exhausted, decode, logged_code, done]
  exact ⟨rfl, rfl⟩

/-- The first expansion must check key 152. Appending roots or retaining
their last occurrence would delay this violation. -/
theorem detects :
    resultTag (faultModel.check 0) = 0 ∧ resultTag (faultModel.check 1) = 1 := by
  rw [← search_eq faultModel pack faultRows roots faultImplements 0,
    ← search_eq faultModel pack faultRows roots faultImplements 1, initial]
  decide +kernel

theorem counterexample :
    ∃ k reason trace picks, faultModel.check 1 =
      some (.foundViolation k reason (some trace) picks) :=
  (violation_iff faultModel pack faultRows roots faultImplements 1).mp
    ((search_eq faultModel pack faultRows roots faultImplements 1).trans detects.2)

end GenericLace.Native.Example

#print axioms GenericLace.Native.Example.implements
#print axioms GenericLace.Native.Example.faultImplements
#print axioms GenericLace.Native.Example.valid
#print axioms GenericLace.Native.Example.faultValid
#print axioms GenericLace.Native.Example.queueOrder
#print axioms GenericLace.Native.Example.emptyImplements
#print axioms GenericLace.Native.Example.emptyCompletes
#print axioms GenericLace.Native.Example.completes
#print axioms GenericLace.Native.Example.detects
#print axioms GenericLace.Native.Example.counterexample
