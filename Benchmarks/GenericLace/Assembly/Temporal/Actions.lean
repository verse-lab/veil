module

public import Veil.Core.Tools.LivenessMC.LassoInput

/-!
ABI-independent part of the proof for an assembly action callback. A zero
word ends the row. Every other word represents one labelled successor.
-/

@[expose] public section

namespace GenericLasso

abbrev Word := BitVec 64

variable {ρ σ κ : Type}

def decode (unpack : Word → Option (κ × σ)) (x : Word) : Option (κ × σ) :=
  if x = 0 then none else unpack x

/-- A 64-bit cursor must be able to request the end marker as well as every
successful transition. The bound applies separately to each row. -/
def Implements (m : LassoSpec.Model ρ σ κ) (pack : σ → Word)
    (unpack : Word → Option (κ × σ)) (next : Word → Word → Word) : Prop :=
  ∀ s, (m.successors s).length < 2^64 ∧
    ∀ i : Word,
      let w := next (pack s) i
      decode unpack w = (m.successors s)[i.toNat]? ∧ (w ≠ 0 → (unpack w).isSome)

/-- Use a machine counter for the cursor. Stop after the last word even
when called on a malformed row that never returns zero. -/
@[specialize] def collect {α : Type} (get : Word → Option α)
    (i : UInt64) (acc : List α) : List α :=
  match get i.toBitVec with
  | none => acc.reverse
  | some x =>
    if i = 0xffffffffffffffff then (x :: acc).reverse
    else collect get (i + 1) (x :: acc)
termination_by 2^64 - i.toNat
decreasing_by
  rename_i h
  have bound : i.toNat < 2^64 := i.toNat_lt
  have ne : i.toNat ≠ 2^64-1 := fun e => h (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq e))
  have : i.toNat < 2^64-1 := by omega
  rw [UInt64.toNat_add]
  simp only [UInt64.toNat_one, Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2^64)]
  omega

/-- Pack the state once per row. The cursor is unboxed on the native path. -/
@[inline] def decodeActions (pack : σ → Word) (unpack : Word → Option (κ × σ))
    (next : Word → Word → Word) (s : σ) : List (κ × σ) :=
  let key := pack s
  collect (fun i => decode unpack (next key i)) 0 []

private theorem collect_eq {α : Type} (get : Word → Option α) (xs : List α)
    (i : UInt64) (acc : List α) (size : i.toNat + xs.length < 2^64)
    (ok : ∀ j, j ≤ xs.length → get (.ofNat 64 (i.toNat+j)) = xs[j]?) :
    collect get i acc = acc.reverse ++ xs := by
  induction xs generalizing i acc with
  | nil =>
    rw [collect, show get i.toBitVec = none by simpa using ok 0 (by simp)]
    simp
  | cons x xs ih =>
    rw [collect, show get i.toBitVec = some x by simpa using ok 0 (by simp)]
    simp only [List.length_cons] at size
    have ne : i ≠ 0xffffffffffffffff := by
      intro hi
      have : i.toNat = 2^64-1 := by rw [hi]; rfl
      omega
    have step : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [ite_eq_right ne]
    suffices h : ∀ j, j ≤ xs.length → get (.ofNat 64 ((i+1).toNat+j)) = xs[j]? by
      simpa using ih (i+1) (x :: acc) (by omega) h
    intro j le
    simpa only [step, Nat.add_assoc, Nat.add_comm 1 j, List.getElem?_cons_succ] using
      ok (j+1) (by simpa using le)

theorem Implements.actions {m : LassoSpec.Model ρ σ κ} {pack : σ → Word}
    {unpack : Word → Option (κ × σ)} {next : Word → Word → Word}
    (h : Implements m pack unpack next) (s : σ) :
    decodeActions pack unpack next s = m.successors s := by
  unfold decodeActions
  rw [collect_eq _ (m.successors s) 0 [] (by simpa using (h s).1)]
  · simp
  intro j le
  simpa only [UInt64.toNat_zero, Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (h s).1)]
    using ((h s).2 (.ofNat 64 j)).1

end GenericLasso
