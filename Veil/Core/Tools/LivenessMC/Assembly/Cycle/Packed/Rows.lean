module

public import Words

/-! Indexed calls to the plug-in implement the ordered children of the
monitor. No call depends on the number of states or the length of a row. -/

@[expose] public section

namespace GenericLasso.Packed
open GenericLace.Native

abbrev Adj := W → List W

def branches (k : W) (xs : List W) : List W :=
  xs.flatMap fun e => [current e, (k <<< 12) ||| e]

def extend (k e : W) : W := (k ||| 32760) &&& (e ||| 134184960)

def rows (next : Adj) : Rows := fun k =>
  if saved k = current k then none
  else if saved k = 0 then some (branches k (next (current k)))
  else some ((next (current k)).map (extend k))

theorem branches_length (k : W) (xs : List W) :
    (branches k xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (_ :: _ :: branches k xs).length = _
    simp only [List.length_cons]
    omega

private theorem branches_get (k : W) (xs : List W) (i : Nat) :
    (branches k xs)[i]? =
      xs[i/2]?.map (fun e => if i % 2 = 0 then current e else (k <<< 12) ||| e) := by
  induction xs generalizing i with
  | nil => simp [branches]
  | cons a xs ih =>
    rcases i with _|_|i
    · rfl
    · rfl
    · change (branches k xs)[i]? = _
      rw [ih, show (i+1+1)/2 = i/2+1 by omega, show (i+1+1)%2 = i%2 by omega,
        List.getElem?_cons_succ]

private theorem even (i : W) : i &&& 1 = 0 ↔ i.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  exact congrArg (· = 0) (Nat.and_one_is_mod i.toNat) |>.to_iff

theorem agrees {edges : Edges} {next : Adj} (indexed : ∀ x j, edges x j = (next x)[j.toNat]?.getD 0)
    (k : W) (nz : ∀ e ∈ next (current k), e ≠ 0) (i : W) :
    query edges k i = answer (rows next) k i := by
  unfold query update cursor answer rows
  by_cases close : saved k = current k
  · simp [close]
  simp only [close, ↓reduceIte]
  by_cases root : saved k = 0
  · simp only [root, ↓reduceIte, indexed, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      branches_get, even]
    cases h : (next (current k))[i.toNat/2]? with
    | none => rfl
    | some e => simp only [Option.getD_some, Option.map_some, ite_eq_right (nz e (List.mem_of_getElem? h))]
  · simp only [root, ↓reduceIte, indexed, List.getElem?_map]
    cases h : (next (current k))[i.toNat]? with
    | none => rfl
    | some e => simp only [Option.getD_some, Option.map_some, ite_eq_right (nz e (List.mem_of_getElem? h)), extend]

end GenericLasso.Packed
