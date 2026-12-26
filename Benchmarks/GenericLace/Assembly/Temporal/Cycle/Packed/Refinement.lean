module

public import Rows
public import Graph

/-!
The packed monitor implements the abstract cycle search on any graph
with at most four required marks. The model supplies product edges.
It never has to reason about how the search tracks a cycle.
-/

@[expose] public section

namespace GenericLasso.Packed
open GenericLasso.Fast GenericLace.Native

/-- Store the marks still required to close the cycle. This belongs to
the specification. Each plug-in computes the mask for a single edge. -/
noncomputable def missing (n : Nat) (seen : Nat → Prop) : Mask := by
  classical
  exact BitVec.cast List.length_ofFn <| BitVec.ofBoolListLE <|
    List.ofFn fun i : Fin 4 => decide (i.val < n ∧ ¬seen i.val)

private theorem missing_bit (n : Nat) (seen : Nat → Prop) (i : Nat) (hi : i < 4) :
    (missing n seen).getLsbD i = true ↔ i < n ∧ ¬seen i := by
  classical
  unfold missing
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
  exact decide_eq_true_iff

theorem missing_empty {n : Nat} (small : n ≤ 4) (seen : Nat → Prop) :
    missing n seen = 0 ↔ ∀ i, i < n → seen i := by
  constructor
  · intro empty i hi
    apply Classical.byContradiction
    intro h
    have bit := (missing_bit n seen i (by omega)).mpr ⟨hi, h⟩
    simp [empty] at bit
  · intro full
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Bool.eq_iff_iff, missing_bit n seen i hi]
    simpa using full i

@[simp] theorem missing_zero (seen : Nat → Prop) : missing 0 seen = 0 :=
  (missing_empty (by decide : 0 ≤ 4) seen).mpr (by simp)

theorem missing_union (n : Nat) (seen edge : Nat → Prop) :
    missing n (fun i => seen i ∨ edge i) = missing n seen &&& missing n edge := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, Bool.eq_iff_iff, Bool.and_eq_true]
  simp only [missing_bit _ _ _ hi]
  grind

variable {α : Type}

noncomputable def pack (g : Graph α) (code : α → Vertex) : Phase α → W
  | .prefix x => word (code x) 0 0
  | .track z x seen => word (code x) (code z) (missing g.required seen)

/-- Product states may have a wider type than the machine word. Only
the vertices inside this inductive invariant need distinct encodings. -/
structure Invariant (g : Graph α) (ok : α → Prop) : Prop where
  root : ∀ x ∈ g.roots, ok x
  step : ∀ x, ok x → ∀ y ∈ g.succ x, ok y

def Both (ok : α → Prop) : Phase α → Prop
  | .prefix x => ok x
  | .track z x _ => ok z ∧ ok x

theorem Invariant.visits {g : Graph α} {ok : α → Prop} (inv : Invariant g ok)
    {s : Phase α} (visited : Visits g.roots g.succ g.marks s) : Both ok s := by
  induction visited with
  | root hx => exact inv.root _ hx
  | step _ edge ih =>
    cases edge with
    | skip e => exact inv.step _ ih _ e
    | save e => exact ⟨ih, inv.step _ ih _ e⟩
    | advance e => exact ⟨ih.1, inv.step _ ih.2 _ e⟩

/-- A local edge equation on the invariant discharges every monitor
obligation, including successor order, duplicates and mark coverage. -/
theorem refinement_on (g : Graph α) (code : α → Vertex) (next : Adj)
    {ok : α → Prop} (inv : Invariant g ok) (small : g.required ≤ 4)
    (nonzero : ∀ x, ok x → code x ≠ 0)
    (inj : ∀ x y, ok x → ok y → code x = code y → x = y)
    (outgoing : ∀ x, ok x → next (word (code x) 0 0) = (g.succ x).toList.map
      (fun y => word (code y) 0 (missing g.required (fun i => i ∈ g.marks x y)))) :
    Implements g (pack g code) (g.roots.map (fun x => word (code x) 0 0)) (rows next) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s _ acc
    cases s with
    | «prefix» _ => contradiction
    | track z x seen =>
      obtain ⟨rfl, full⟩ := acc
      rw [rows, pack, ite_eq_left (by rw [closed]; exact ⟨rfl, (missing_empty small seen).mpr full⟩)]
  · intro s visited openCycle
    have valid := inv.visits visited
    cases s with
    | «prefix» x =>
      have nz : (0 : Vertex) ≠ code x := Ne.symm (nonzero x valid)
      rw [rows, pack, ite_eq_right (by rw [closed]; exact fun h => nz h.1),
        ite_eq_left (by rw [saved_zero]; exact ⟨rfl, rfl⟩), current_word, outgoing x valid]
      simp only [Graph.children, branches, List.flatMap_map, List.map_flatMap, List.map_cons,
        List.map_nil, pack, current_word, save]
    | track z x seen =>
      have ne : ¬ (code z = code x ∧ missing g.required seen = 0) :=
        fun h => openCycle ⟨inj z x valid.1 valid.2 h.1, (missing_empty small seen).mp h.2⟩
      rw [rows, pack, ite_eq_right (by rw [closed]; exact ne),
        ite_eq_right (by rw [saved_zero]; exact fun h => nonzero z valid.1 h.1), current_word,
        outgoing x valid.2]
      simp only [Graph.children, List.map_map, Function.comp_def, pack, extend, advance,
        missing_union]

/-- A local edge equation discharges every monitor obligation, including
the order of successors, duplicate edges, and coverage of all marks. -/
theorem refinement (g : Graph α) (code : α → Vertex) (next : Adj)
    (small : g.required ≤ 4) (nonzero : ∀ x, code x ≠ 0)
    (inj : ∀ x y, code x = code y → x = y)
    (outgoing : ∀ x, next (word (code x) 0 0) = (g.succ x).toList.map
      (fun y => word (code y) 0 (missing g.required (fun i => i ∈ g.marks x y)))) :
    Implements g (pack g code) (g.roots.map (fun x => word (code x) 0 0)) (rows next) := by
  exact refinement_on g code next (ok := fun _ => True)
    ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩ small
    (fun x _ => nonzero x) (fun x y _ _ => inj x y) (fun x _ => outgoing x)

end GenericLasso.Packed
