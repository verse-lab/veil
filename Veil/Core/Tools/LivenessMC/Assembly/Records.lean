module

public import Lasso.InternNat.Check
import all Lasso.InternNat.Check

/-!
Product IDs in the compiled Lasso adapter. The search needs stable
record locations. Witness recovery needs both directions of the map
between (system, property) pairs and first-seen IDs.

This models the successful allocations in Interned/Compiled/Search.c.
The location proofs concern offsets within distinct, fixed pages.
Native allocation and the C implementation remain trusted.
-/

public section
namespace Veil.LivenessMC.Assembly.Records
open Lasso.InternNat (IdTable Vertex)

/-- The direct array stores only properties. Its index gives both the
system and the path ID. Each overflow chain lists (property, path ID)
pairs for one system, newest first. -/
structure Table where
  direct : Array Nat
  extra : Array Vertex
  heads : Nat → List (Nat × Nat)

def empty : Table := ⟨#[], #[], fun _ => []⟩

def Table.count (r : Table) := r.direct.size + r.extra.size

def Table.find? (r : Table) (v : Vertex) : Option Nat :=
  if r.direct[v.1]? = some v.2 then some v.1 else (r.heads v.1).lookup v.2

def Table.read? (r : Table) (i : Nat) : Option Vertex :=
  if i < r.direct.size then (r.direct[i]?).map (i, ·) else r.extra[i - r.direct.size]?

/-- A gap or a second property at the same system ends the direct prefix
permanently. This ensures that overflow records never change index. -/
private def Table.append (r : Table) (v : Vertex) : Table :=
  if r.count = r.direct.size ∧ v.1 = r.direct.size then
    { r with direct := r.direct.push v.2 }
  else
    { r with extra := r.extra.push v
             heads := fun s => if s = v.1 then (v.2, r.count) :: r.heads s else r.heads s }

def Table.intern (r : Table) (v : Vertex) : Nat × Table :=
  match r.find? v with
  | some i => (i, r)
  | none => (r.count, r.append v)

/-- The search sees precisely the IDs and witness keys of Lasso's interner. -/
structure Agrees (r : Table) (t : IdTable Vertex) : Prop where
  count : r.count = t.states.size
  find : ∀ v, r.find? v = t.ids[v]?
  read : ∀ i, r.read? i = t.states[i]?

theorem empty_agrees : Agrees empty .empty := by
  constructor <;> simp [empty, Table.count, Table.find?, Table.read?, IdTable.empty]

variable {r : Table} {v : Vertex}

private theorem find_append (fresh : r.find? v = none) (w : Vertex) :
    (r.append v).find? w = if v = w then some r.count else r.find? w := by
  obtain ⟨s, p⟩ := v
  obtain ⟨u, q⟩ := w
  unfold Table.append
  split
  · rename_i h
    obtain ⟨hc, hs⟩ := h
    change s = r.direct.size at hs
    subst s
    by_cases h : u = r.direct.size
    · subst u
      simp [Table.find?, hc]
    · simp [Table.find?, Array.getElem?_push, h, Ne.symm h]
  · have miss : r.direct[s]? ≠ some p := by
      intro hd
      simp [Table.find?, hd] at fresh
    by_cases h : u = s
    · subst u
      by_cases hp : p = q
      · subst q
        simp [Table.find?, miss]
      · simp [Table.find?, List.lookup_cons, hp, beq_eq_false_iff_ne.mpr (Ne.symm hp)]
    · simp [Table.find?, h, Ne.symm h]

private theorem read_append (r : Table) (v : Vertex) (i : Nat) :
    (r.append v).read? i = if i = r.count then some v else r.read? i := by
  unfold Table.append
  split
  · rename_i h
    obtain ⟨hc, hs⟩ := h
    have em : r.extra = #[] := Array.size_eq_zero_iff.mp (by simpa [Table.count] using hc)
    simp only [Table.read?, Array.size_push, Array.getElem?_push, hc, em]
    rcases Nat.lt_trichotomy i r.direct.size with hi | hi | hi
    · simp [hi, Nat.ne_of_lt hi, Nat.lt_succ_of_lt hi]
    · subst i
      simp [← hs]
    · simp [Nat.not_lt_of_ge hi, Nat.not_lt_of_ge (Nat.le_of_lt hi), Ne.symm (Nat.ne_of_lt hi)]
  · simp only [Table.read?, Array.getElem?_push, Table.count]
    by_cases hi : i < r.direct.size
    · simp [hi, show i ≠ r.direct.size + r.extra.size by omega]
    · simp [hi, show i - r.direct.size = r.extra.size ↔ i = r.direct.size + r.extra.size by omega]

/-- Interning any pair returns the same ID and preserves both lookups. -/
theorem Agrees.intern {t : IdTable Vertex} (h : Agrees r t) (v : Vertex) :
    (r.intern v).1 = (t.intern v).1 ∧ Agrees (r.intern v).2 (t.intern v).2 := by
  obtain ⟨ids, states⟩ := t
  simp only [Table.intern, IdTable.intern, Std.HashMap.getThenInsertIfNew?_fst,
    Std.HashMap.getThenInsertIfNew?_snd, h.find]
  cases hv : ids[v]? with
  | some i =>
    have hm : v ∈ ids := by simp [Std.HashMap.mem_iff_isSome_getElem?, hv]
    exact ⟨rfl, h.count, fun w => by simpa [Std.HashMap.getElem?_insertIfNew, hm] using h.find w,
      h.read⟩
  | none =>
    have hm : v ∉ ids := by simp [Std.HashMap.mem_iff_isSome_getElem?, hv]
    have fresh : r.find? v = none := (h.find v).trans hv
    refine ⟨h.count, ?_, ?_, ?_⟩
    · have hcount := h.count
      simp [Table.count] at hcount
      simp [Table.append, Table.count]
      split <;> simp <;> omega
    · intro w
      simp [find_append fresh, h.count, h.find, Std.HashMap.getElem?_insertIfNew, hm]
    · intro i
      simp [read_append, Array.getElem?_push, h.count, h.read]

/-- Byte address as (direct or overflow, page number, byte offset). -/
def Table.location (r : Table) (i byte : Nat) : Bool × Nat × Nat :=
  if i < r.direct.size then (true, i / 256, (i % 256) * 48 + byte)
  else
    let j := i - r.direct.size
    (false, j / 256, (j % 256) * 64 + byte)

/-- No two records overlap, including their extra fields. -/
theorem location_injective (r : Table) {i j a b : Nat}
    (ha : a < if i < r.direct.size then 48 else 64)
    (hb : b < if j < r.direct.size then 48 else 64)
    (h : r.location i a = r.location j b) : i = j ∧ a = b := by
  unfold Table.location at h
  split at h <;> split at h <;> simp_all <;> omega

/-- Adding a pair cannot move a live record. -/
theorem location_stable (r : Table) (v : Vertex) {i : Nat} (hi : i < r.count) (byte : Nat) :
    (r.intern v).2.location i byte = r.location i byte := by
  unfold Table.intern
  split
  · rfl
  · unfold Table.append
    split
    · rename_i h
      rw [h.1] at hi
      simp [Table.location, hi, Nat.lt_succ_of_lt hi]
    · rfl

end Veil.LivenessMC.Assembly.Records
