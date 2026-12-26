module

public import Kraken.Layout

/-! Kraken gives a directive its size by indexing the original program.
Use a single traversal while reducing concrete layouts in the kernel. -/

@[expose] public section

namespace GenericLasso.Interned.LinkedSize
open Kraken

variable {Instr Const : Type}

def direct (width : Nat → Nat) (i : Nat) : Directive Instr Const → Nat
  | .instr _ => width i
  | .label _ => 0
  | .byteArray a => a.size
  | .word bytes _ => bytes

def span (width : Nat → Nat) : Program Instr Const → Nat → Nat
  | [], _ => 0
  | d :: ds, i => direct width i d + span width ds (i + 1)

private theorem map_span (width : Nat → Nat) (p : Program Instr Const) (start : Nat) :
    (p.mapIdx fun i => direct width (start + i)).sum = span width p start := by
  induction p generalizing start with
  | nil => rfl
  | cons d ds ih =>
    rw [List.mapIdx_cons, List.sum_cons, span, ← ih (start + 1)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private theorem prefix_span (p q : Program Instr Const) [l : Layout q] (h : p <+: q) :
    (p.mapIdx fun i _ => l.size i).sum = span l.instrSize p 0 := by
  rw [← map_span]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i < p.length
  · have eq : q[i]? = p[i]? := by
      obtain ⟨suffix, rfl⟩ := h
      exact List.getElem?_append_left hi
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
    simp only [Layout.size, eq, List.getElem?_eq_getElem hi, Option.map_some, Nat.zero_add]
    cases p[i] <;> rfl
  · simp [List.getElem?_mapIdx, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem size (p : Program Instr Const) [l : Layout p] :
    p.size = span l.instrSize p 0 :=
  prefix_span p p ⟨[], List.append_nil _⟩

private theorem eq_of_start_of_width {p : Program Instr Const} (a b : WellFormedLayout p)
    (start : a.start = b.start) (width : a.instrSize = b.instrSize) : a = b := by
  rcases a with @⟨⟨a, w, _⟩, _, _⟩
  rcases b with @⟨⟨b, v, _⟩, _, _⟩
  change a = b at start
  change w = v at width
  subst b v
  rfl

theorem drop_eq {p q : Program Instr Const}
    (l : WellFormedLayout (p ++ q)) (lq : WellFormedLayout q)
    (start : l.start + .ofNat (span l.instrSize p 0) = lq.start)
    (width : (fun i => l.instrSize (i + p.length)) = lq.instrSize) :
    l.drop p = lq := by
  apply eq_of_start_of_width _ _ _ width
  change l.start + .ofNat (p.mapIdx (fun i _ => l.size i)).sum = lq.start
  rwa [prefix_span p (p ++ q) ⟨q, rfl⟩]

end GenericLasso.Interned.LinkedSize
