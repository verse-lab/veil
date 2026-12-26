module

public import ImageWidths
public import EncodingX64

@[expose] public section

namespace RaftImage.X64
open Kraken.X64 GenericLace.Native.X64 Encoding

def offsets : Program → List Nat → Nat → List (String × Nat)
  | .label l :: ds, _ :: ws, pc => (l,pc) :: offsets ds ws pc
  | _ :: ds, w :: ws, pc => offsets ds ws (pc+w)
  | _, _, _ => []

def emit (labels : List (String × Nat)) :
    Program → List Nat → Nat → Option (List UInt8)
  | [], [], _ => some []
  | .label _ :: ds, _ :: ws, pc => emit labels ds ws pc
  | .instr (.regular .W64 .W64 instr) :: ds, w :: ws, pc => do
    let bytes ← instruction labels (pc + w) w instr
    guard (bytes.length == w)
    return bytes ++ (← emit labels ds ws (pc+w))
  | _, _, _ => none

def Sizes (sizes : Nat → Nat) (i : Nat) (ws : List Nat) : Prop :=
  ∀ j, sizes (i+j) = max 1 (ws[j]?.getD 0)

private theorem next {sizes : Nat → Nat} {i w : Nat} {ws : List Nat}
    (h : Sizes sizes i (w :: ws)) : Sizes sizes (i+1) ws := by
  intro j
  rw [Nat.add_assoc, Nat.add_comm 1 j, h]
  rfl

private theorem current {sizes : Nat → Nat} {i w : Nat} {ws : List Nat}
    (h : Sizes sizes i (w :: ws)) (hw : max 1 w = w) : sizes i = w := by
  simpa [hw] using h 0

private theorem labels_eq (p : Program) (ws : List Nat) (f : Nat → Nat) (i pc : Nat)
    (ok : Checked (max 1) p ws) (size : Sizes f i ws) :
    positions f p i pc = offsets p ws pc := by
  induction p generalizing ws i pc with
  | nil => cases ws <;> rfl
  | cons d p ih =>
    cases ws with
    | nil => cases d <;> simp [Checked] at ok
    | cons w ws =>
      cases d with
      | instr instr =>
        simp only [Checked, Bool.and_eq_true, beq_iff_eq] at ok
        rw [positions, offsets, current size ok.1, ih ws _ _ ok.2 (next size)] <;> simp
      | label name =>
        cases w with
        | zero =>
          simp only [Checked] at ok
          rw [positions, offsets, ih ws _ _ ok (next size)]
        | succ w => simp [Checked] at ok
      | _ => simp [Checked] at ok

theorem emit_eq (labels : List (String × Nat))
    (p : Program) (ws : List Nat) (f : Nat → Nat) (i pc : Nat)
    (ok : Checked (max 1) p ws) (size : Sizes f i ws) :
    encode labels f p i pc = emit labels p ws pc := by
  induction p generalizing ws i pc with
  | nil => cases ws <;> simp_all [Checked, encode, emit]
  | cons d p ih =>
    cases ws with
    | nil => cases d <;> simp [Checked] at ok
    | cons w ws =>
      cases d with
      | instr instr =>
        simp only [Checked, Bool.and_eq_true, beq_iff_eq] at ok
        cases instr with
        | regular a b instr =>
          cases a <;> cases b <;> try rfl
          rw [encode, emit, current size ok.1, ih ws _ _ ok.2 (next size)]
        | _ => rfl
      | label name =>
        cases w with
        | zero =>
          simp only [Checked] at ok
          rw [encode, emit, ih ws _ _ ok (next size)]
        | succ w => simp [Checked] at ok
      | _ => simp [Checked] at ok

theorem encoded (p : Program) [layout : Kraken.Layout p] (ws : List Nat)
    (width : ∀ i, layout.instrSize i = max 1 (ws[i]?.getD 0))
    (ok : Checked (max 1) p ws) :
    encoding p = emit (offsets p ws 0) p ws 0 := by
  have sizes : Sizes layout.instrSize 0 ws := fun j => by simpa using width j
  rw [encoding, labels_eq p ws _ 0 0 ok sizes, emit_eq _ p ws _ 0 0 ok sizes]

private theorem checked_join (p q : Program) (ws vs : List Nat)
    (a : Checked (max 1) p ws) (b : Checked (max 1) q vs) :
    Checked (max 1) (p ++ q) (ws ++ vs) := by
  induction p generalizing ws with
  | nil => cases ws <;> simp_all [Checked]
  | cons d p ih =>
    cases ws with
    | nil => cases d <;> simp [Checked] at a
    | cons w ws =>
      cases d with
      | instr instr => simp only [Checked, Bool.and_eq_true, List.cons_append] at a ⊢
                       exact ⟨a.1, ih _ a.2⟩
      | label name =>
        cases w with
        | zero => exact ih _ a
        | succ w => simp [Checked] at a
      | _ => simp [Checked] at a

private theorem join (labels : List (String × Nat)) (p q : Program) (ws vs : List Nat) (i : Nat)
    (bytes : List UInt8) (left : emit labels p ws i = some bytes) (ok : Checked (max 1) p ws) :
    emit labels (p ++ q) (ws ++ vs) i = (emit labels q vs (i + ws.sum)).map (bytes ++ ·) := by
  induction p generalizing ws i bytes with
  | nil =>
    cases ws <;> simp [emit] at left
    subst bytes
    simp
  | cons d p ih =>
    cases ws with
    | nil => cases d <;> simp [Checked] at ok
    | cons w ws =>
      cases d with
      | label =>
        cases w with
        | zero =>
          simp only [List.cons_append, List.sum_cons, Nat.zero_add, Checked, emit] at left ok ⊢
          exact ih _ _ _ left ok
        | succ w => simp [Checked] at ok
      | instr x =>
        simp only [Checked, Bool.and_eq_true] at ok
        cases x with
        | regular a b instr =>
          cases a <;> cases b <;> try simp [emit] at left
          cases h : instruction labels (i+w) w instr <;> simp [h] at left
          rename_i xs
          by_cases len : xs.length = w <;> simp [guard, len] at left
          case neg => exact nomatch left
          cases e : emit labels p ws (i+w) <;> simp [e] at left
          subst bytes
          simp only [List.cons_append, emit, List.sum_cons, h, ih _ _ _ e ok.2, ← Nat.add_assoc]
          cases emit labels q vs (i+w+ws.sum) <;> simp [guard, len]
        | _ => simp [emit] at left
      | _ => simp [Checked] at ok

structure Segment (labels : List (String × Nat)) (p : Program) (ws : List Nat) (i j : Nat)
    (bytes : List UInt8) : Prop where
  ok : Checked (max 1) p ws
  size : i + ws.sum = j
  output : emit labels p ws i = some bytes

theorem Segment.append {labels : List (String × Nat)} {p q : Program} {ws vs : List Nat}
    {i j k : Nat} {xs ys : List UInt8}
    (a : Segment labels p ws i j xs) (b : Segment labels q vs j k ys) :
    Segment labels (p ++ q) (ws ++ vs) i k (xs ++ ys) := by
  refine ⟨checked_join _ _ _ _ a.ok b.ok, ?_, ?_⟩
  · rw [List.sum_append, ← Nat.add_assoc, a.size, b.size]
  · rw [join _ _ _ _ _ _ _ a.output a.ok, a.size, b.output]
    rfl

end RaftImage.X64
