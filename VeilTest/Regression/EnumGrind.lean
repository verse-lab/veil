module

public import Veil

veil module EnumGrind

enum tid = {A, B}
enum phase = {Waiting, Holding, Terminated}
enum singleton = {P}

section
variable {tid phase : Type} [tid_EnumClass tid] [phase_EnumClass phase]

example : (Holding : phase) ≠ Waiting := by grind

example (f : Nat → phase) (a : Nat) (h₁ : f a = Holding) (h₂ : f a = Waiting) : False := by
  grind

example (x : phase) (h : x = Waiting) (hne : (Waiting : phase) ≠ Holding) :
    x ≠ Holding := by grind

example [DecidableEq phase] (x : phase) (h : x = Waiting) :
    (if x = Holding then 1 else 2) = 2 := by grind

private def rank [DecidableEq phase] (x : phase) : Nat :=
  if x = Waiting then 2 else if x = Holding then 1 else 0

example [DecidableEq phase] : rank (Holding : phase) = 1 ∧ rank (Terminated : phase) = 0 := by
  grind [rank]

example [DecidableEq tid] (f g : tid → phase)
    (update : ∀ t, (if A = t then Holding else f t) = g t) (h : f B = Waiting) : g B = Waiting := by
  grind

example (f : phase → Nat) (hw : f Waiting = 0) (hh : f Holding = 0) (ht : f Terminated = 0) :
    ∀ x, f x = 0 := by
  simp only [phase_EnumClass.forall_phase]
  exact ⟨hw, hh, ht⟩

example (f : tid → phase) (h : ∃ t, f t = Holding) (ha : f A = Waiting) (hb : f B = Waiting) :
    False := by
  fail_if_success grind
  simp only [tid_EnumClass.exists_tid] at h
  grind

example (Q : phase → Prop) : (∃ x, Q x) ↔ Q Waiting ∨ Q Holding ∨ Q Terminated := by
  fail_if_success (solve | simp)
  exact phase_EnumClass.exists_phase

example {α : Type} [singleton_EnumClass α] (Q : α → Prop) :
    ((∀ x, Q x) ↔ Q singleton_EnumClass.P) ∧ ((∃ x, Q x) ↔ Q singleton_EnumClass.P) :=
  ⟨singleton_EnumClass.forall_singleton, singleton_EnumClass.exists_singleton⟩

end

-- Preserve value projections even when they have the default names of the expansion lemmas.
enum label = {forall_label, exists_label}
example {α : Type} [label_EnumClass α] (Q : α → Prop) :
    ((∀ x, Q x) ↔ Q forall_label ∧ Q exists_label) ∧
    ((∃ x, Q x) ↔ Q forall_label ∨ Q exists_label) :=
  ⟨label_EnumClass.forall_label_1, label_EnumClass.exists_label_1⟩

enum pcT = {
  p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
  p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33,
  p34, p35, p36, p37, p38
}

example {pcT : Type} [pcT_EnumClass pcT] (x : pcT) (ha : x = p3) (hb : x = p37) : False := by
  grind

example {pcT : Type} [pcT_EnumClass pcT] (_h : (p3 : pcT) = p3) : True := by
  fail_if_success (exfalso; grind)
  trivial

-- Two instances over the same carrier may name their values differently.
example {pcT : Type} [i : pcT_EnumClass pcT] [j : pcT_EnumClass pcT]
    (_h : i.p3 = j.p37) : True := by
  fail_if_success (exfalso; grind)
  trivial

end EnumGrind

namespace EnumLogicNames
abbrev And (_ _ : Prop) : Prop := False
abbrev Or (_ _ : Prop) : Prop := False

veil module Spec
enum color = {red, blue}
example {α : Type} [color_EnumClass α] (Q : α → Prop) :
    ((∀ x, Q x) ↔ Q red ∧ Q blue) ∧ ((∃ x, Q x) ↔ Q red ∨ Q blue) :=
  ⟨color_EnumClass.forall_color, color_EnumClass.exists_color⟩
end Spec
end EnumLogicNames
