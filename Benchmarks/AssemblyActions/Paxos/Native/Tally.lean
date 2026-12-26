module

public import Allowed

@[expose] public section

namespace PaxosNative
open GenericLace.Native (W)

def covers (u : Query) (ms : List Member) : Prop :=
  ∀ a ∈ ms, a.required = true →
    a.selected = true ∧ ∃ x ∈ u.rows, reports u.ballot a.key x = true

def total (u : Query) : List Member → Maxima → Maxima
  | [], r => r
  | a :: as, r => total u as (collect u a r).toMaxima

def within (r : Maxima) (h g : W) : Prop := r.high ≤ h ∧ r.matched ≤ g

def limit (v h g : W) (x : Row) : Prop := x.prior ≤ h ∧ (x.value = v → x.prior ≤ g)

theorem gather_missing (b v a : W) (xs : List Row) (t : Tally) :
    (gather b v a xs t).missing = false ↔ t.missing = false ∨ ∃ x ∈ xs, reports b a x = true := by
  induction xs generalizing t with
  | nil => simp [gather]
  | cons x xs ih =>
    rw [gather, ih]
    by_cases h : reports b a x = true
    · simp [update, h]
    · simp [update, h]

theorem collect_missing (u : Query) (a : Member) (r : Maxima) :
    (collect u a r).missing = false ↔
      (a.required = true → a.selected = true ∧ ∃ x ∈ u.rows, reports u.ballot a.key x = true) := by
  by_cases sel : a.selected = true <;> cases h : a.required <;>
    simp [collect, sel, h, gather_missing]

theorem tally_one (u : Query) (ms : List Member) (r : Maxima) :
    tally u ms r = 1 ↔ covers u ms ∧ permits u.ballot (total u ms r) = 1 := by
  induction ms generalizing r with
  | nil => simp [tally, total, covers]
  | cons a ms ih =>
    rw [tally, total, covers, List.forall_mem_cons, ← collect_missing u a r]
    cases (collect u a r).missing <;> simp
    exact ih _

theorem gather_limits (b v a : W) (xs : List Row) (t : Tally) (h g : W) :
    within (gather b v a xs t).toMaxima h g ↔
      within t.toMaxima h g ∧ ∀ x ∈ xs, reports b a x = true → limit v h g x := by
  induction xs generalizing t with
  | nil => simp [gather]
  | cons x xs ih =>
    rw [gather, ih, List.forall_mem_cons, ← and_assoc]
    apply and_congr_left'
    by_cases valid : reports b a x = true
    · by_cases eq : x.value = v <;>
        simp [update, valid, eq, within, limit, Std.max_le_iff] <;> grind
    · simp [update, valid]

theorem collect_limits (u : Query) (a : Member) (r : Maxima) (h g : W) :
    within (collect u a r).toMaxima h g ↔
      within r h g ∧ (a.selected = true →
        ∀ x ∈ u.rows, reports u.ballot a.key x = true → limit u.value h g x) := by
  by_cases sel : a.selected = true <;> simp [collect, sel, gather_limits]

theorem total_limits (u : Query) (ms : List Member) (r : Maxima) (h g : W) :
    within (total u ms r) h g ↔
      within r h g ∧ ∀ a ∈ ms, a.selected = true →
        ∀ x ∈ u.rows, reports u.ballot a.key x = true → limit u.value h g x := by
  induction ms generalizing r with
  | nil => simp [total]
  | cons a ms ih =>
    rw [total, ih, collect_limits, List.forall_mem_cons, and_assoc]

theorem permits_one (b : W) (r : Maxima) :
    permits b r = 1 ↔ r.high = 0 ∨ r.high = r.matched ∧ r.high < b := by
  rw [permits]
  split <;> simp_all

end PaxosNative
