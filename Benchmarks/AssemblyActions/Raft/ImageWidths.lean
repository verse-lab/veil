module

public import Kraken.Layout

/-! A linear certificate for the width of every directive. Evaluating
`layout.size i` for every instruction through `List.getElem?` otherwise
makes the layout check quadratic in the length of the linked program. -/

@[expose] public section

namespace RaftImage
open Kraken

variable {I C : Type}

def Checked (fixWidth : Nat → Nat) : Program I C → List Nat → Bool
  | [], [] => true
  | .label _ :: ds, 0 :: ws => Checked fixWidth ds ws
  | .instr _ :: ds, w :: ws => fixWidth w == w && Checked fixWidth ds ws
  | _, _ => false

private theorem atPos (f : Nat → Nat) (p : Program I C) (ws : List Nat)
    (ok : Checked f p ws) (i : Nat) :
    ws[i]? = p[i]?.map (fun _ => match p[i]? with
      | some (.instr _) => f (ws[i]?.getD 0)
      | some (.label _) => 0
      | some (.byteArray a) => a.size
      | some (.word n _) => n
      | none => 0) := by
  induction p generalizing ws i with
  | nil => cases ws <;> simp_all [Checked]
  | cons d p ih =>
    cases ws with
    | nil => cases d <;> simp [Checked] at ok
    | cons w ws =>
      cases d with
      | instr instr =>
        simp only [Checked, Bool.and_eq_true, beq_iff_eq] at ok
        cases i with
        | zero => simp [ok.1]
        | succ i => exact ih ws ok.2 i
      | label name =>
        cases w with
        | zero =>
          simp only [Checked] at ok
          cases i with
          | zero => rfl
          | succ i => exact ih ws ok i
        | succ w => simp [Checked] at ok
      | _ => simp [Checked] at ok

theorem measured (p : Program I C) (l : Layout p) (ws : List Nat) (f : Nat → Nat)
    (width : ∀ i, l.instrSize i = f (ws[i]?.getD 0)) (ok : Checked f p ws) :
    p.mapIdx (fun i _ => l.size i) = ws := by
  rw [List.mapIdx_eq_iff]
  intro i
  simp only [Layout.size, width]
  exact atPos f p ws ok i

theorem fits (p : Program I C) (l : Layout p) (ws : List Nat) (f : Nat → Nat)
    (width : ∀ i, l.instrSize i = f (ws[i]?.getD 0)) (ok : Checked f p ws)
    (size : ws.sum < 2 ^ 64) : @Program.size _ _ p l < 2 ^ 64 := by
  unfold Program.size
  rw [measured p l ws f width ok]
  exact size

/-- A collision would fail the check. No assumption about the modulus
or injectivity of the code function is used. -/
def key (modulus : Nat) (s : String) : Nat :=
  s.toList.foldl (fun (n : Nat) c => n*128 + c.toNat) 0 % modulus

def fresh (seen : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => !seen.testBit k && fresh (seen ||| 2^k) ks

private theorem unique (xs : List Nat) (seen : Nat) (h : fresh seen xs) :
    xs.Nodup ∧ ∀ x ∈ xs, seen.testBit x = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨rest, unused⟩ := ih _ h.2
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at unused
    refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_,rest⟩, ?_⟩
    · simpa using (unused x hx).2
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact (unused y hy).1

theorem distinct (xs : List String) (m : Nat) (codes : List Nat)
    (mapped : xs.map (key m) = codes) (h : fresh 0 codes) : xs.Nodup := by
  have nodup := (unique _ _ h).1
  rw [← mapped] at nodup
  clear h mapped
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    exact List.nodup_cons.mpr ⟨fun hx => nodup.1 (List.mem_map_of_mem hx), ih nodup.2⟩

end RaftImage
