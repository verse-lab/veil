module

public import Capacity
public import PassBudget
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPrune

/-! A bound on the total space and time of the queue, preserving
the exact order of the reference rechecks and early witness return. -/
@[expose] public section

namespace GenericLasso.Interned.Prune
open Lasso Lasso.InternNat

variable {σ : Type u} {L : Type w} {μ : Type x}
    [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]
    {cs : CompiledSpec σ L} {expand : ExpansionFn σ L μ}
    {k n : Nat} {qs : List (Candidate σ)} {m : μ} {r : Result σ μ}

namespace Budget

omit [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ] in
theorem atBits (cs : CompiledSpec σ L) (bits : Nat) (qs : List (Candidate σ)) :
    mass (cs.atBits bits) qs = mass cs qs := by
  induction qs with
  | nil => rfl
  | cons c qs ih => rw [mass,mass,ih]; rfl

theorem child {c : Candidate σ} {res : PassResult σ μ}
    (run : candidateRunM cs expand c m = some res) :
    let a := res.2.1
    a.live.size + a.dead.size ≤ c.states.toList.length ∧
    c.states.toList.length + mass cs a.pending.toList ≤ cost cs c ∧
    Ready a.pending.toList := by
  unfold candidateRunM at run
  obtain ⟨count,charge,live⟩ :=
    pass c.states.toList (cs.atBits c.regions) c.regions _ (by
      intro st q _ v hv
      obtain ⟨⟨t,marks⟩,keep,rfl⟩ := Array.mem_map.mp hv
      exact Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr (Array.mem_filter.mp keep).2))
      _ _ _ (fun _ h => h) run
  rw [atBits] at charge
  refine ⟨count,?_,live⟩
  have pos := positive cs c.regions
  change _ ≤ _ * (perVertex cs c.regions - 1) at charge
  have space := Nat.le_trans charge (Nat.mul_le_mul_right _
    (show res.2.1.dead.size ≤ c.states.toList.length by omega))
  rw [Nat.mul_sub,Nat.mul_one] at space
  have := root_le cs c
  unfold cost at *
  omega

end Budget

open Budget

/-- No additional execution assumption is needed to size the queue.
One header and one root slot per unit of mass suffice. -/
theorem Checks.fits (h : Checks cs expand n qs m r) (room : mass cs qs ≤ k) :
    Fits cs expand k n qs m r := by
  induction h generalizing k with
  | empty => exact .empty _ _ _
  | @hit n qs m m' a anchor stem c run =>
    rw [mass] at room
    exact .hit (Nat.le_trans (root_le cs c) (Nat.le_of_add_right_le room)) run
  | @more n qs m m' a c result run rest ih =>
    rw [mass] at room
    obtain ⟨count,charge,_⟩ := child run
    dsimp only at count charge
    refine .more (by omega) run count (ih ?_)
    rw [append]
    omega

theorem Fits.explored (h : Fits cs expand k n qs m r) :
    n ≤ r.2.1 ∧ r.2.1 ≤ n + k := by
  induction h with
  | empty => exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  | hit room run =>
    have count := (child run).1
    dsimp only at count ⊢
    omega
  | more _ _ _ _ ih => omega

theorem Checks.explored (h : Checks cs expand n qs m r) :
    n ≤ r.2.1 ∧ r.2.1 ≤ n + mass cs qs := (h.fits (Nat.le_refl _)).explored

end GenericLasso.Interned.Prune
