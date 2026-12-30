module

public import PassArena
public import Lasso.SCC.DijkstraSCC
import all Lasso.SCC.DijkstraSCC
import all Kraken.Separation

/-! Eager SCC merges for the crossing route. The list is the open
Dijkstra root array in reverse order, with the current root first.
On a back edge the incoming marks of each discarded root are folded
into the accumulator. The retained root's incoming marks stay out. -/

@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso GenericLace.Native Stack Loop Std.ExtHashMap

namespace RootStack

def merge (target full : Nat) : List RootEntry → Nat → List RootEntry × Bool
  | [], _ => ([], false)
  | r :: rs, bits =>
    let acquired := bits ||| r.acc
    if target < r.root ∧ rs ≠ [] then
      merge target full rs (acquired ||| r.entry)
    else
      ({r with acc := acquired} :: rs, acquired == full)

private theorem merge_roots (target full : Nat) (rs : Array RootEntry) (r : RootEntry) (bits : Nat) :
    merge target full (r :: rs.toList.reverse) bits =
      let (xs, p, a, e) := dijkstraMergeRoots target rs r.root (bits ||| r.acc) r.entry
      (⟨p, a, e⟩ :: xs.toList.reverse, a == full) := by
  rw [merge, dijkstraMergeRoots.eq_def]
  by_cases lt : target < r.root
  · cases h : rs.back? with
    | none =>
      rw [Array.back?_eq_none_iff] at h
      subst rs
      simp [lt]
    | some s =>
      obtain ⟨ys, rfl⟩ := Array.back?_eq_some_iff.mp h
      simp only [lt, ite_true, Array.pop_push, Array.toList_push,
        List.reverse_append, List.reverse_singleton, List.singleton_append, ne_eq,
        List.cons_ne_nil, not_false_eq_true, and_self]
      exact merge_roots target full ys s ((bits ||| r.acc) ||| r.entry)
  · simp [lt]
termination_by rs.size
decreasing_by simp_all

variable {σ : Type u} [BEq σ] [Hashable σ]

theorem update (aux : DijkstraAux σ) (marks : Std.HashSet Nat) (to : σ) (n : Nat) :
    let (a, found) := dijkstraUpdate n aux marks to
    merge (aux.liveIndex.getD to 0) ((1 <<< n) - 1) aux.roots.toList.reverse
      (marksToBitmask marks) = (a.roots.toList.reverse, found) := by
  unfold dijkstraUpdate
  cases h : aux.roots.back? with
  | none => simp [Array.back?_eq_none_iff.mp h, merge]
  | some r =>
    obtain ⟨rs, eq⟩ := Array.back?_eq_some_iff.mp h
    simp only [eq, Array.pop_push, Array.toList_push, List.reverse_append, List.reverse_singleton,
      List.singleton_append, merge_roots, Nat.or_comm (marksToBitmask marks)]

def fits (r : RootEntry) : Prop :=
  r.root < 2 ^ 63 ∧ r.acc < 2 ^ 64 ∧ r.entry < 2 ^ 64

theorem merge_fits (target full : Nat) (rs : List RootEntry) (bits : Nat)
    (small : ∀ r ∈ rs, fits r) (limit : bits < 2 ^ 64) :
    (merge target full rs bits).1.length ≤ rs.length ∧
      (∀ r ∈ (merge target full rs bits).1, fits r) := by
  induction rs generalizing bits with
  | nil => simp [merge]
  | cons r rs ih =>
    obtain ⟨root, acc, entry⟩ := small r List.mem_cons_self
    have acquired := Nat.or_lt_two_pow limit acc
    have tail : ∀ x ∈ rs, fits x := fun x hx => small _ (List.mem_cons_of_mem _ hx)
    rw [merge]
    split
    · obtain ⟨len, fits⟩ := ih _ tail (Nat.or_lt_two_pow acquired entry)
      exact ⟨Nat.le.step len, fits⟩
    · refine ⟨Nat.le_refl _, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨root, acquired, entry⟩
      exact tail _ hx

def top (base : W) (n : Nat) := endAt base n 24

def slot (p : W) (r : RootEntry) :=
  liveSlot p (.ofNat 64 r.root) (.ofNat 64 r.acc) (.ofNat 64 r.entry)

def used (base : W) : List RootEntry → Region
  | [] => emp
  | x :: xs => slot (top base xs.length) x ⋆ used base xs

def heap (base : W) (rs : List RootEntry) (capacity : Nat) : Region :=
  used base rs ⋆ idleLive (top base rs.length) (capacity - rs.length)

theorem top_zero (base : W) : top base 0 = base := by simp [top, endAt]

theorem top_next (base : W) (n : Nat) : top base (n+1) = top base n + 24 :=
  Loop.next _ _ _

theorem top_ne (base : W) {n : Nat} (size : n * 24 < 2 ^ 64) (ne : n ≠ 0) :
    top base n ≠ base := by
  have neq := Loop.distinct base (n := n) (k := 0) 24 (by decide)
    (Nat.pos_of_ne_zero ne) size
  change top base 0 ≠ top base n at neq
  rw [top_zero] at neq
  exact Ne.symm neq

end RootStack
end GenericLasso.Interned.Cross
