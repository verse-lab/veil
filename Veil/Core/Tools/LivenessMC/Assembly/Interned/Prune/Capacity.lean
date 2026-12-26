module

public import Drain
import all Lasso.InternNat.Check

/-! Storage accounting for the controller. An exhausted recheck can
spend at most one root slot and one batch header per vertex of its
input set. The unspent part of the bound is available to later passes. -/
@[expose] public section

namespace GenericLasso.Interned.Prune
open Lasso Lasso.InternNat

variable {σ : Type u} {L : Type w} {μ : Type x}
    [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]
    (cs : CompiledSpec σ L) (expand : ExpansionFn σ L μ)

inductive Fits : Nat → Nat → List (Candidate σ) → μ → Result σ μ → Prop where
  | empty (budget n : Nat) (m : μ) : Fits budget n [] m (none,n,m)
  | hit {budget n qs m m' a anchor stem} {c : Candidate σ}
      (room : c.states.toList.length ≤ budget)
      (run : candidateRunM cs expand c m = some (some (anchor, stem), a, m')) :
      Fits budget n (c :: qs) m
        (some (anchor,a.witness,a.witnessSuccs,a.witnessOpts,c), n+a.live.size+a.dead.size, m')
  | more {budget n qs m m' a result} {c : Candidate σ}
      (room : c.states.toList.length ≤ budget)
      (run : candidateRunM cs expand c m = some (none, a, m'))
      (count : a.live.size + a.dead.size ≤ c.states.toList.length)
      (rest : Fits (budget - c.states.toList.length) (n+a.live.size+a.dead.size) (a.pending.toList ++ qs) m' result) :
      Fits budget n (c :: qs) m result

variable {cs expand}

theorem Fits.checks {k n qs m r} (h : Fits cs expand k n qs m r) :
    Checks cs expand n qs m r := by
  induction h with
  | empty => exact .empty _ _
  | hit _ run => exact .hit run
  | more _ run _ _ ih => exact .more run ih

end GenericLasso.Interned.Prune
