module

public import Drain
import all Lasso.InternNat.Check

/-! Each successful execution preserves the first-pass auxiliary state.
In particular its dead set is still available for the stem of a witness
found during a recheck. The expansion state can change on every row,
including on a restricted pass. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open Lasso Lasso.InternNat

inductive Result (σ : Type u) (μ : Type x) [BEq σ] [Hashable σ] where
  | direct (anchor : σ) (stem : List σ) (aux : StreettAuxF σ) (final : μ)
  | empty (aux : StreettAuxF σ) (mid : μ) (n : Nat) (final : μ)
  | candidate (aux : StreettAuxF σ) (mid : μ) (anchor : σ) (wit : Array σ)
      (ws : Array (Array σ)) (wopts : Array Nat) (c : Candidate σ) (n : Nat) (final : μ)

variable {σ : Type u} {L : Type w} {μ : Type x} [BEq σ] [Hashable σ]

def Result.state : Result σ μ → μ
  | .direct _ _ _ final | .empty _ _ _ final | .candidate _ _ _ _ _ _ _ _ final => final

def Result.explored : Result σ μ → Nat
  | .direct _ _ aux _ => aux.live.size + aux.dead.size
  | .empty _ _ n _ | .candidate _ _ _ _ _ _ _ n _ => n

def Result.first : Result σ μ → StreettAuxF σ
  | .direct _ _ aux _ | .empty aux _ _ _ | .candidate aux _ _ _ _ _ _ _ _ => aux

def Result.map {ν : Type y} (decode : μ → ν) : Result σ μ → Result σ ν
  | .direct anchor stem aux final => .direct anchor stem aux (decode final)
  | .empty aux mid n final => .empty aux (decode mid) n (decode final)
  | .candidate aux mid anchor wit ws wopts c n final =>
      .candidate aux (decode mid) anchor wit ws wopts c n (decode final)

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

inductive Search (cs : CompiledSpec σ L) (expand : μ → σ → Expansion σ × μ)
    (kept : Prune.ExpansionFn σ L μ) (init : List σ) (st : μ) : Result σ μ → Prop where
  | direct {anchor stem aux final}
      (first : streettRunM cs 0 expand init st = some (some (anchor, stem), aux, final)) :
      Search cs expand kept init st (.direct anchor stem aux final)
  | empty {aux mid n final}
      (first : streettRunM cs 0 expand init st = some (none, aux, mid))
      (prune : pruneLoopM cs kept (aux.live.size + aux.dead.size) aux.pending.toList mid =
        some (none, n, final)) :
      Search cs expand kept init st (.empty aux mid n final)
  | candidate {aux mid anchor wit ws wopts c n final}
      (first : streettRunM cs 0 expand init st = some (none, aux, mid))
      (prune : pruneLoopM cs kept (aux.live.size + aux.dead.size) aux.pending.toList mid =
        some (some (anchor, wit, ws, wopts, c), n, final)) :
      Search cs expand kept init st (.candidate aux mid anchor wit ws wopts c n final)

abbrev Fair := List (List (NNF.FairDisjunct Nat))
abbrev Spec := CompiledSpec Vertex (Std.HashSet Nat)

def compile (a : TGBA Nat) (dss : Fair) : Spec :=
  CompiledSpec.of (streettRSpecOfStep a (fun _ : Nat => (#[], ∅)) dss)

variable {τ : Type v}

abbrev Executes (sys : IdSys Nat τ) (a : TGBA Nat) (dss : Fair) (roots : List Nat)
    (st : St τ) (r : Result Vertex (St τ)) :=
  let cs := compile a dss
  Search cs (expand sys a cs) (keptExpand sys a cs) (TGBAProduct.initialStates a roots) st r

end GenericLasso.Interned.Outer
