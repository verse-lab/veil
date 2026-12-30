module

public import PaxosPrepareSpec
public import PaxosResponderSpec
public import PaxosScan
public import PaxosChecksSpec

@[expose] public section

namespace PaxosExecution
open Veil Paxos

variable {A V Q : Type} {n : Nat} {L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]
  [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]
  [Repr A] [Repr V] [Display V] [Enumeration V] [Display Q] [Enumeration Q]
  [Display L] [Display C] [Enumeration C]
  [∀ (a : A) (q : Q), Decidable (a ∈ q)]

local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "R" => Theory A V Q n L C
local notation "S" => State (FieldConcreteType A V Q n L C)
local notation "K" => Label A V Q n L C

open PaxosPrepare PaxosResponder

/-- All four actions. The machine kernels decide which candidate transitions
to emit. Lean still constructs the candidate lists and updates the state. -/
def execute (label : K) (_ : R) (s : S) :
    TsilT (PeDivM (List Choice)) (Except Int Unit × S) :=
  match label with
  | .Phase1a b =>
      if prepare (present b s) (.ofNat 64 b.val) = 1 then
        [([], DivM.res (.ok (),send b s))] else []
  | .Phase1b a =>
      ((TSet.toList (s.msgs : L)).filter fun m =>
        decide (enabled 1 (tag m) (ballot m.ballot) (ballot (FinmapLike.get s.maxBal a)) = 1)
      ).flatMap fun m => [([], DivM.res (.ok (),promise a m.ballot s))]
  | .Phase2a b => PaxosPropose.proposals b s
  | .Phase2b a =>
      ((TSet.toList (s.msgs : L)).filter fun m =>
        decide (enabled 2 (tag m) (ballot m.ballot) (ballot (FinmapLike.get s.maxBal a)) = 1)
      ).flatMap fun m => [([], DivM.res (.ok (),
         vote a m.ballot (match m with | .phase2a _ v => v | _ => default) s))]

/-- Equality includes the exact order and multiplicity of the successful
steps, any assertion failures and all four mutable fields of every target. -/
theorem actions_correct (bound : n + 2 ≤ 2^64) :
    letI : LogSwitch := ⟨false⟩
    Paxos.NextAct.extracted R S A V Q n L C = execute := by
  letI : LogSwitch := ⟨false⟩
  funext k r s
  cases r
  cases k with
  | Phase1a b => exact prepare_correct b s (Nat.lt_of_lt_of_le b.isLt bound)
  | Phase1b a => exact promise_correct a s bound
  | Phase2a b => exact PaxosPropose.proposals_correct b s bound
  | Phase2b a => exact vote_correct a s bound

theorem transitions_correct (s : S) (bound : n + 2 ≤ 2^64) :
    letI : LogSwitch := ⟨false⟩
    (Paxos.enumerableTransitionSystem A V Q n L C {}).tr {} s =
      Extract.transitionsOfLabelsRev execute (fun l _ => l) {} s
        (Enumeration.allValues : List K).reverse ⟨[], []⟩ := by
  letI : LogSwitch := ⟨false⟩
  rw [← actions_correct (A := A) (V := V) (Q := Q) (L := L) (C := C) bound]
  rfl

end PaxosExecution
