module

public import Cursor
public import Actions
import all Examples.TLA.Raft

/-! The scheduler exhausts the seven unary and binary label families,
then hands off to the three bag actions. Enumeration includes same-peer
attempts regardless of whether an action will be enabled. -/
@[expose] public section

namespace RaftCursor
open Veil Raft RaftTimeout RaftActions

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat}

def position : Action n → Position
  | .Restart i => ⟨0,i.val,0⟩
  | .Timeout i => ⟨1,i.val,0⟩
  | .RequestVote i j => ⟨2,i.val,j.val⟩
  | .AppendEntries i j => ⟨3,i.val,j.val⟩
  | .BecomeLeader i => ⟨4,i.val,0⟩
  | .ClientRequest i => ⟨5,i.val,0⟩
  | .AdvanceCommitIndex i => ⟨6,i.val,0⟩
  | .Receive => ⟨7,0,0⟩
  | .DuplicateMessage => ⟨8,0,0⟩
  | .DropMessage => ⟨9,0,0⟩

theorem position_injective {a b : Action n} (h : position a = position b) : a = b := by
  cases a <;> cases b <;> simp_all [position, Fin.ext_iff]

def unary (n tag : Nat) : List Position :=
  (List.range n).map fun i => ⟨tag,i,0⟩

def binary (n tag : Nat) : List Position :=
  (List.range n).flatMap fun i => (List.range n).map fun j => ⟨tag,i,j⟩

def labels (n : Nat) : List Position :=
  unary n 0 ++ (unary n 1 ++ (binary n 2 ++ (binary n 3 ++ (unary n 4 ++ (unary n 5 ++ unary n 6)))))

theorem schedule :
    (Enumeration.allValues : List (Action n)).map position =
      labels n ++ [⟨7,0,0⟩,⟨8,0,0⟩,⟨9,0,0⟩] := by
  have ids : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [Enumeration.allValues, List.map_append, List.map_map, List.map_flatMap,
    Function.comp_def, labels, unary, binary, List.map_cons, List.map_nil, List.append_assoc,
    ids, List.flatMap_map]
  rfl

inductive Walk (n : Nat) : Position → List Position → Position → Prop
  | nil (x) : Walk n x [] x
  | step {c xs last} (ok : valid n c) (rest : Walk n (advance n c) xs last) :
    Walk n c (c :: xs) last

theorem Walk.append {x y z xs ys} (a : Walk n x xs y) (b : Walk n y ys z) :
    Walk n x (xs ++ ys) z := by
  induction a with
  | nil => exact b
  | step h _ ih => exact .step h (ih b)

private theorem repeatRows (first : Nat → Position) (chunk : Nat → List Position)
    (last : Position) (pos : 0 < n)
    (row : ∀ i, i < n → Walk n (first i) (chunk i)
      (if i+1 = n then last else first (i+1))) :
    Walk n (first 0) ((List.range n).flatMap chunk) last := by
  have go (k i : Nat) (count : i+(k+1)=n) :
      Walk n (first i) ((List.range' i (k+1)).flatMap chunk) last := by
    induction k generalizing i with
    | zero =>
      simpa [List.range'_succ,count] using row i (by omega)
    | succ k ih =>
      have part := row i (by omega)
      rw [ite_eq_right (by omega : i+1 ≠ n)] at part
      rw [List.range'_succ, List.flatMap_cons]
      exact part.append (ih (i+1) (by omega))
  have start := go (n-1) 0 (by omega)
  simpa [Nat.sub_add_cancel pos, List.range_eq_range'] using start

private theorem each (first : Nat → Position) (last : Position) (pos : 0 < n)
    (ok : ∀ i, i < n → valid n (first i))
    (step : ∀ i, i < n → advance n (first i) = if i+1 = n then last else first (i+1)) :
    Walk n (first 0) ((List.range n).map first) last := by
  have runs := repeatRows first (fun i => [first i]) last pos (by
    intro i hi
    rw [← step i hi]
    exact .step (ok i hi) (.nil _))
  have flatten (xs : List Nat) : xs.flatMap (fun i => [first i]) = xs.map first := by
    induction xs <;> simp_all
  rwa [flatten] at runs

private theorem unaryWalk (pos : 0 < n) (tag : Nat) (small : tag < 7)
    (notPair : tag ≠ 2 ∧ tag ≠ 3) : Walk n ⟨tag,0,0⟩ (unary n tag) ⟨tag+1,0,0⟩ := by
  refine each (fun i => ⟨tag,i,0⟩) _ pos ?_ ?_
  · intro i hi; exact ⟨small,hi,pos⟩
  · intro i hi; simp [advance, notPair.1, notPair.2]

private theorem binaryWalk (pos : 0 < n) (tag : Nat) (pair : tag = 2 ∨ tag = 3) :
    Walk n ⟨tag,0,0⟩ (binary n tag) ⟨tag+1,0,0⟩ := by
  refine repeatRows (fun i => ⟨tag,i,0⟩)
    (fun i => (List.range n).map fun j => ⟨tag,i,j⟩) _ pos ?_
  intro i hi
  refine each (fun j => ⟨tag,i,j⟩) _ pos ?_ ?_
  · intro j hj; exact ⟨by simp; omega,hi,hj⟩
  · intro j hj; simp only [advance, pair, true_and]; split <;> simp_all

theorem ordered (pos : 0 < n) : Walk n ⟨0,0,0⟩ (labels n) ⟨7,0,0⟩ :=
  (unaryWalk pos 0 (by decide) (by decide)).append
    ((unaryWalk pos 1 (by decide) (by decide)).append
      ((binaryWalk pos 2 (by decide)).append
        ((binaryWalk pos 3 (by decide)).append
          ((unaryWalk pos 4 (by decide) (by decide)).append
            ((unaryWalk pos 5 (by decide) (by decide)).append
              (unaryWalk pos 6 (by decide) (by decide)))))))

end RaftCursor
