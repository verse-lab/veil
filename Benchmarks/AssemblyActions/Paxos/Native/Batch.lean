module

public import Allowed
public import Responses

@[expose] public section

namespace PaxosNative
open GenericLace.Native

/-- All four kinds of action with their runtime arguments. The second word
of a response label is a pointer to a slot in the current snapshot. -/
inductive Action where
  | prepare (b : W)
  | propose (b : W)
  | respond (phase : W) (slot : Slot)

/-- The three domains of the nondeterministic choices in Phase 2a are
independent. No table of candidates, enabled actions or edges is needed. -/
structure Parameters where
  count : Nat
  values : List W
  quorums : List (List Bool)
  selections : List (List (W × Bool))

namespace Parameters

def pair (selected : List (W × Bool)) (required : List Bool) :=
  selected.zipWith (fun a r => Member.mk a.1 a.2 r) required

def candidate (xs : List Row) (b v : W) (q : List Bool) (c : List (W × Bool)) : List Row :=
  if allowed ⟨xs, pair c q, b, v⟩ = 1 then request 2 b v xs else []

def run (p : Parameters) (xs : List Row) : Action → List Row
  | .prepare b => request 1 b 0 xs
  | .propose b => p.values.flatMap fun v =>
      p.quorums.flatMap fun q => p.selections.flatMap (candidate xs b v q)
  | .respond phase s => responses phase s xs

def expand (p : Parameters) (xs : List Row) (ls : List Action) :=
  ls.flatMap (p.run xs)

/-- Capacity in rows, independent of which actions are enabled. -/
def bound (p : Parameters) (n : Nat) : Action → Nat
  | .prepare _ => 1
  | .propose _ => p.values.length * (p.quorums.length * p.selections.length)
  | .respond .. => n

def capacity (p : Parameters) (n : Nat) (ls : List Action) :=
  (ls.map (p.bound n)).sum

def WellFormed (p : Parameters) (xs : List Row) (ls : List Action) :=
  p.count < 2 ^ 64 ∧ xs.length * 40 < 2 ^ 64 ∧
  (∀ x ∈ xs, x.bal.toNat < 2^63 ∧ x.prior.toNat < 2^63) ∧
  (∀ q ∈ p.quorums, q.length = p.count) ∧
  (∀ c ∈ p.selections, c.length = p.count) ∧
  (∀ l ∈ ls, match l with
    | .prepare b | .propose b => b.toNat < 2^63
    | .respond phase s => (phase = 1 ∨ phase = 2) ∧ s.maximum.toNat < 2^63)

theorem candidate_le (xs : List Row) (b v : W) (q : List Bool) (c : List (W × Bool)) :
    (candidate xs b v q c).length ≤ 1 := by
  unfold candidate request
  split
  · split <;> simp
  · simp

theorem flatMap_le {α β} {f : α → List β} (ls : List α) (n : Nat)
    (h : ∀ a ∈ ls, (f a).length ≤ n) : (ls.flatMap f).length ≤ ls.length * n := by
  induction ls with
  | nil => simp
  | cons a keys ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    specialize ih tail
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem run_le (p : Parameters) (xs : List Row) (l : Action) :
    (p.run xs l).length ≤ p.bound xs.length l := by
  cases l with
  | prepare b => simp only [run, bound, request]; split <;> simp
  | respond phase slot => simpa [run, bound, responses] using
      List.length_filter_le (triggered phase slot) xs
  | propose b =>
    apply flatMap_le
    intro v _
    apply flatMap_le
    intro q _
    simpa using flatMap_le (f := candidate xs b v q) p.selections 1 (fun _ _ => candidate_le ..)

theorem expand_le (p : Parameters) (xs : List Row) (ls : List Action) :
    (p.expand xs ls).length ≤ p.capacity xs.length ls := by
  induction ls with
  | nil => simp [expand, capacity]
  | cons l ls ih =>
    simpa only [expand, capacity, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons] using Nat.add_le_add (p.run_le xs l) ih

end Parameters

end PaxosNative
