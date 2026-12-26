module

public import Quorum

@[expose] public section

namespace PaxosNative
open Veil Paxos PaxosResponder GenericLace.Native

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
  split_ifs <;> simp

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

variable {A V Q : Type} {n : Nat} {L C : Type}
local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "S" => Paxos.State (FieldConcreteType A V Q n L C)
local notation "R" => Theory A V Q n L C
local notation "K" => Label A V Q n L C

def owner (k : Codec A V) (x : Row) : K :=
  if x.tag = 1 then .Phase1a (unpack n x.bal)
  else if x.tag = 2 then .Phase2a (unpack n x.bal)
  else if x.tag = 3 then .Phase1b (k.unpackAcc x.acc)
  else .Phase2b (k.unpackAcc x.acc)

variable [Ord A] [TSet (PaxosMsg A V n) L]
  [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

def encodeAction (k : Codec A V) (s : S) : K → Action
  | .Phase1a b => .prepare (ballot b)
  | .Phase1b a => .respond 1 (acceptor k s a)
  | .Phase2a b => .propose (ballot b)
  | .Phase2b a => .respond 2 (acceptor k s a)

variable [Enumeration V] [Enumeration Q] [Enumeration C]
  [∀ (a : A) (q : Q), Decidable (a ∈ q)]

def parameters (Q C : Type) [Membership A Q] [TSet A C] [Enumeration Q] [Enumeration C]
    [∀ (a : A) (q : Q), Decidable (a ∈ q)] (k : Codec A V) : Parameters :=
  let keys := (Enumeration.allValues : List A)
  ⟨keys.length,
   (Enumeration.allValues : List V).map (fun v => k.val (some v)),
   (Enumeration.allValues : List Q).map (fun q => keys.map fun a => decide (a ∈ q)),
   (Enumeration.allValues : List C).map (fun c => keys.map fun a => (k.acc a, TSet.contains a c))⟩

private theorem combine (k : Codec A V) (q : Q) (c : C) (keys : List A) :
    Parameters.pair (keys.map fun a => (k.acc a, TSet.contains a c))
      (keys.map fun a => decide (a ∈ q)) =
    keys.map (fun a => ⟨k.acc a, TSet.contains a c, decide (a ∈ q)⟩) := by
  induction keys <;> simp_all [Parameters.pair]

def runLabel (k : Codec A V) (s : S) (l : K) :=
  (parameters Q C k).run (messages k s) (encodeAction k s l)

theorem run_propose (k : Codec A V) (s : S) (b : B) :
    runLabel k s (.Phase2a b) = proposals k s b := by
  simp only [runLabel, encodeAction, parameters, Parameters.run, List.flatMap_map,
    Parameters.candidate, combine, proposals, query]
  rfl

theorem owner_eq (k : Codec A V) (s : S) (l : K) (bound : n + 2 ≤ 2^63) :
    ∀ x ∈ runLabel k s l, owner k x = l := by
  cases l with
  | Phase1a b =>
    simp only [runLabel, encodeAction, Parameters.run, request]
    split <;> simp [owner, unpack_ballot bound]
  | Phase2a b =>
    rw [run_propose]
    simp only [proposals, List.forall_mem_flatMap]
    intro v _ q _ c _
    split <;> simp [request, owner]
    rintro x _ _ rfl; simp [unpack_ballot bound]
  | Phase1b a | Phase2b a =>
    simp [runLabel, encodeAction, Parameters.run, responses, owner, reply, acceptor]
    rintro x y _ _ rfl; simp [k.acc_inv]

theorem well_formed (k : Codec A V) (s : S) (ls : List K) (bound : n + 2 ≤ 2^63)
    (span : (messages k s).length * 40 < 2 ^ 64)
    (short : (Enumeration.allValues : List A).length < 2 ^ 64) :
    (parameters Q C k).WellFormed (messages k s) (ls.map (encodeAction k s)) := by
  refine ⟨short, span, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨messages_fit k s bound _ hx, ?_⟩
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    cases m <;> first | apply ballot_fits bound | change 0 < 2 ^ 63; decide
  · simp [parameters]
  · simp [parameters]
  · simp only [List.forall_mem_map]
    intro l _
    cases l with
    | Phase1a b | Phase2a b => exact ballot_fits bound b
    | Phase1b a => exact ⟨.inl rfl, ballot_fits bound _⟩
    | Phase2b a => exact ⟨.inr rfl, ballot_fits bound _⟩

variable [Repr A] [Repr V] [Display V] [Display Q] [Display L] [Display C]

theorem execute_decode (k : Codec A V) (s : S) (l : K) :
    execute k l {} s = decode k s (runLabel k s l) := by
  cases l with
  | Phase2a b => rw [run_propose]; rfl
  | _ => rfl

def decoded (k : Codec A V) (s : S) (ys : List Row) : List (K × S) :=
  ys.map fun x => (owner k x, successor k s x)

private theorem add_results (k : Codec A V) (s : S) (l : K) (xs : List Row)
    (acc : Transitions K Int S) (h : ∀ x ∈ xs, owner k x = l) :
    Extract.transitionsOfLabelsRev.prependResults (fun (l : K) (_ : List Choice) => l)
      l (decode k s xs) acc =
    {acc with successes := decoded k s xs ++ acc.successes} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h, hs⟩ := List.forall_mem_cons.mp h
    change Extract.transitionsOfLabelsRev.prependResult l (.res (.ok (), successor k s x))
      (Extract.transitionsOfLabelsRev.prependResults _ l (decode k s xs) acc) = _
    rw [ih hs]
    simp [Extract.transitionsOfLabelsRev.prependResult, decoded, h]

private theorem accumulated (k : Codec A V) (s : S) (ls : List K)
    (acc : Transitions K Int S) (bound : n + 2 ≤ 2 ^ 63) :
    Extract.transitionsOfLabelsRev (execute k) (fun l _ => l) {} s ls acc =
    {acc with successes := decoded k s (ls.reverse.flatMap (runLabel k s)) ++ acc.successes} := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    rw [Extract.transitionsOfLabelsRev, execute_decode]
    have h := add_results k s l _ acc (owner_eq k s l bound)
    generalize hy : decode k s (runLabel k s l) = ys at h ⊢
    have aux (acc' : Transitions K Int S)
        (e : acc' = {acc with successes := decoded k s (runLabel k s l) ++ acc.successes}) :
        Extract.transitionsOfLabelsRev (execute k) (fun l _ => l) {} s ls acc' =
          {acc with successes := decoded k s ((l :: ls).reverse.flatMap (runLabel k s)) ++ acc.successes} := by
      rw [ih, e]; simp [decoded]
    cases ys with
    | nil => exact aux _ h
    | cons y ys =>
      cases ys with
      | nil => exact aux _ h
      | cons z zs => exact aux _ h

/-- Exact ordered transitions including their labels. The label is recovered
from the emitted row itself, without an extra label array or replay. -/
theorem expand_eq (k : Codec A V) (s : S) (bound : n + 2 ≤ 2^63) (law : FiltersInOrder M L) :
    letI : LogSwitch := ⟨false⟩
    let ys := (parameters Q C k).expand (messages k s)
      ((Enumeration.allValues : List K).map (encodeAction k s))
    (Paxos.enumerableTransitionSystem A V Q n L C {}).tr {} s = ⟨decoded k s ys, []⟩ := by
  letI : LogSwitch := ⟨false⟩
  rw [transitions_eq k s bound law, accumulated k s _ _ bound]
  simp [Parameters.expand, List.flatMap_map]
  rfl

end PaxosNative
