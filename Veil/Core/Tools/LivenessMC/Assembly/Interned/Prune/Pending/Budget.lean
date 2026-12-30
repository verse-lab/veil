module

public import Drain
import all Lasso.SCC.StreettPrune

/-! A failed SCC chooses only one uncommitted conjunct. Its siblings
all commit that same conjunct, so each child loses the entire factor
for the conjunct, even when the candidate's state set did not shrink. -/
@[expose] public section

namespace GenericLasso.Interned.Prune.Budget
open Lasso Lasso.InternNat

def span (starts : Array Nat) (i : Nat) := starts[i+1]! - starts[i]!

def occupied (bits lo hi : Nat) :=
  (List.range' lo (hi-lo)).any (fun i => bits.testBit i)

def factor (starts : Array Nat) (bits i : Nat) :=
  if occupied bits starts[i]! starts[i+1]! then 1 else span starts i + 1

def product (starts : Array Nat) (bits : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => product starts bits i * factor starts bits i

variable {σ : Type u} {L : Type w} (cs : CompiledSpec σ L)

def perVertex (bits : Nat) := product cs.conjunctStart bits (cs.conjunctStart.size-1)

private theorem occupied_eq (bits lo hi : Nat) : occupied bits lo hi = anyBitIn bits lo hi := by
  apply Bool.eq_iff_iff.mpr
  rw [occupied,List.any_eq_true,anyBitIn_eq_true_iff]
  simp only [List.mem_range'_1]
  constructor
  · rintro ⟨i,⟨a,b⟩,set⟩
    exact ⟨i,a,by omega,set⟩
  · rintro ⟨i,a,b,set⟩
    exact ⟨i,⟨a,by omega⟩,set⟩

private theorem factor_pos (a : Array Nat) (bits i : Nat) : 1 ≤ factor a bits i := by
  unfold factor
  split <;> omega

private theorem product_pos (a : Array Nat) (bits n : Nat) : 1 ≤ product a bits n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.mul_le_mul ih (factor_pos a bits n)

theorem positive (bits : Nat) : 1 ≤ perVertex cs bits := product_pos _ _ _

private theorem factor_le (a : Array Nat) (bits i o : Nat) :
    factor a (bits ||| (1 <<< o)) i ≤ factor a bits i := by
  simp only [factor,occupied_eq]
  by_cases occupied : anyBitIn bits a[i]! a[i+1]! = true
  · obtain ⟨k,lo,hi,set⟩ := anyBitIn_eq_true_iff.mp occupied
    have more : anyBitIn (bits ||| (1 <<< o)) a[i]! a[i+1]! = true :=
      anyBitIn_eq_true_iff.mpr ⟨k,lo,hi,testBit_or_shift.mpr (.inl set)⟩
    rw [ite_eq_left occupied,ite_eq_left more]; omega
  rw [ite_eq_right occupied]
  split <;> omega

private theorem product_le (a : Array Nat) (bits o n : Nat) :
    product a (bits ||| (1 <<< o)) n ≤ product a bits n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.mul_le_mul ih (factor_le _ _ _ _)

private theorem commit (a : Array Nat) (bits o j n : Nat) (hj : j < n)
    (fresh : anyBitIn bits a[j]! a[j+1]! = false)
    (lo : a[j]! ≤ o) (hi : o < a[j+1]!) :
    product a (bits ||| (1 <<< o)) n * (span a j + 1) ≤ product a bits n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [product,product]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | rfl
    · rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul (ih lt) (factor_le _ _ _ _)
    · have set : anyBitIn (bits ||| (1 <<< o)) a[j]! a[j+1]! = true :=
        anyBitIn_eq_true_iff.mpr ⟨o,lo,hi,testBit_or_shift.mpr (.inr rfl)⟩
      simp only [factor,occupied_eq,set,fresh,Bool.false_eq_true,ite_true,ite_false,Nat.mul_one]
      exact Nat.mul_le_mul_right _ (product_le _ _ _ _)

private theorem linear (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem product_bound (a : Array Nat) (bits n : Nat) (mono : ∀ i < n, a[i]! ≤ a[i+1]!) :
    product a bits n ≤ 2^a[n]! := by
  induction n with
  | zero => exact Nat.one_le_pow _ _ (by decide)
  | succ n ih =>
    have step : a[n]! + span a n = a[n+1]! := Nat.add_sub_of_le (mono n (Nat.lt_succ_self _))
    rw [← step,Nat.pow_add,product]
    refine Nat.mul_le_mul (ih (fun i hi => mono i (by omega))) (Nat.le_trans ?_ (linear _))
    unfold factor
    split <;> omega

theorem upper [BEq σ] (wf : cs.WF) (bits : Nat) : perVertex cs bits ≤ 2^cs.numOptions := by
  rw [perVertex,wf.conjunctStart_size,Nat.add_sub_cancel,wf.numOptions_eq]
  apply product_bound
  intro i hi
  rw [wf.start_succ i hi]
  omega

variable [BEq σ] [Hashable σ]

def cost (c : Candidate σ) := c.states.toList.length * perVertex cs c.regions

def mass (cs : CompiledSpec σ L) : List (Candidate σ) → Nat
  | [] => 0
  | c :: cs' => cost cs c + mass cs cs'

theorem append (xs ys : List (Candidate σ)) :
    mass cs (xs ++ ys) = mass cs xs + mass cs ys := by
  induction xs with
  | nil => simp [mass]
  | cons c xs ih => rw [List.cons_append,mass,mass,ih,Nat.add_assoc]

theorem root_le (c : Candidate σ) : c.states.toList.length ≤ cost cs c :=
  Nat.le_mul_of_pos_right _ (positive cs _)

omit [BEq σ] [Hashable σ] in
private theorem live_size (seen hi o : Nat) (acc : Array Nat) :
    (liveOptionsIn cs seen o hi acc).size ≤ acc.size + (hi-o) := by
  induction o, acc using liveOptionsIn.induct (cs := cs) (marksSeen := seen) (hi := hi) with
  | case1 x acc hx ih =>
    rw [liveOptionsIn, ite_eq_left hx]
    refine Nat.le_trans ih ?_
    split
    · rw [Array.size_push]
      omega
    · omega
  | case2 x acc hx =>
    rw [liveOptionsIn, ite_eq_right hx]; omega

omit [BEq σ] [Hashable σ] in
private theorem blame (bits ra ms : Nat) {opts : Array Nat} (i : Nat)
    (fail : firstUnsatFrom cs bits ra ms i = some opts) :
    ∃ j, j < cs.conjunctStart.size - 1 ∧ opts.size ≤ span cs.conjunctStart j ∧
      ∀ o ∈ opts, perVertex cs (bits ||| (1 <<< o)) * (span cs.conjunctStart j + 1) ≤
        perVertex cs bits := by
  induction i using firstUnsatFrom.induct (cs := cs) (bits := bits) (regionAlive := ra)
    (marksSeen := ms) with
  | case1 x hx hsome ih =>
    rw [firstUnsatFrom,ite_eq_left hx,ite_eq_left hsome] at fail
    exact ih fail
  | case2 x hx hnone hcom =>
    rw [firstUnsatFrom,ite_eq_left hx,ite_eq_right hnone,ite_eq_left hcom] at fail
    cases fail
    exact ⟨x,hx,Nat.zero_le _,by simp⟩
  | case3 x hx hnone hcom =>
    rw [firstUnsatFrom,ite_eq_left hx,ite_eq_right hnone,ite_eq_right hcom] at fail
    cases fail
    refine ⟨x,hx,by simpa [span] using
      (live_size cs ms cs.conjunctStart[x+1]! cs.conjunctStart[x]! #[]),?_⟩
    intro o ho
    rcases (mem_liveOptionsIn _ _ _).mp ho with none|⟨lo,hi,_⟩
    · simp at none
    exact commit _ _ _ _ _ hx (Bool.eq_false_iff.mpr hcom) lo hi
  | case4 x hx =>
    rw [firstUnsatFrom,ite_eq_right hx] at fail
    contradiction

private def enqueue (bits : Nat) (states : Std.HashSet σ)
    (ps : Array (Candidate σ)) (o : Nat) : Array (Candidate σ) :=
  if states.isEmpty || bits.testBit o then ps else ps.push ⟨states,bits ||| (1 <<< o)⟩

private theorem fold (states : Std.HashSet σ) (bits limit : Nat)
    (ps : Array (Candidate σ)) (opts : List Nat)
    (ok : ∀ o ∈ opts, perVertex cs (bits ||| (1 <<< o)) ≤ limit) :
    mass cs (opts.foldl (enqueue bits states) ps).toList ≤
      mass cs ps.toList + states.toList.length * (limit * opts.length) := by
  induction opts generalizing ps with
  | nil => simp
  | cons o os ih =>
    rw [List.foldl_cons]
    refine Nat.le_trans (ih _ (fun x hx => ok x (List.mem_cons_of_mem _ hx))) ?_
    have child := Nat.mul_le_mul_left states.toList.length (ok o List.mem_cons_self)
    rw [List.length_cons,Nat.mul_succ,Nat.mul_add]
    unfold enqueue
    split
    · omega
    rw [Array.toList_push,append,mass,mass,cost]
    dsimp only
    omega

variable [LawfulBEq σ] [LawfulHashable σ]

private theorem size_scc (a : Array σ) (pos : Nat) :
    (sccSetOf a pos).toList.length ≤ a.size - pos := by
  have nd : (sccSetOf a pos).toList.Nodup :=
    (Std.HashSet.distinct_toList (m := _)).imp (fun h => by simpa using h)
  have incl : (sccSetOf a pos).toList ⊆ a.toList.drop pos := by
    intro q hq
    rw [Std.HashSet.mem_toList,sccSetOf,mem_sccSet] at hq
    exact hq
  simpa using nd.length_le_of_subset incl

/-- All the newly queued options together consume at most the released
slice's budget, minus one unit per vertex for the current pass. -/
theorem charge (bits ra ms : Nat) (a : Array σ) (pos : Nat) (ps : Array (Candidate σ))
    {opts : Array Nat} (fail : firstUnsatisfied cs bits ra ms = some opts) :
    mass cs (opts.foldl (fun qs o =>
      let c : Candidate σ := ⟨sccSetOf a pos,bits ||| (1 <<< o)⟩
      if c.states.isEmpty || bits.testBit o then qs else qs.push c) ps).toList ≤
      mass cs ps.toList + (a.size-pos) * (perVertex cs bits - 1) := by
  obtain ⟨j,_,le,unit⟩ := blame cs bits ra ms 0 fail
  let limit := (perVertex cs bits - 1) / opts.size
  have ok : ∀ o ∈ opts.toList, perVertex cs (bits ||| (1 <<< o)) ≤ limit := by
    intro o ho
    have mem : o ∈ opts := by simpa using ho
    obtain ⟨k,hk,_⟩ := Array.getElem_of_mem mem
    apply (Nat.le_div_iff_mul_le (by omega : 0 < opts.size)).mpr
    have head := unit o mem
    rw [Nat.mul_succ] at head
    have := positive cs (bits ||| (1 <<< o))
    exact Nat.le_trans (Nat.mul_le_mul_left _ le) (by omega)
  rw [← Array.foldl_toList]
  refine Nat.le_trans (fold cs _ bits limit ps opts.toList ok) (Nat.add_le_add_left ?_ _)
  rw [Array.length_toList]
  exact Nat.mul_le_mul (size_scc a pos) (Nat.div_mul_le_self _ _)

end GenericLasso.Interned.Prune.Budget
