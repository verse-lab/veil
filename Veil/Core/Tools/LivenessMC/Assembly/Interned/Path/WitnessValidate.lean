module

public import WitnessFair
import all Lasso.SCC.StreettPrune
import all Lasso.AbstractSpec.LassoCheck

/-! The report validator traverses the actual stem and loop in order.
Only the loop closes. One pass over its edges checks both graph membership
tests and accumulates the three words used by the final acceptance test. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Lasso Stitch

variable {σ : Type u} {L : Type w}

def pairs (close : Option σ) : List σ → List (σ × σ)
  | [] => []
  | [x] => close.toList.map (x,·)
  | x :: y :: xs => (x,y) :: pairs close (y :: xs)

theorem pairs_close (a : σ) (xs : List σ) :
    pairs (some a) xs = xs.zip (xs.tail ++ [a]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [pairs,ih]
      rfl

theorem pairs_eq [Inhabited σ] (x : σ) (xs : List σ) :
    pairs (some x) (x::xs) = cycleEdges (x::xs) := by
  rw [pairs_close,cycleEdges]
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_zip,List.getElem_map,List.getElem_range]
  have lt : i < (x :: xs).length := by simpa using hj
  have sm := Nat.mod_lt (i+1) (show (x :: xs).length > 0 by simp)
  rw [getElem!_pos _ i lt,getElem!_pos (x :: xs) _ sm]
  congr 1
  by_cases h : i < xs.length
  · simp only [Nat.mod_eq_of_lt (show i + 1 < (x :: xs).length by simp;omega),List.tail_cons,List.getElem_append_left h,List.getElem_cons_succ]
  have le : i = xs.length := by simp at lt;omega
  subst i
  simp

theorem carries_eq [Inhabited σ] [Hashable σ] (marks : σ → σ → MarkSet) (xs : List σ) (i : Nat) :
    cycleCarries marks xs i = true ↔ ∃ e ∈ cycleEdges xs, i ∈ marks e.1 e.2 := by
  simp only [cycleCarries,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨j,hj,h⟩
    have hm := Nat.mod_lt (j+1) (show xs.length > 0 by omega)
    rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hm] at h
    refine ⟨_,mem_cycleEdges_iff.mpr ⟨j,hj,rfl⟩,?_⟩
    rw [getElem!_pos _ j hj,getElem!_pos xs _ hm]
    exact Std.HashSet.mem_iff_contains.mpr h
  · rintro ⟨e,he,h⟩
    obtain ⟨j,hj,rfl⟩ := mem_cycleEdges_iff.mp he
    have hm := Nat.mod_lt (j+1) (show xs.length > 0 by omega)
    refine ⟨j,hj,?_⟩
    rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hm]
    rw [getElem!_pos _ j hj,getElem!_pos xs _ hm] at h
    exact Std.HashSet.mem_iff_contains.mp h

def covered (marks : σ → σ → MarkSet) : List (σ × σ) → W
  | [] => 0
  | e::es => lo (marks e.1 e.2) ||| covered marks es

theorem bit (marks : σ → σ → MarkSet) (es : List (σ × σ)) (i : Nat) (lt : i < 64) :
    (covered marks es).getLsbD i ↔ ∃ e ∈ es, i ∈ marks e.1 e.2 := by
  induction es with
  | nil => simp [covered]
  | cons e es ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,lo,BitVec.getLsbD_ofNat,
        decide_eq_true lt,Bool.true_and,testBit_marksToBitmask]
    simp

theorem covered_iff [Inhabited σ] [Hashable σ] (marks : σ → σ → MarkSet) (xs : List σ)
    (n : Nat) (fit : n ≤ 64) :
    (List.range n).all (cycleCarries marks xs) = true ↔
      (covered marks (cycleEdges xs) &&& mask n) = mask n := by
  simp only [List.all_eq_true,List.mem_range,carries_eq]
  have set (i : Nat) (lt : i < 64) : (mask n).getLsbD i = decide (i < n) := by
    simp only [mask,BitVec.getLsbD_ofNat,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true lt,Bool.true_and]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [BitVec.getLsbD_and,set i lt]
    by_cases small : i < n
    · simp [small,(bit marks _ i lt).mpr (h i small)]
    simp [small]
  · intro eq i small
    have lt : i < 64 := by omega
    apply (bit marks _ i lt).mp
    have := congrArg (fun w : W => w.getLsbD i) eq
    simpa [set i lt,small] using this

variable [BEq σ] [Hashable σ] [Inhabited σ]

def present (s : Snapshot σ L) (e : σ × σ) := (s.succs e.1).contains e.2

def admitted (s : Snapshot σ L) (e : σ × σ) :=
  present s e && (s.cs.spec.regionSuccs s.cs.restrict e.1).contains e.2

omit [Inhabited σ] [Hashable σ] in
theorem stem_eq (s : Snapshot σ L) (xs : List σ) :
    (pairs none xs).all (present s) = chainOK s.succs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [pairs,List.all_cons,ih];rfl

omit [Hashable σ] in
theorem loop_eq (s : Snapshot σ L) (head x : σ) (xs : List σ) :
    (pairs (some head) (x::xs)).all (present s) =
      ((s.succs ((x::xs).getLast?.getD default)).contains head && chainOK s.succs (x::xs)) := by
  induction xs generalizing x with
  | nil => simp [pairs,present,chainOK]
  | cons y ys ih =>
    rw [pairs,List.all_cons,ih,chainOK]
    simp only [List.getLast?_cons_cons,present]
    ac_rfl

structure Summary where
  property : W
  alive : W
  seen : W

def Summary.add (x y : Summary) : Summary :=
  ⟨x.property ||| y.property, x.alive &&& y.alive, x.seen ||| y.seen⟩

def Summary.start (s : Snapshot σ L) : Summary :=
  ⟨0,mask s.cs.numOptions,0⟩

def Summary.edge (s : Snapshot σ L) (e : σ × σ) : Summary :=
  ⟨lo (s.edgeMarks e.1 e.2),.ofNat 64 (s.cs.edgeBits e),.ofNat 64 (s.cs.edgeBits e >>> s.cs.numOptions)⟩

def Summary.test (s : Snapshot σ L) (x : Summary) : Prop :=
  (x.property &&& mask s.cs.numMarks) = mask s.cs.numMarks ∧
  BitVec.ofNat 64 (selected s.cs x.alive x.seen).2 = 0

def summary (s : Snapshot σ L) (es : List (σ × σ)) : Summary :=
  ⟨covered s.edgeMarks es,alive s.cs es,seen s.cs es⟩

def fold (s : Snapshot σ L) (x : Summary) : List (σ × σ) → Summary
  | [] => x
  | e::es => fold s (x.add (.edge s e)) es

omit [BEq σ] [Hashable σ] [Inhabited σ] in
theorem fold_eq (s : Snapshot σ L) (es : List (σ × σ)) :
    fold s (.start s) es = summary s es := by
  have move (es : List (σ × σ)) (x y : Summary) :
      fold s (x.add y) es = x.add (fold s y es) := by
    induction es generalizing y with
    | nil => rfl
    | cons e es ih =>
      rw [fold,fold,←ih]
      simp only [Summary.add,BitVec.or_assoc,BitVec.and_assoc]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [fold,show (Summary.start s).add (.edge s e) = (Summary.edge s e).add (.start s) from by
      simp only [Summary.add,BitVec.or_comm,BitVec.and_comm],move,ih]
    rfl

structure FitsSpec (s : Snapshot σ L) : Prop where
  wf : s.cs.WF
  property : s.cs.numMarks ≤ 64
  options : s.cs.numOptions ≤ 64
  optMarks : s.cs.numOptMarks ≤ 64
  groups : s.cs.conjunctStart.size-1 < 2 ^ 64

def check (s : Snapshot σ L) : List σ → List σ → Prop
  | x::xs, y::ys =>
    s.starts.contains x ∧ ((x::xs).getLast?.getD default == y) ∧
    (pairs none (x::xs)).all (present s) ∧
    (pairs (some y) (y::ys)).all (admitted s) ∧
    Summary.test s (fold s (.start s) (pairs (some y) (y::ys)))
  | _, _ => False

theorem check_iff {s : Snapshot σ L} (fit : FitsSpec s) (stem loop : List σ) :
    check s stem loop ↔ s.passes stem loop := by
  cases stem with
  | nil => simp [check,Snapshot.passes,validLasso]
  | cons x xs =>
    cases loop with
    | nil => simp [check,Snapshot.passes,validLasso]
    | cons y ys =>
      have real : (pairs (some y) (y::ys)).all (admitted s) = true ↔
          (s.succs ((y::ys).getLast?.getD default)).contains y ∧
          chainOK s.succs (y::ys) ∧
          ∀ e ∈ cycleEdges (y::ys), (s.cs.spec.regionSuccs s.cs.restrict e.1).contains e.2 := by
        rw [←and_assoc,←Bool.and_eq_true,←loop_eq]
        simp only [List.all_eq_true,admitted,Bool.and_eq_true,pairs_eq,forall_and]
      have fair := fair_iff fit.wf fit.options fit.optMarks fit.groups (cycleEdges (y::ys))
      dsimp only at fair
      rw [check,real,stem_eq,fold_eq,pairs_eq,Snapshot.passes,Bool.and_eq_true,
          fair,validLasso]
      simp only [Summary.test,summary,alive_eq,seen_eq fit.wf,List.isEmpty_cons,Bool.not_false,
        Bool.and_eq_true,true_and,List.head?_cons,Option.getD_some,covered_iff _ _ _ fit.property]
      grind

end GenericLasso.Interned.Path.Validate
