module

public import WitnessWalker
import all Kraken.Separation

/-! The validation walk starts with an identity reply, rejects a failed
edge check immediately, and otherwise leaves exactly the three summary
words for the shared selector. Every query carries its physical source. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Std.ExtHashMap Lasso Stack Stitch

variable {σ : Type u} {L : Type w} [BEq σ] (s : Snapshot σ L)

def answer (closing : Option σ) (e : σ × σ) : Answer :=
  match closing with
  | none => {Answer.init with present := present s e}
  | some _ => ⟨present s e,(s.cs.spec.regionSuccs s.cs.restrict e.1).contains e.2,Summary.edge s e⟩

def evaluate (closing : Option σ) (tally : Summary) : List (σ × σ) → Option Summary
  | [] => some tally
  | e::es =>
    let a := answer s closing e
    if a.present && a.admitted then evaluate closing (tally.add a.edge) es else none

def walk (closing : Option σ) (xs : List σ) : Option Summary :=
  evaluate s closing (.start s) (pairs closing xs)

theorem stem_passes (xs : List σ) :
    walk s none xs = some (Summary.start s) ↔ (pairs none xs).all (present s) := by
  rw [walk]
  generalize pairs none xs = es
  induction es with
  | nil => simp [evaluate]
  | cons e es ih =>
    have skip : (Summary.start s).add Answer.init.edge = Summary.start s :=
      congrArg Walker.tally (Walker.merge_init ⟨⟨0,0,0,0⟩,.start s⟩)
    simp only [evaluate,answer,show Answer.init.admitted = true from rfl,Bool.and_true,skip,
      List.all_cons,Bool.and_eq_true]
    split <;> simp_all only [false_and,true_and,reduceCtorEq]

theorem loop_passes (head : σ) (xs : List σ) :
    (∃ x, walk s (some head) xs = some x ∧ Summary.test s x) ↔
      (pairs (some head) xs).all (admitted s) ∧
      Summary.test s (fold s (.start s) (pairs (some head) xs)) := by
  rw [walk]
  generalize pairs (some head) xs = es
  generalize Summary.start s = tally
  induction es generalizing tally with
  | nil => simp [evaluate,fold]
  | cons e es ih =>
    rw [evaluate,fold,List.all_cons]
    have eq : ((answer s (some head) e).present && (answer s (some head) e).admitted) =
        admitted s e := rfl
    by_cases ok : admitted s e
    · simp only [eq,ok,ite_true,Bool.true_and]
      exact ih _
    simp only [eq,ok,ite_false,Bool.false_and,Bool.false_eq_true,false_and,reduceCtorEq,
      exists_false,iff_self]

theorem passes_iff [Hashable σ] [Inhabited σ] (fit : FitsSpec s) (stem loop : List σ) :
    s.passes stem loop ↔
      shape s.starts stem loop ∧ walk s none stem = some (Summary.start s) ∧
      ∃ head x, loop.head? = some head ∧ walk s (some head) loop = some x ∧ Summary.test s x := by
  rw [←check_iff fit,stem_passes]
  cases stem with
  | nil => simp [check,shape]
  | cons a as =>
    cases loop with
    | nil => simp [check,shape]
    | cons b bs =>
      simp only [check,shape,Bool.and_eq_true,List.head?_cons,Option.some.injEq]
      rw [←loop_passes]
      grind

def closePtr (ptr : σ → W) (closing : Option σ) := (closing.map ptr).getD 0

def beginWalk (ptr : σ → W) (p : W) (closing : Option σ) (xs : List σ) : Walker :=
  ⟨⟨p,endAt p xs.length 8,closePtr ptr closing,0⟩,.start s⟩

inductive Pending (ptr : σ → W) (closing : Option σ) (pool : Region) (edges : List (σ × σ))
    (result : Option Summary) :
    Walker × Status → Prop
  | done {x} (eq : result = some x.tally) : Pending ptr closing pool edges result (x,.done)
  | invalid {x} (eq : result = none) : Pending ptr closing pool edges result (x,.invalid)
  | ask {x a b dst} (edge : (a,b) ∈ edges)
      (src : ∃ T, pool = wordAt (x.cur.head-8) (ptr a) ⋆ T)
      (target : x.cur.probe = ptr b)
      (neighbor : x.Neighbor dst pool)
      (more : Pending ptr closing pool edges result (x.step (answer s closing (a,b)) dst)) :
      Pending ptr closing pool edges result (x,.ask)

variable {s} {ptr : σ → W} {closing : Option σ} {pool : Region} {x : Walker}

omit [BEq σ] in
theorem suffix_mem {a : σ} {xs : List σ} {p : W}
    (mem : ∃ T, pool = wordsAt p ((a::xs).map ptr) ⋆ T) :
    (∃ T, pool = wordAt p (ptr a) ⋆ T) ∧
    (∃ T, pool = wordsAt (p+8) (xs.map ptr) ⋆ T) := by
  obtain ⟨T,eq⟩ := mem
  rw [List.map_cons,wordsAt,sep_assoc] at eq
  exact ⟨⟨_,eq⟩,⟨_,eq.trans (sep_comm_l _ _ _)⟩⟩

theorem plan (s : Snapshot σ L) (xs : List σ) (small : xs.length < 2 ^ 60)
    (close : ∀ a ∈ closing, ptr a ≠ 0) (tail : x.cur.tail = closePtr ptr closing)
    (stop : x.cur.stop = endAt x.cur.head xs.length 8)
    (mem : ∃ T, pool = wordsAt x.cur.head (xs.map ptr) ⋆ T) (reply : Answer)
    {edges : List (σ × σ)} (covered : pairs closing xs ⊆ edges) :
    ∃ dst, x.Neighbor dst pool ∧
    Pending s ptr closing pool edges (if reply.present && reply.admitted then
      evaluate s closing (x.tally.add reply.edge) (pairs closing xs) else none) (x.step reply dst) := by
  induction xs generalizing x reply with
  | nil =>
    have eq : x.cur.stop = x.cur.head := by simpa [endAt] using stop
    refine ⟨0,fun h => False.elim (h eq.symm),?_⟩
    rw [Walker.step]
    split
    · simp only [Walker.next,Walker.merge,eq,ite_true]
      exact .done rfl
    exact .invalid rfl
  | cons a xs ih =>
    obtain ⟨src,rest⟩ := suffix_mem mem
    have has : x.cur.head ≠ x.cur.stop := by rw [stop];exact stop_ne (by simp) small
    rw [List.length_cons,endAt_succ] at stop
    have go (b : σ) (word : W)
        (pair : pairs closing (a::xs) = (a,b) :: pairs closing xs)
        (ask : (x.merge reply).next word = ((x.merge reply).advance (ptr b),.ask))
        (neighbor : x.Neighbor word pool) : ∃ dst, x.Neighbor dst pool ∧
          Pending s ptr closing pool edges (if reply.present && reply.admitted then
            evaluate s closing (x.tally.add reply.edge) (pairs closing (a::xs)) else none) (x.step reply dst) := by
      refine ⟨word,neighbor,?_⟩
      rw [Walker.step]
      split
      · let y := (x.merge reply).advance (ptr b)
        have readable : ∃ T, pool = wordAt (y.cur.head-8) (ptr a) ⋆ T := by
          simp only [y,Walker.advance,Walker.merge,BitVec.add_sub_cancel]
          exact src
        rw [pair] at covered
        obtain ⟨next,h,plan⟩ := ih (x := y) (by simp at small;omega) tail stop rest
          (answer s closing (a,b)) (fun e he => covered (List.mem_cons_of_mem _ he))
        rw [ask,pair,evaluate]
        exact .ask (covered List.mem_cons_self) readable rfl h plan
      exact .invalid rfl
    cases xs with
    | nil =>
      have last : x.cur.stop = x.cur.head+8 := by simpa [endAt] using stop
      have empty (dst : W) : x.Neighbor dst pool := fun _ h => False.elim (h last.symm)
      cases closing with
      | none =>
        refine ⟨0,empty 0,?_⟩
        rw [Walker.step]
        split
        · have zero : x.cur.tail = 0 := tail
          simp only [Walker.next,Walker.merge,has,ite_false,last.symm,zero,ite_true]
          exact .done rfl
        exact .invalid rfl
      | some b =>
        have nz := close b rfl
        have endp : x.cur.tail = ptr b := tail
        apply go b 0 rfl _ (empty 0)
        simp only [Walker.next,Walker.merge,has,ite_false,last.symm,endp,nz,ite_true]
    | cons b bs =>
      have more : x.cur.head+8 ≠ x.cur.stop := by
        rw [stop];exact stop_ne (by simp) (by simp at small ⊢;omega)
      apply go b (ptr b) rfl _ (fun _ _ => (suffix_mem rest).1)
      simp only [Walker.next,Walker.merge,has,more,ite_false]

end GenericLasso.Interned.Path.Validate
