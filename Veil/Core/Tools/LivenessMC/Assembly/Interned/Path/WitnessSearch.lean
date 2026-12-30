module

public import WitnessWindow
import all Kraken.Separation

/-! Termination and queue invariants for the event-driven search. A target
probe reads its vertex from the current level. Expansion is requested only
after *all* target probes in the level missed. Every probe and expansion
therefore has a physical slot from which its argument is obtained. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Lasso Stack Std.ExtHashMap

set_option maxHeartbeats 3000000

variable {σ : Type u} [BEq σ] [Hashable σ]

structure Query (σ : Type u) [BEq σ] [Hashable σ] where
  ptr : σ → W
  keys : List σ
  nd : keys.Nodup
  gen : W
  stamp : W
  tag : σ → W
  domain : Std.HashSet σ
  test : ∀ q ∈ keys, tag q = gen ↔ domain.contains q
  succs : σ → Array σ
  covered : ∀ q ∈ keys, (succs q).toList ⊆ keys
  short : ∀ q ∈ keys, (succs q).toList.length < 2^64
  target : σ → Bool

structure Buffer (σ : Type u) where
  seen : σ → W
  slots : List (W × W)
  pool : Region

namespace Query

variable (q : Query σ)

def Free (x : Cursor) (a : Buffer σ) :=
  available q.keys q.stamp a.seen ≤ a.slots.length ∧ Clear x.tail a.slots.length

def update (a : Buffer σ) (d par : W) (r : (σ → W) × List σ) : Buffer σ :=
  ⟨r.1,a.slots.drop r.2.length,a.pool ⋆ queue d (pushes q.ptr par r.2)⟩

def expand (a : Buffer σ) (x : Cursor) (v : σ) :=
  enqueue q.domain x.head q.stamp a.seen (q.succs v).toList

/-- Only probes, expansions, and the two terminal results. The rows are
quantified when discharging the linked ABI operations, so callers may
reuse a single scratch row instead of retaining a graph. -/
inductive Remaining (answer : Option (List σ)) : Buffer σ → Cursor × Event → Prop
  | empty {a x} (same : answer = none) : Remaining answer a (x,.empty)
  | found {a x path} (same : answer = some path.reverse) (chain : Chain q.ptr a.pool x.probe path) :
      Remaining answer a (x,.found)
  | probe {a x v} (known : v ∈ q.keys)
      (here : ∃ R, a.pool = wordAt x.probe (q.ptr v) ⋆ R)
      (hit : q.target v → ∃ path, answer = some path ∧ path.getLast? = some v)
      (rest : Remaining answer a (x.answer (q.target v))) :
      Remaining answer a (x,.probe)
  | expand {a x v} (nz : x.head ≠ 0) (known : v ∈ q.keys)
      (here : ∃ R, a.pool = wordAt x.head (q.ptr v) ⋆ R)
      (room : (q.expand a x v).2.length ≤ a.slots.length)
      (rest : let r := q.expand a x v
              Remaining answer (q.update a x.tail x.head r)
                (x.after x.head (endAt x.tail r.2.length 16))) :
      Remaining answer a (x,.expand)

variable {q} {a : Buffer σ} {x : Cursor} {front : Frontier σ} {answer : Option (List σ)}

private theorem scan_found {v : σ} {path : List σ}
    (win : Window q.ptr q.keys a.pool x.probe front)
    (endp : x.stop = endAt x.probe front.length 16)
    (small : front.length < 2^60)
    (hit : List.find? (fun p => q.target p.1) front = some (v,path)) :
    q.Remaining (some path.reverse) a (x,.probe) := by
  induction front generalizing x with
  | nil => simp at hit
  | cons pair front ih =>
    obtain ⟨z,zs⟩ := pair
    cases win
    rename_i nz known here chain head tail
    refine .probe known here ?_ ?_
    · intro yes
      simp [yes] at hit
      refine ⟨_,rfl,?_⟩
      rw [←hit.2,List.getLast?_reverse,head]
    rw [List.find?_cons] at hit
    rw [List.length_cons,endAt_succ] at endp
    rw [List.length_cons] at small
    by_cases found : q.target z
    · simp [found] at hit
      rw [Cursor.answer,ite_eq_left found]
      rw [← hit.2]
      exact .found rfl chain
    simp [found] at hit
    have ne : front.length ≠ 0 := by intro nil; simp [List.eq_nil_of_length_eq_zero nil] at hit
    have more : x.probe+16 ≠ x.stop := by rw [endp]; exact end_ne ne (by omega)
    rw [Cursor.answer,ite_eq_right found,ite_eq_right more]
    exact ih tail endp (by omega) hit

private theorem scan_miss
    (win : Window q.ptr q.keys a.pool x.probe front)
    (endp : x.stop = endAt x.probe front.length 16)
    (small : front.length < 2^60) (live : front ≠ [])
    (miss : List.find? (fun p => q.target p.1) front = none)
    (next : ∀ p, q.Remaining answer a ({x with probe := p},.expand)) :
    q.Remaining answer a (x,.probe) := by
  induction front generalizing x with
  | nil => contradiction
  | cons pair front ih =>
    obtain ⟨z,zs⟩ := pair
    cases win
    rename_i nz known here chain head tail
    rw [List.find?_cons] at miss
    rw [List.length_cons,endAt_succ] at endp
    rw [List.length_cons] at small
    have no : ¬q.target z := by intro yes; simp [yes] at miss
    refine .probe known here (fun h => (no h).elim) ?_
    simp only [Bool.eq_false_iff.mpr no] at miss
    rw [Cursor.answer,ite_eq_right no]
    by_cases empty : front = []
    · have eq : x.probe+16 = x.stop := by simp [endp,empty,endAt]
      rw [ite_eq_left eq]
      exact next x.probe
    have more : x.probe+16 ≠ x.stop := by
      rw [endp];exact end_ne (Nat.ne_of_gt (List.length_pos_iff.mpr empty)) (by omega)
    rw [ite_eq_right more]
    exact ih tail endp (by omega) empty miss next

def dispatch (x : Cursor) :=
  if x.head = x.stop then x.start else (x,.expand)

def Follow (q : Query σ) (answer : Option (List σ)) (seen : σ → W) (front : Frontier σ) :=
  ∀ (a : Buffer σ) (x : Cursor),
    a.seen = seen → q.Free x a → Window q.ptr q.keys a.pool x.head front →
    x.tail = endAt x.head front.length 16 →
    front.length + a.slots.length < 2 ^ 60 →
    q.Remaining answer a x.start

variable [LawfulBEq σ]

private theorem expand_level {suffix : Frontier σ} (free : q.Free x a)
    (win : Window q.ptr q.keys a.pool x.head front)
    (fresh : Window q.ptr q.keys a.pool x.stop suffix)
    (endp : x.stop = endAt x.head front.length 16)
    (tail : x.tail = endAt x.stop suffix.length 16)
    (small : front.length < 2 ^ 60)
    (bound : suffix.length + a.slots.length < 2 ^ 60)
    (next : let r := level q.domain q.succs q.stamp a.seen front
            q.Follow answer r.1 (suffix ++ r.2)) :
    q.Remaining answer a (dispatch x) := by
  induction front generalizing x a suffix with
  | nil =>
    have eq : x.head = x.stop := by simp [endp,endAt]
    rw [dispatch,ite_eq_left eq]
    simp only [level,List.append_nil] at next
    exact next a x rfl free (by rw [eq]; exact fresh) (by rwa [eq]) bound
  | cons pair front ih =>
    obtain ⟨v,path⟩ := pair
    have ne : x.head ≠ x.stop := by rw [endp];exact end_ne (by simp) small
    rw [dispatch,ite_eq_right ne]
    cases win
    rename_i nz known here chain head rest
    let r := q.expand a x v
    let b := q.update a x.tail x.head r
    let y := {x with head := x.head+16,tail := endAt x.tail r.2.length 16}
    let added := r.2.map (fun z => (z,z::path))
    have cap : r.2.length + available q.keys q.stamp r.1 ≤ a.slots.length :=
      Nat.le_trans (capacity q.domain nz q.stamp a.seen _ (q.covered _ known) q.nd) free.1
    have room := Nat.le_trans (Nat.le_add_right _ _) cap
    refine .expand nz known here room ?_
    dsimp only
    rw [Cursor.after,ite_eq_right nz]
    change q.Remaining answer b (dispatch y)
    have clear : Clear x.tail r.2.length := fun i h => free.2 i (Nat.lt_of_lt_of_le h room)
    have fresh' : Window q.ptr q.keys b.pool x.stop (suffix ++ added) := by
      apply fresh.frame.append
      rw [←tail]
      exact Window.pushed chain _ (List.Subset.trans (subset _ _ _ _ _) (q.covered v known)) clear
    have size : b.slots.length = a.slots.length-r.2.length := List.length_drop
    have ok : q.Free y b := by
      refine ⟨?_,?_⟩
      · rw [size]
        change available q.keys q.stamp r.1 ≤ _
        omega
      · rw [size]; exact free.2.drop _
    rw [List.length_cons,endAt_succ] at endp
    rw [List.length_cons] at small
    have len : (suffix ++ added).length = suffix.length + r.2.length := by
      simp only [added,List.length_append,List.length_map]
    refine ih ok rest.frame fresh' endp ?_ (by omega) (by rw [len,size];omega) ?_
    · rw [len,end_add]
      change endAt x.tail r.2.length 16 = endAt (endAt x.stop suffix.length 16) r.2.length 16
      rw [tail]
    · have eq : r = enqueue q.domain 1 q.stamp a.seen (q.succs v).toList := nonroot _ nz _ _ _
      simp only [level,←eq] at next
      dsimp only
      rw [List.append_assoc]
      exact next

private theorem missed (free : q.Free x a) (win : Window q.ptr q.keys a.pool x.head front)
    (tail : x.tail = endAt x.head front.length 16)
    (bound : front.length + a.slots.length < 2 ^ 60)
    (live : front ≠ [])
    (miss : List.find? (fun p => q.target p.1) front = none)
    (next : let r := level q.domain q.succs q.stamp a.seen front
            q.Follow answer r.1 r.2) :
    q.Remaining answer a x.start := by
  have ne : x.head ≠ x.tail := by
    rw [tail]; exact end_ne (Nat.ne_of_gt (List.length_pos_iff.mpr live)) (by omega)
  rw [Cursor.start,ite_eq_right ne]
  refine scan_miss win tail (by omega) live miss ?_
  intro p
  let y := {x with stop := x.tail,probe := p}
  have run := expand_level (q := q) (x := y) (a := a) (answer := answer)
    free win .nil tail (by simp [y,endAt]) (by omega) (by simp;omega) next
  rw [dispatch,ite_eq_right (show y.head ≠ y.stop from ne)] at run
  exact run

omit [LawfulBEq σ] in
private theorem exhausted (q : Query σ) (seen : σ → W) :
    q.Follow none seen [] := by
  intro a x same free win tail bound
  have eq : x.head = x.tail := by simp [tail,endAt]
  rw [Cursor.start,ite_eq_left eq]
  exact .empty rfl

theorem follow {seen : σ → W} (s : Search q.domain q.succs q.target q.stamp seen front answer) :
    q.Follow answer seen front := by
  induction s with
  | @found seen front v path hit =>
    intro a x same free win tail bound
    have ne : front.length ≠ 0 := by intro nil; simp [List.eq_nil_of_length_eq_zero nil] at hit
    have diff : x.head ≠ x.tail := by rw [tail];exact end_ne ne (by omega)
    rw [Cursor.start,ite_eq_right diff]
    exact scan_found win tail (by omega) hit
  | @empty seen front miss stop =>
    by_cases nil : front = []
    · rw [nil]; exact exhausted q seen
    intro a x same free win tail bound
    refine missed free win tail bound nil miss ?_
    dsimp only
    rw [same,stop]
    exact exhausted _ _
  | @next seen front answer miss more run ih =>
    have live : front ≠ [] := by intro nil; simp [nil,level] at more
    intro a x same free win tail bound
    refine missed free win tail bound live miss ?_
    rw [same]
    exact ih

variable [LawfulHashable σ]

def initial (q : Query σ) (starts : List σ) (seen : σ → W) :=
  enqueue q.domain 0 q.stamp seen starts

/-- The only capacity requirement is room for the original (possibly
repeated) seeds plus at most one new discovery for each key. -/
theorem complete (q : Query σ) (starts : List σ) (covered : starts ⊆ q.keys)
    (a : Buffer σ) (x : Cursor) (zero : x.head = x.tail)
    (fresh : ∀ v, a.seen v ≠ q.stamp)
    (room : starts.length + q.keys.length ≤ a.slots.length)
    (fit : a.slots.length < 2 ^ 60)
    (clear : Clear x.tail a.slots.length) :
    let r := q.initial starts a.seen
    r.2.length ≤ a.slots.length ∧
    q.Remaining (bfsFindPath q.domain q.succs starts q.target)
      (q.update a x.tail 0 r) (x.after 0 (endAt x.tail r.2.length 16)) := by
  intro r
  let b := q.update a x.tail 0 r
  have bound : r.2.length ≤ starts.length := by
    rw [show r.2 = _ from (seeds q.domain q.stamp a.seen starts).1]
    exact List.length_filter_le _ _
  have small : r.2.length ≤ a.slots.length := by omega
  refine ⟨small,?_⟩
  have layers := bfs_correct q.domain q.succs starts q.target q.stamp a.seen fresh
  let y := {x with tail := endAt x.tail r.2.length 16}
  let roots := r.2.map (fun v => (v,[v]))
  have size : b.slots.length = a.slots.length-r.2.length := List.length_drop
  have free : q.Free y b := by
    constructor
    · have max : available q.keys q.stamp b.seen ≤ q.keys.length := List.length_filter_le _ _
      omega
    · rw [size]; exact clear.drop _
  have win : Window q.ptr q.keys b.pool y.head roots := by
    change Window q.ptr q.keys b.pool x.head roots
    rw [zero]
    exact Window.pushed .root _ (List.Subset.trans (subset _ _ _ _ _) covered)
      (fun i h => clear i (Nat.lt_of_lt_of_le h small))
  rw [Cursor.after,ite_eq_left rfl]
  refine follow (q := q) layers b y rfl free win ?_ ?_
  · change endAt x.tail r.2.length 16 = endAt x.head roots.length 16
    simp [roots,zero]
  · change roots.length + b.slots.length < 2^60
    rw [size,show roots.length = r.2.length from List.length_map _]
    omega

end Query
end GenericLasso.Interned.Path
