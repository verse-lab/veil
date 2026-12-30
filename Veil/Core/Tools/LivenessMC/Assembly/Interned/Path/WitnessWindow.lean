module

public import WitnessCursor
import all Kraken.Separation

/-! A frontier is a contiguous window in a growing physical queue. All
of its paths are backed by parent links in the occupied prefix. Enlarging
that prefix preserves these links, even across a level boundary. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Stack Std.ExtHashMap

variable {σ : Type u}

theorem end_add (p : W) (n k : Nat) (stride : W) :
    endAt p (n+k) stride = endAt (endAt p n stride) k stride := by
  simp [endAt,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]

theorem end_ne {p : W} {n : Nat} (nz : n ≠ 0) (fit : n < 2 ^ 60) :
    p ≠ endAt p n 16 := by
  intro eq
  have h := congrArg (fun w : W => (w-p).toNat) eq
  have mul : n * (16 : W).toNat < 2^64 := by change n*16 < 2^64; omega
  rw [endAt,BitVec.sub_self,BitVec.toNat_zero,BitVec.add_comm,BitVec.add_sub_cancel,
    BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt mul] at h
  change 0 = n*16 at h
  omega

theorem queue_append (p : W) (xs ys : List (W × W)) :
    queue p (xs ++ ys) = queue p xs ⋆ queue (endAt p xs.length 16) ys := by
  induction xs generalizing p with
  | nil => simp [queue,endAt,emp_sep]
  | cons x xs ih =>
    obtain ⟨q,parent⟩ := x
    rw [List.cons_append,List.length_cons,endAt_succ,queue,queue,ih,sep_assoc,sep_assoc]

def pushes (ptr : σ → W) (parent : W) (xs : List σ) :=
  xs.map (fun q => (ptr q,parent))

theorem queue_cells (ptr : σ → W) (d parent : W) (xs : List σ) (slots : List (W × W)) :
    queue d (cells ptr parent xs slots) =
      queue d (pushes ptr parent xs) ⋆ queue (endAt d xs.length 16) (slots.drop xs.length) := by
  rw [cells,queue_append,List.length_map];rfl

def Clear (p : W) (n : Nat) := ∀ i, i < n → endAt p i 16 ≠ 0

theorem Clear.drop {p : W} {n : Nat} (clear : Clear p n) (k : Nat) :
    Clear (endAt p k 16) (n-k) := by
  intro i hi
  rw [←end_add]
  exact clear _ (by omega)

inductive Window (ptr : σ → W) (keys : List σ) (pool : Region) : W → Frontier σ → Prop
  | nil {p} : Window ptr keys pool p []
  | cons {p q qs path} (nz : p ≠ 0) (known : q ∈ keys)
      (here : ∃ R, pool = wordAt p (ptr q) ⋆ R)
      (head : path.head? = some q)
      (chain : Chain ptr pool p path)
      (tail : Window ptr keys pool (p+16) qs) :
      Window ptr keys pool p ((q,path)::qs)

variable {ptr : σ → W} {keys : List σ} {pool extra : Region}
  {p : W} {xs ys : Frontier σ}

theorem Window.frame (w : Window ptr keys pool p xs) :
    Window ptr keys (pool ⋆ extra) p xs := by
  induction w with
  | nil => exact .nil
  | cons nz known here head chain tail ih =>
    obtain ⟨R,eq⟩ := here
    exact .cons nz known ⟨R ⋆ extra,by rw [eq,sep_assoc]⟩ head chain.frame ih

theorem Window.append (a : Window ptr keys pool p xs)
    (b : Window ptr keys pool (endAt p xs.length 16) ys) :
    Window ptr keys pool p (xs ++ ys) := by
  induction a with
  | nil => simpa [endAt] using b
  | cons nz known here head chain tail ih =>
    rw [List.length_cons,endAt_succ] at b
    exact .cons nz known here head chain (ih b)

theorem Window.pushed {parent : W} {path : List σ} (src : Chain ptr pool parent path)
    (xs : List σ) (covered : xs ⊆ keys) (clear : Clear p xs.length) :
    Window ptr keys (pool ⋆ queue p (pushes ptr parent xs)) p (xs.map (fun q => (q,q::path))) := by
  induction xs generalizing pool p with
  | nil => exact .nil
  | cons q qs ih =>
    have nz : p ≠ 0 := by simpa [endAt] using clear 0 (by simp)
    let cell := wordAt p (ptr q) ⋆ wordAt (p+8) parent
    let tail := queue (p+16) (pushes ptr parent qs)
    let full := pool ⋆ queue p (pushes ptr parent (q::qs))
    have shape : full = wordAt p (ptr q) ⋆ (wordAt (p+8) parent ⋆ (pool ⋆ tail)) := by
      unfold full pushes tail
      rw [List.map_cons,queue]
      ac_rfl
    refine .cons nz (covered List.mem_cons_self) ⟨_,shape⟩ rfl (.cons nz shape src.frame) ?_
    have rest : Clear (p+16) qs.length := by
      intro i hi
      have := clear (i+1) (by simpa using hi)
      rwa [endAt_succ] at this
    have right := ih (pool := pool ⋆ cell) src.frame
      (fun _ h => covered (List.mem_cons_of_mem _ h)) rest
    have order : full = (pool ⋆ cell) ⋆ tail := by rw [shape]; unfold cell; ac_rfl
    rw [show pool ⋆ queue p (pushes ptr parent (q::qs)) = _ from order]
    exact right

variable [BEq σ] [Hashable σ]

def available (keys : List σ) (stamp : W) (seen : σ → W) :=
  (keys.filter (fun q => seen q != stamp)).length

theorem subset (domain : Std.HashSet σ) (parent stamp : W) (seen : σ → W) (xs : List σ) :
    (enqueue domain parent stamp seen xs).2 ⊆ xs := by
  induction xs generalizing seen with
  | nil => exact List.Subset.refl _
  | cons q qs ih =>
    rw [enqueue]
    split
    · exact List.cons_subset_cons _ (ih _)
    · exact List.subset_cons_of_subset _ (ih _)

variable [LawfulBEq σ]

omit [Hashable σ] in
private theorem decrease (stamp : W) (seen : σ → W) (q : σ) (new : seen q ≠ stamp)
    (keys : List σ) (nd : keys.Nodup) (inKeys : q ∈ keys) :
    available keys stamp (mark stamp q seen) + 1 = available keys stamp seen := by
  unfold available
  induction keys with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp inKeys with eq | inside
    · subst x
      have tail : xs.filter (fun y => mark stamp q seen y != stamp) = xs.filter (fun y => seen y != stamp) := by
        apply List.filter_congr
        intro y hy
        have ne : q ≠ y := by intro eq; apply miss; exact eq.symm ▸ hy
        simp [mark,ne]
      rw [List.filter_cons,List.filter_cons,tail]
      simp [mark,new]
    · have ne : q ≠ x := fun eq => miss (eq ▸ inside)
      have same : mark stamp q seen x = seen x := by simp [mark,ne]
      rw [List.filter_cons,List.filter_cons,same]
      have := ih nd inside
      split <;> try simp only [List.length_cons]
      all_goals omega

theorem capacity (domain : Std.HashSet σ) {parent : W} (nz : parent ≠ 0) (stamp : W)
    (seen : σ → W) (xs : List σ) (covered : xs ⊆ keys) (nd : keys.Nodup) :
    let r := enqueue domain parent stamp seen xs
    r.2.length + available keys stamp r.1 ≤ available keys stamp seen := by
  induction xs generalizing seen with
  | nil => simp [enqueue]
  | cons x xs ih =>
    have tail : xs ⊆ keys := fun _ h => covered (List.mem_cons_of_mem _ h)
    rw [enqueue]
    split
    · rename_i keep
      have eq := decrease stamp seen x (keep.2.resolve_left nz) keys nd (covered List.mem_cons_self)
      have := ih (mark stamp x seen) tail
      simp only [List.length_cons]
      omega
    · exact ih seen tail

end GenericLasso.Interned.Path
