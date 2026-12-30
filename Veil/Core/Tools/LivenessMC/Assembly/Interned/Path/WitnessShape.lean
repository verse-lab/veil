module

public import WitnessValidate
import all Kraken.Separation

/-! Initial membership and stem/loop overlap on contiguous output vectors. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u}

def shape [BEq σ] [Inhabited σ] (starts : List σ) : List σ → List σ → Bool
  | x::xs, y::_ => ((x::xs).getLast?.getD default == y) && starts.contains x
  | _, _ => false

def vectors (ptr : σ → W) (p a b : W) (starts stem loop : List σ) : Region :=
  wordsAt p (starts.map ptr) ⋆
    (wordsAt a (stem.map ptr) ⋆ wordsAt b (loop.map ptr))

theorem stop_ne {p : W} {n : Nat} (nz : n ≠ 0) (fit : n < 2 ^ 60) :
    p ≠ endAt p n 8 := by
  intro eq
  have h := congrArg (fun w : W => (w-p).toNat) eq
  have mul : n * (8 : W).toNat < 2^64 := by change n*8 < 2^64; omega
  rw [endAt,BitVec.sub_self,BitVec.toNat_zero,BitVec.add_comm,BitVec.add_sub_cancel,
    BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt mul] at h
  change 0 = n*8 at h
  omega

theorem endpoints [Inhabited σ] {a : W} {x : σ} {xs : List σ} {m : Mem 64} {R : Region}
    {ptr : σ → W} (h : (wordsAt a ((x::xs).map ptr) ⋆ R) m) :
    Cell a (ptr x) m ∧
    Cell (endAt a (x::xs).length 8 - 8) (ptr ((x::xs).getLast?.getD default)) m := by
  induction xs generalizing a R x with
  | nil =>
    simp [wordsAt,sep_emp] at h
    simp [endAt,BitVec.add_sub_cancel]
    exact ⟨_,h⟩
  | cons y ys ih =>
    rw [List.map_cons,wordsAt,sep_assoc] at h
    refine ⟨⟨_,h⟩,?_⟩
    rw [sep_comm_l] at h
    rw [List.getLast?_cons_cons,List.length_cons,endAt_succ]
    exact (ih h).2

theorem read_vectors [Inhabited σ] {ptr : σ → W} {p a b : W} {m : Mem 64} {R : Region}
    {starts : List σ} {x y : σ} {xs ys : List σ}
    (mem : (vectors ptr p a b starts (x::xs) (y::ys) ⋆ R) m) :
    Cell a (ptr x) m ∧
    Cell (endAt a (x::xs).length 8 - 8) (ptr ((x::xs).getLast?.getD default)) m ∧
    Cell b (ptr y) m ∧
    ∃ T, (wordsAt p (starts.map ptr) ⋆ T) m := by
  rw [vectors,sep_assoc,sep_assoc] at mem
  have roots : ∃ T, (wordsAt p (starts.map ptr) ⋆ T) m := ⟨_,mem⟩
  rw [sep_comm_l] at mem
  obtain ⟨head,last⟩ := endpoints mem
  rw [sep_comm_l _ (wordsAt b _),sep_comm_l _ (wordsAt b _)] at mem
  exact ⟨head,last,(endpoints mem).1,roots⟩

end GenericLasso.Interned.Path.Validate
