module

public import WitnessAppend
import all Kraken.Separation

/-! Every nonempty path is represented by a physical slot containing
the head vertex pointer and the address of the previous slot. The root
has a null link. Replay writes the pointers backwards from the end of
the supplied buffer, obtaining the forward path without rescanning edges. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Stack Std.ExtHashMap

variable {σ : Type u}

/-- The queue stores the reverse paths of the current frontier. -/
inductive Chain (ptr : σ → W) (pool : Mem 64 → Prop) : W → List σ → Prop
  | root : Chain ptr pool 0 []
  | cons {slot parent q qs R}
      (nonzero : slot ≠ 0)
      (here : pool = wordAt slot (ptr q) ⋆ (wordAt (slot+8) parent ⋆ R))
      (prev : Chain ptr pool parent qs) : Chain ptr pool slot (q::qs)

theorem Chain.frame {ptr : σ → W} {pool extra : Mem 64 → Prop} {p : W} {qs : List σ}
    (chain : Chain ptr pool p qs) : Chain ptr (pool ⋆ extra) p qs := by
  induction chain with
  | root => exact .root
  | @cons slot parent q qs R nz here prev ih =>
    exact .cons nz (R := R ⋆ extra) (by rw [here,sep_assoc,sep_assoc]) ih

inductive Restore : W → W → Mem 64 → W → Mem 64 → Prop
  | done {d m} : Restore 0 d m d m
  | more {p q parent d m old start out}
      (nz : p ≠ 0) (key : Cell p q m) (link : Cell (p+8) parent m)
      (dst : Cell d old m)
      (rest : Restore parent d (write m d q) start out) :
      Restore p (d+8) m start out

/-- Normal form of the x86 effective address after decrementing the
output pointer. -/
theorem before (d : W) :
    BitVec.ofNat 64 ((18446744073709551608 + (d+8#64).toNat) % 18446744073709551616) = d := by
  change BitVec.ofNat 64 (((-8#64).toNat + (d+8#64).toNat) % 2 ^ 64) = d
  rw [← BitVec.toNat_add,BitVec.ofNat_toNat,BitVec.add_comm,← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]
  simp

theorem end_next (p : W) (n : Nat) (stride : W) :
    endAt p (n+1) stride = endAt p n stride + stride := by
  simp [endAt,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]

theorem words_append (p : W) (xs ys : List W) :
    wordsAt p (xs ++ ys) = wordsAt p xs ⋆ wordsAt (endAt p xs.length 8) ys := by
  induction xs generalizing p with
  | nil => simp [wordsAt,endAt,emp_sep]
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,endAt_succ,wordsAt,wordsAt,ih,sep_assoc]

private theorem words_last (p : W) (xs : List W) (x : W) :
    wordsAt p (xs ++ [x]) = wordAt (endAt p xs.length 8) x ⋆ wordsAt p xs := by
  rw [words_append,wordsAt,wordsAt,sep_emp,sep_comm]

theorem restore {ptr : σ → W} {pool : Mem 64 → Prop} {p : W} {path : List σ}
    (chain : Chain ptr pool p path) (slots : List W) (size : slots.length = path.length)
    {d : W} {m : Mem 64} {R : Mem 64 → Prop} (mem : (pool ⋆ (wordsAt d slots ⋆ R)) m) :
    ∃ out, Restore p (endAt d path.length 8) m d out ∧
      (pool ⋆ (wordsAt d (path.reverse.map ptr) ⋆ R)) out := by
  induction chain generalizing m R slots with
  | root =>
    have : slots = [] := List.eq_nil_of_length_eq_zero size
    subst slots
    simp only [List.length_nil,endAt,BitVec.zero_mul,BitVec.add_zero]
    exact ⟨_,.done,mem⟩
  | @cons slot parent q qs F nz here prev ih =>
    have read := mem
    rw [here,sep_assoc,sep_assoc] at read
    have key : Cell slot (ptr q) m := ⟨_,read⟩
    rw [sep_comm_l] at read
    have link : Cell (slot+8) parent m := ⟨_,read⟩
    have ne : slots ≠ [] := by intro nil; simp [nil] at size
    obtain ⟨xs,x,eq⟩ : ∃ xs x, slots = xs ++ [x] :=
      ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
    subst slots
    replace size : xs.length = qs.length := by simpa using size
    rw [words_last,size,sep_assoc (wordAt _ _),sep_comm_l] at mem
    have post := Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ (ptr q).toInt
    rw [sep_comm_l,sep_comm_l _ (wordsAt _ _)] at post
    obtain ⟨out,run,hout⟩ := ih xs size post
    rw [List.length_cons,end_next]
    refine ⟨out,.more nz key link ⟨_,mem⟩ run,?_⟩
    rw [List.reverse_cons,List.map_append,List.map_singleton,words_last,List.length_map,List.length_reverse]
    rw [sep_comm_l (wordsAt _ _) (wordAt _ _)] at hout
    rw [sep_assoc (wordAt _ _)]
    exact hout

end GenericLasso.Interned.Path
