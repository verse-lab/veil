module

public import Rows
import all Kraken.Separation

@[expose] public section

namespace PaxosNative.Insertion
open GenericLace.Native Std.ExtHashMap

/-- The order of constructors in Msg is 1a, 1b, 2a, 2b.
The ABI tags are 1, 3, 2, 4 respectively. These convert to 1, 3, 4, 6. -/
def rank (x : Row) : W :=
  let t := (x.tag - 1) &&& 1
  x.tag + (t + t)

def fits (x : Row) :=
  (rank x).toNat < 2 ^ 63 ∧ x.acc.toNat < 2 ^ 63 ∧ x.bal.toNat < 2 ^ 63 ∧
  x.prior.toNat < 2 ^ 63 ∧ x.value.toNat < 2 ^ 63

def thenCmp (x y : W) (rest : Ordering) :=
  if x = y then rest else if x < y then Ordering.lt else Ordering.gt

def order (x y : Row) :=
  thenCmp (rank x) (rank y)
    (thenCmp x.acc y.acc
      (thenCmp x.bal y.bal
        (thenCmp x.prior y.prior (thenCmp x.value y.value .eq))))

def choose (op x : Row) (pending : Bool) :=
  if pending then order op x else Ordering.eq

def insert (op : Row) : List Row → List Row
  | [] => [op]
  | x :: xs =>
    match order op x with
    | .lt => op :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insert op xs

def merged (op : Row) (pending : Bool) (xs : List Row) :=
  if pending then insert op xs else xs

theorem merge_cons (op x : Row) (xs : List Row) (pending : Bool) :
    merged op pending (x :: xs) =
      if choose op x pending = .lt then op :: x :: xs
      else x :: merged op (decide (choose op x pending = .gt)) xs := by
  cases pending <;> cases h : order op x <;> simp [merged,insert,choose,h]

/-- At every copy, each individual load precedes the corresponding store.
The source is still available after writing the previous field. -/
def Transfer (p dst : W) (x : Row) (m : Mem 64) : Prop :=
  let a := write m dst x.tag
  let b := write a (dst+8) x.bal
  let c := write b (dst+16) x.acc
  let d := write c (dst+24) x.prior
  Writable dst x m ∧ Cell p x.tag m ∧ Cell (p+8) x.bal a ∧ Cell (p+16) x.acc b ∧
    Cell (p+24) x.prior c ∧ Cell (p+32) x.value d

theorem transfer {p dst : W} {x z : Row} {m : Mem 64} {R : Mem 64 → Prop}
    (h : (rowAt dst z ⋆ (rowAt p x ⋆ R)) m) :
    Transfer p dst x m ∧ (rowAt dst x ⋆ (rowAt p x ⋆ R)) (put dst x m) := by
  obtain ⟨w,post⟩ := write_row x h
  refine ⟨⟨w,?_,?_,?_,?_,?_⟩,post⟩
  · rw [sep_comm_l] at h
    exact (read_row h).1
  all_goals
    simp only [rowAt,sep_assoc] at h
    have a := Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ x.tag.toInt
    rw [sep_comm_l] at a
    have b := Mem.storeInt_sep _ 8 _ _ _ ⟨a,Int.toBytes_length _ _⟩ x.bal.toInt
    repeat rw [sep_comm_l _ (wordAt (dst+16) _)] at b
    have c := Mem.storeInt_sep _ 8 _ _ _ ⟨b,Int.toBytes_length _ _⟩ x.acc.toInt
    repeat rw [sep_comm_l _ (wordAt (dst+24) _)] at c
    have d := Mem.storeInt_sep _ 8 _ _ _ ⟨c,Int.toBytes_length _ _⟩ x.prior.toInt
  · repeat rw [sep_comm_l _ (wordAt (p+8) _)] at a
    exact ⟨_,a⟩
  · repeat rw [sep_comm_l _ (wordAt (p+16) _)] at b
    exact ⟨_,b⟩
  · repeat rw [sep_comm_l _ (wordAt (p+24) _)] at c
    exact ⟨_,c⟩
  · repeat rw [sep_comm_l _ (wordAt (p+32) _)] at d
    exact ⟨_,d⟩

def region (p ptr dst : W) (op : Row) (xs spare : List Row) :=
  rowsAt p xs ⋆ (rowAt ptr op ⋆ rowsAt dst spare)

inductive Steps (ptr : W) (op : Row) :
    W → W → Nat → Bool → Mem 64 → W → Mem 64 → Prop where
  | done {p dst m} : Steps ptr op p dst 0 false m dst m
  | last {p dst m} :
      Transfer ptr dst op m →
      Steps ptr op p dst 0 true m (dst+40) (put dst op m)
  | before {p dst n m stop out x} :
      ReadRow p x m → ReadRow ptr op m → fits x → order op x = .lt →
      Transfer ptr dst op m → Steps ptr op p (dst+40) (n+1) false (put dst op m) stop out →
      Steps ptr op p dst (n+1) true m stop out
  | copy {p dst n pending m stop out x} :
      ReadRow p x m → ReadRow ptr op m → fits x → choose op x pending ≠ .lt →
      Transfer p dst x m →
      Steps ptr op (p+40) (dst+40) n (decide (choose op x pending = .gt)) (put dst x m) stop out →
      Steps ptr op p dst (n+1) pending m stop out

theorem steps {p ptr dst : W} {op : Row} {xs spare : List Row} {pending : Bool}
    {m : Mem 64} {R : Mem 64 → Prop}
    (fit : ∀ x ∈ xs, fits x) (cap : xs.length + (if pending then 1 else 0) ≤ spare.length)
    (h : (region p ptr dst op xs spare ⋆ R) m) :
    let ys := merged op pending xs
    ∃ out, Steps ptr op p dst xs.length pending m (endAt dst ys) out ∧
      (region p ptr dst op xs (ys ++ spare.drop ys.length) ⋆ R) out := by
  cases e : xs with
  | nil =>
    rw [e] at h fit cap
    cases pending
    · exact ⟨m,by simp [merged,endAt,Steps.done],h⟩
    cases spare with
    | nil => simp at cap
    | cons z zs =>
      simp only [region, rowsAt, emp_sep, sep_assoc] at h
      rw [sep_comm_l] at h
      obtain ⟨hw, post⟩ := transfer h
      refine ⟨put dst op m,?_,?_⟩
      · simpa [merged,insert,endAt_cons,endAt] using (Steps.last (p:=p) hw)
      · simpa only [merged,ite_true,insert,List.length_cons,List.length_nil,List.drop_succ_cons,
          List.drop_zero,List.cons_append,List.nil_append,region,rowsAt,emp_sep,sep_emp,sep_assoc,sep_comm,
          sep_comm_l] using post
  | cons x xs =>
    rw [e] at h fit cap
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp fit
    cases spare with
    | nil => simp at cap
    | cons z zs =>
      simp only [region,rowsAt,sep_assoc] at h
      have row := read_row h
      repeat rw [sep_comm_l _ (rowAt ptr _)] at h
      have target := read_row h
      repeat rw [sep_comm_l _ (rowAt dst _)] at h
      dsimp only
      rw [merge_cons]
      split
      · rename_i yes
        have hp : pending = true := by cases pending <;> simp [choose] at yes ⊢
        subst pending
        simp [choose] at yes
        obtain ⟨hw,post⟩ := transfer h
        have ordered : (region p ptr (dst+40) op (x :: xs) zs ⋆ (rowAt dst op ⋆ R))
            (put dst op m) := by
          simpa only [region,rowsAt,sep_assoc,sep_comm,sep_comm_l] using post
        obtain ⟨out,tail,after⟩ := steps (pending:=false) fit (by simp at cap ⊢; omega) ordered
        simp only [List.length_cons,List.drop_succ_cons,List.cons_append,endAt_cons]
        simp only [merged,Bool.false_eq_true,ite_false,endAt_cons] at tail
        refine ⟨out,.before row target small yes hw tail,?_⟩
        simpa only [region,rowsAt,merged,Bool.false_eq_true,ite_false,List.length_cons,
          List.cons_append,sep_assoc,sep_comm,sep_comm_l] using after
      · rename_i no
        rw [sep_comm_l _ (rowAt p _)] at h
        obtain ⟨hw,post⟩ := transfer h
        have ordered : (region (p+40) ptr (dst+40) op xs zs ⋆
            (rowAt dst x ⋆ (rowAt p x ⋆ R))) (put dst x m) := by
          simpa only [region,sep_assoc,sep_comm,sep_comm_l] using post
        obtain ⟨out,tail,after⟩ := steps (pending:=decide (choose op x pending = .gt)) rest
          (by cases pending <;> simp [choose] at cap ⊢ <;> (try split) <;> omega) ordered
        simp only [List.length_cons,List.drop_succ_cons,List.cons_append,endAt_cons]
        refine ⟨out,.copy row target small no hw tail,?_⟩
        simpa only [region,rowsAt,sep_assoc,sep_comm,sep_comm_l] using after

termination_by 2 * xs.length + (if pending then 1 else 0)
decreasing_by all_goals simp_wf; rw [e,List.length_cons]; (repeat' split) <;> omega

end PaxosNative.Insertion
