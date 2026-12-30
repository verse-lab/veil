module

public import Order
public import PruneStart
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Capture
set_option maxHeartbeats 700000
open GenericLace.Native Std.ExtHashMap Lasso Stack

inductive Insert (d mask : W) : W → Nat → Mem 64 → Mem 64 → Prop
  | done {p m} : Insert d mask p 0 m m
  | step {p n m out t h v}
      (src : Cell p t m) (key : Cell (t+16) h m)
      (head : Cell (d + (h &&& mask)*8) v m) (link : Cell (t+24) 0 m)
      (dest : Cell (d + (h &&& mask)*8) v (write m (t+24) v))
      (rest : Insert d mask (p+24) n (write (write m (t+24) v) (d + (h &&& mask)*8) t) out) :
      Insert d mask p (n+1) m out

inductive Emit : W → W → Mem 64 → W → Mem 64 → Prop
  | done {p m} : Emit 0 p m p m
  | step {x y p m out last v} (nz : x ≠ 0) (link : Cell (x+24) y m)
      (dest : Cell p v (write m (x+24) 0))
      (rest : Emit y (p+8) (write (write m (x+24) 0) p x) last out) :
      Emit x p m last out

inductive Drain : W → Nat → W → Mem 64 → W → Mem 64 → Prop
  | done {d p m} : Drain d 0 p m p m
  | step {d x n p m q mid last out} (head : Cell d x m)
      (copy : Emit x p (write m d 0) q mid)
      (rest : Drain (d+8) n q mid last out) : Drain d (n+1) p m last out

variable {σ : Type u} [BEq σ] [Hashable σ] (ptr : σ → W)

def head : List σ → W
  | [] => 0
  | q :: _ => ptr q

def node (q : σ) (next : W) := wordAt (ptr q+16) (stamp q) ⋆ wordAt (ptr q+24) next

def scratch : List σ → Mem 64 → Prop
  | [] => emp
  | q :: qs => node ptr q 0 ⋆ scratch qs

def links : List σ → Mem 64 → Prop
  | [] => emp
  | q :: qs => node ptr q (head ptr qs) ⋆ links qs

def buckets (d : W) : List (List σ) → Mem 64 → Prop
  | [] => emp
  | xs :: xss => (wordAt d (head ptr xs) ⋆ links ptr xs) ⋆ buckets (d+8) xss

variable {R : Mem 64 → Prop} {m : Mem 64} {d p : W}

omit [BEq σ] in
theorem split (left right : List (List σ)) :
    buckets ptr d (left ++ right) =
    buckets ptr d left ⋆ buckets ptr (endAt d left.length 8) right := by
  induction left generalizing d with
  | nil => simp [buckets, endAt, emp_sep]
  | cons a xs ih => simp only [List.cons_append, List.length_cons, buckets, ih, endAt_succ, sep_assoc]

private theorem store {a v : W} (h : (wordAt a v ⋆ R) m) (b : W) :
    (wordAt a b ⋆ R) (write m a b) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _

private theorem prepend {a t h v : W}
    (mem : (wordAt (t+16) h ⋆ (wordAt (t+24) 0 ⋆ (wordAt a v ⋆ R))) m) :
    Cell (t+16) h m ∧ Cell a v m ∧ Cell (t+24) 0 m ∧ Cell a v (write m (t+24) v) ∧
    (wordAt (t+16) h ⋆ (wordAt (t+24) v ⋆ (wordAt a t ⋆ R))) (write (write m (t+24) v) a t) := by
  refine ⟨⟨_,mem⟩, ?_⟩
  rw [sep_comm_l _ (wordAt a v), sep_comm_l _ (wordAt a v)] at mem
  refine ⟨⟨_,mem⟩, ?_⟩
  repeat rw [sep_comm_l _ (wordAt (t+24) 0)] at mem
  refine ⟨⟨_,mem⟩, ?_⟩
  have post := store mem v
  rw [sep_comm_l] at post
  exact ⟨⟨_,post⟩, by simpa only [sep_comm, sep_assoc, sep_comm_l] using store post t⟩

private theorem reorder {P Q : Mem 64 → Prop} (h : P m) (eq : P = Q) : Q m :=
  eq ▸ h

omit [BEq σ] in
theorem insert (l : Layout σ) {start final : List (List σ)} {xs : List σ} {mask : W}
    (work : Scatter mask start xs final)
    (rows : List (σ × Array σ × Array Nat)) (keys : rows.map Prod.fst = xs)
    (mem : (liveAt l p rows ⋆ (scratch l.ptr xs ⋆ (buckets l.ptr d start ⋆ R))) m) :
    ∃ out, Insert d mask p xs.length m out ∧
      (liveAt l p rows ⋆ (buckets l.ptr d final ⋆ R)) out := by
  induction work generalizing p m R rows with
  | done => exact ⟨m,.done, by simpa only [scratch, emp_sep] using mem⟩
  | @step left b right q xs bs idx rest ih =>
    match rows with
    | [] => cases keys
    | (x,y,z) :: rows =>
      obtain ⟨rfl, keyTail⟩ := List.cons.inj keys
      let i := d + (stamp x &&& mask)*8
      have eq : endAt d left.length 8 = i := by simp [endAt, i, ← idx]
      rw [liveAt, sep_assoc, scratch, split, eq, buckets] at mem
      have src := rowAt.read mem
      let saved := rowAt l p x y z ⋆ (buckets l.ptr d left ⋆
        (links l.ptr b ⋆ (buckets l.ptr (i+8) right ⋆ R)))
      let rem := liveAt l (p+24) rows ⋆ (scratch l.ptr xs ⋆ saved)
      obtain ⟨key,readHead,link,dest,post⟩ := prepend (t:=l.ptr x) (h:=stamp x) (a:=i)
        (v:=head l.ptr b) (R:=rem) (m:=m)
        (by apply reorder mem; unfold node rem saved; ac_rfl)
      obtain ⟨out,run,last⟩ := ih (m:=write (write m (l.ptr x+24) (head l.ptr b)) i (l.ptr x)) (R:=rowAt l p x y z ⋆ R) (p:=p+24)
        rows keyTail (by
        rw [split, eq, buckets, head, links]
        apply reorder post; unfold node rem saved; ac_rfl)
      exact ⟨out, .step src key readHead link dest run,
        by rw [liveAt]; apply reorder last; ac_rfl⟩

omit [BEq σ] in
theorem scratch_append (xs ys : List σ) :
    scratch ptr (xs ++ ys) = scratch ptr xs ⋆ scratch ptr ys := by
  induction xs with
  | nil => simp only [List.nil_append, scratch, emp_sep]
  | cons _ xs ih => simp only [List.cons_append, scratch, ih, sep_assoc]

omit [BEq σ] in
theorem emit (xs : List σ) (nz : ∀ q ∈ xs, ptr q ≠ 0) (slots : List W)
    (room : slots.length = xs.length)
    (mem : (links ptr xs ⋆ (wordsAt p slots ⋆ R)) m) :
    ∃ out, Emit (head ptr xs) p m (endAt p xs.length 8) out ∧
      (scratch ptr xs ⋆ (wordsAt p (xs.map ptr) ⋆ R)) out := by
  induction xs generalizing p m R slots with
  | nil =>
    have : slots = [] := List.eq_nil_of_length_eq_zero room
    subst slots
    refine ⟨m, ?_, mem⟩
    simp [head, endAt]
    exact .done
  | cons x xs ih =>
    match slots with
    | [] => cases room
    | w :: slots =>
      have nx := nz x List.mem_cons_self
      have ns := fun q h => nz q (List.mem_cons_of_mem _ h)
      have len := Nat.succ.inj room
      rw [links, node, wordsAt, sep_assoc, sep_assoc, sep_comm_l] at mem
      have link : Cell (ptr x+24) (head ptr xs) m := ⟨_,mem⟩
      have post := store mem 0
      simp only [sep_assoc] at post
      repeat rw [sep_comm_l _ (wordAt p w)] at post
      have dest : Cell p w (write m (ptr x+24) 0) := ⟨_,post⟩
      have next := store post (ptr x)
      let saved := wordAt p (ptr x) ⋆ (node ptr x 0 ⋆ R)
      obtain ⟨out,run,last⟩ := ih (p:=p+8) (R:=saved) (m:=write (write m (ptr x+24) 0) p (ptr x))
        ns slots len (by apply reorder next; unfold saved node; ac_rfl)
      refine ⟨out, ?_, ?_⟩
      · rw [List.length_cons, endAt_succ]
        exact .step nx link dest run
      · rw [scratch, List.map_cons, wordsAt]
        apply reorder last
        unfold saved
        ac_rfl

theorem words_append (xs ys : List W) :
    wordsAt p (xs ++ ys) = wordsAt p xs ⋆ wordsAt (endAt p xs.length 8) ys := by
  induction xs generalizing p with
  | nil => simp [wordsAt, endAt, emp_sep]
  | cons _ xs ih => simp only [List.cons_append, wordsAt, List.length_cons, endAt_succ, ih, sep_assoc]

private theorem end_add (x y : Nat) :
    endAt p (x+y) 8 = endAt (endAt p x 8) y 8 := by
  simp [endAt, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]

omit [BEq σ] in
theorem drain (bs : List (List σ)) (nz : ∀ q ∈ bs.flatten, ptr q ≠ 0) (slots : List W)
    (room : slots.length = bs.flatten.length)
    (mem : (buckets ptr d bs ⋆ (wordsAt p slots ⋆ R)) m) :
    ∃ out, Drain d bs.length p m (endAt p bs.flatten.length 8) out ∧
      (buckets ptr d (List.replicate bs.length []) ⋆ (scratch ptr bs.flatten ⋆
       (wordsAt p (bs.flatten.map ptr) ⋆ R))) out := by
  induction bs generalizing d p m R slots with
  | nil =>
    have : slots = [] := List.eq_nil_of_length_eq_zero room
    subst slots
    refine ⟨m, ?_, ?_⟩
    · simp [endAt]; exact .done
    · simpa only [List.flatten_nil, List.length_nil, List.replicate_zero, List.map_nil,
        scratch, emp_sep] using mem
  | cons xs bs ih =>
    rw [List.flatten_cons, List.length_append] at room
    rw [List.flatten_cons] at nz
    have ns : ∀ q ∈ xs, ptr q ≠ 0 := fun q h => nz q (List.mem_append_left _ h)
    have nt : ∀ q ∈ bs.flatten, ptr q ≠ 0 := fun q h => nz q (List.mem_append_right _ h)
    have avail := List.length_take_of_le (l:=slots) (i:=xs.length) (by omega)
    rw [buckets, sep_assoc, sep_assoc] at mem
    have src : Cell d (head ptr xs) m := ⟨_,mem⟩
    have post := store mem 0
    rw [← List.take_append_drop xs.length slots, words_append, avail] at post
    let r := wordAt d 0 ⋆ (buckets ptr (d+8) bs ⋆
      (wordsAt (endAt p xs.length 8) (slots.drop xs.length) ⋆ R))
    obtain ⟨mid,copy,post'⟩ := emit ptr (m:=write m d 0) (R:=r) (p:=p) xs ns _ avail
      (by apply reorder post; unfold r; ac_rfl)
    let t := wordAt d 0 ⋆ (scratch ptr xs ⋆ (wordsAt p (xs.map ptr) ⋆ R))
    obtain ⟨out,run,last⟩ := ih (m:=mid) (R:=t) (d:=d+8) (p:=endAt p xs.length 8) nt
      (slots.drop xs.length) (by rw [List.length_drop]; omega)
      (by apply reorder post'; unfold r t; ac_rfl)
    rw [List.length_cons, List.flatten_cons, List.length_append, end_add]
    refine ⟨out, .step src copy run, ?_⟩
    rw [List.replicate_succ, buckets, head, links, sep_emp, scratch_append, List.map_append,
      words_append, List.length_map]
    apply reorder last
    unfold t
    ac_rfl

omit [BEq σ] in
theorem unchanged {start final : List (List σ)} {xs : List σ} {mask : W}
    (work : Scatter mask start xs final) :
    final.length = start.length ∧ final.flatten.length = start.flatten.length + xs.length ∧
    scratch ptr final.flatten = scratch ptr start.flatten ⋆ scratch ptr xs := by
  induction work with
  | done => exact ⟨rfl,rfl,by rw [scratch, sep_emp]⟩
  | step _ _ ih =>
    obtain ⟨len, num, kept⟩ := ih
    refine ⟨by simpa using len, ?_, ?_⟩
    · simp only [List.flatten_append, List.flatten_cons, List.length_append, List.length_cons] at num ⊢
      omega
    · rw [kept]
      simp only [List.flatten_append, List.flatten_cons, scratch_append, scratch]
      ac_rfl

def area (batch lo hi : W) := wordAt (batch+24) lo ⋆ wordAt (batch+32) hi

def input (l : Layout σ) (p d batch dst lo hi : W)
    (rows : List (σ × Array σ × Array Nat)) (n : Nat) (slots : List W) :=
  liveAt l p rows ⋆ (scratch l.ptr (rows.map Prod.fst) ⋆
  (buckets l.ptr d (List.replicate n []) ⋆ (area batch lo hi ⋆ wordsAt dst slots)))

variable [LawfulBEq σ]

theorem capture (l : Layout σ) (a : Array σ) (lo : Nat)
    (rows : List (σ × Array σ × Array Nat)) (xs : rows.map Prod.fst = (a.extract lo a.size).toList)
    (nd : (a.extract lo a.size).toList.Nodup)
    (fit : width (a.size-lo) < USize.size)
    (nz : ∀ q ∈ (sccSetOf a lo).toList, l.ptr q ≠ 0)
    (slots : List W) (space : slots.length = a.size-lo)
    (batch dst first last : W)
    (h : (input l p d batch dst first last rows (width (a.size-lo)) slots ⋆ R) m) :
    let n := width (a.size-lo)
    let roots := (sccSetOf a lo).toList.map l.ptr
    let stop := endAt dst (a.size-lo) 8
    ∃ mid z,
      Insert d (.ofNat 64 (n-1)) p (a.size-lo) m mid ∧ Cell (batch+24) first mid ∧
      Drain d n dst (write mid (batch+24) dst) stop z ∧ Cell (batch+32) last z ∧
      (input l p d batch dst dst stop rows n roots ⋆ R) (write z (batch+32) stop) := by
  intro n roots stop
  obtain ⟨bs, work, order⟩ := rootOrder a lo nd fit
  have empty : (List.replicate n ([] : List σ)).flatten = [] := by simp
  have sz : (a.extract lo a.size).toList.length = a.size-lo := by simp
  obtain ⟨count, num, saved⟩ := unchanged l.ptr work
  rw [List.length_replicate] at count
  rw [empty, List.length_nil, Nat.zero_add, sz] at num
  rw [empty, scratch, emp_sep] at saved
  unfold input at h
  rw [xs, sep_assoc, sep_assoc, sep_assoc] at h
  obtain ⟨mid,fill,post⟩ := insert l work rows xs h
  rw [sz] at fill
  simp only [area, sep_assoc] at post
  repeat rw [sep_comm_l _ (wordAt (batch+24) first)] at post
  have a₀ : Cell (batch+24) first mid := ⟨_,post⟩
  have next := store post dst
  let rem := liveAt l p rows ⋆ (area batch dst last ⋆ R)
  obtain ⟨z,copy,out⟩ := drain l.ptr (d:=d) (p:=dst) (m:=write mid (batch+24) dst)
      (R:=rem) bs (by rwa [order]) slots (space.trans num.symm) (by
        apply reorder next; unfold rem area; ac_rfl)
  rw [count, num] at copy
  rw [count, saved, order] at out
  unfold rem area at out
  simp only [sep_assoc] at out
  repeat rw [sep_comm_l _ (wordAt (batch+32) last)] at out
  refine ⟨mid,z,fill,a₀,copy,⟨_,out⟩,?_⟩
  rw [input, xs]
  apply reorder (store out stop)
  unfold area roots n
  ac_rfl

end GenericLasso.Interned.Capture
