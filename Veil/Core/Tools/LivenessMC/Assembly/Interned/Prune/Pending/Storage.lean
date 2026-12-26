module

public import PendingSlice
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Prune
open GenericLace.Native Lasso Stack Loop Std.ExtHashMap

/-- An unused batch consists of five writable machine words. -/
structure FreeHeader where
  next : W
  committed : W
  mask : W
  first : W
  last : W

def FreeHeader.atMem (h : FreeHeader) (p : W) :=
  header p h.next h.committed h.mask ⋆ Capture.area p h.first h.last

def freeHeaders : W → List FreeHeader → Region
  | _, [] => emp
  | p, h :: hs => h.atMem p ⋆ freeHeaders (p+40) hs

/-- Storage shared across successive passes. Each queued address names
one saved set of roots, even if several candidate options remain. -/
structure Storage (σ : Type u) [BEq σ] [Hashable σ] where
  fresh : W
  headers : List FreeHeader
  dst : W
  slots : List W
  bucket : W
  maxSlice : Nat
  base : W → W
  states : W → Std.HashSet σ
  extra : Region

namespace Storage

variable {σ : Type u} [BEq σ] [Hashable σ] (s : Storage σ)

def batchEnd := endAt s.fresh s.headers.length 40
def dstEnd := endAt s.dst s.slots.length 8

def fields (pass : W) :=
  wordAt (pass+192) s.fresh ⋆ (wordAt (pass+200) s.batchEnd ⋆
  (wordAt (pass+208) s.dst ⋆ (wordAt (pass+216) s.dstEnd ⋆
  (wordAt (pass+224) s.bucket ⋆ wordAt (pass+232) (.ofNat 64 s.maxSlice)))))

def buffers (ptr : σ → W) (keys : List σ) :=
  Capture.scratch ptr keys ⋆ Capture.buckets ptr s.bucket (List.replicate (3*s.maxSlice) [])

def archived (ptr : σ → W) (b : Batch) :=
  let states := (s.states b.addr).toList
  let base := s.base b.addr
  Capture.area b.addr base (endAt base states.length 8) ⋆ wordsAt base (states.map ptr)

def archive (ptr : σ → W) : List Batch → Region
  | [] => emp
  | b :: bs => s.archived ptr b ⋆ archive ptr bs

def heap (pass : W) (ptr : σ → W) (keys : List σ) (bs : List Batch) :=
  s.fields pass ⋆ (s.buffers ptr keys ⋆ (freeHeaders s.fresh s.headers ⋆
    (wordsAt s.dst s.slots ⋆ (s.archive ptr bs ⋆ s.extra))))

structure Valid (keys : List σ) (bs : List Batch) : Prop where
  bound : keys.length ≤ s.maxSlice
  small : s.maxSlice < 2 ^ 58
  fit : 3*s.maxSlice < USize.size
  nonzero : s.fresh ≠ 0
  headers : s.fresh.toNat + 40*s.headers.length < 2 ^ 64
  slots : s.dst.toNat + 8*s.slots.length < 2 ^ 64
  short : s.slots.length * 8 < 2 ^ 63
  earlier : ∀ b ∈ bs, b.addr.toNat < s.fresh.toNat
  subset : ∀ b ∈ bs, (s.states b.addr).toList ⊆ keys
  live : ∀ b ∈ bs, (s.states b.addr).isEmpty = false

def take (nonzero : s.fresh ≠ 0) : PendingSpace :=
  let h := s.headers.headD ⟨0,0,0,0,0⟩
  ⟨s.fresh,s.batchEnd,s.dst,s.dstEnd,s.bucket,s.maxSlice,
    h.next,h.committed,h.mask,h.first,h.last,s.slots,nonzero⟩

def remember (states : Std.HashSet σ) (addr : W) :=
  if addr = s.fresh then states else s.states addr

def consume (ptr : σ → W) (committed mask : W) (states : Std.HashSet σ) (n : Nat) :
    Storage σ :=
  {s with
    fresh := s.fresh + 40
    headers := s.headers.tail
    dst := endAt s.dst n 8
    slots := s.slots.drop n
    base := fun a => if a = s.fresh then s.dst else s.base a
    states := s.remember states
    extra := if eligible committed mask = 0 then
        let h := s.headers.headD ⟨0,0,0,0,0⟩
        header s.fresh h.next h.committed h.mask ⋆
          (Capture.area s.fresh s.dst (endAt s.dst n 8) ⋆
          (wordsAt s.dst (states.toList.map ptr) ⋆ s.extra))
      else s.extra}

def dequeue (ptr : σ → W) (b : Batch) (bs : List Batch) : Storage σ :=
  {s with extra := if remaining b.todo = 0 then released b bs ⋆ (s.archived ptr b ⋆ s.extra) else s.extra}

/-- Pointers inside old batches need not be materialized as part of the
owned archive while a recheck is using them. -/
def Earlier (bs : List Batch) := ∀ b ∈ bs, b.addr.toNat < s.fresh.toNat

def remainder (ptr : σ → W) (bs : List Batch) :=
  freeHeaders (s.fresh+40) s.headers.tail ⋆ (s.archive ptr bs ⋆ s.extra)

theorem archive_append (ptr : σ → W) (xs ys : List Batch) :
    s.archive ptr (xs ++ ys) = s.archive ptr xs ⋆ s.archive ptr ys := by
  induction xs with
  | nil => simp [archive,emp_sep]
  | cons x xs ih => rw [List.cons_append,archive,archive,ih,sep_assoc]

theorem expose (pass : W) (ptr : σ → W) (keys : List σ) (b : Batch) (bs : List Batch) :
    s.heap pass ptr keys (b :: bs) =
      s.archived ptr b ⋆ s.heap pass ptr keys bs := by
  simp only [heap,archive]
  ac_rfl

theorem archive_eq {t : Storage σ} (ptr : σ → W) (bs : List Batch)
    (eq : ∀ b ∈ bs, t.base b.addr = s.base b.addr ∧ t.states b.addr = s.states b.addr) :
    t.archive ptr bs = s.archive ptr bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨⟨base,states⟩,rest⟩ := List.forall_mem_cons.mp eq
    rw [archive,archive,ih rest]
    simp only [archived,base,states]

theorem restore (pass : W) (ptr : σ → W) (keys : List σ) (b : Batch) (bs : List Batch) :
    released b bs ⋆ (s.archived ptr b ⋆ s.heap pass ptr keys bs) =
      (s.dequeue ptr b bs).heap pass ptr keys (tail b bs) := by
  have rest : (s.dequeue ptr b bs).archive ptr bs = s.archive ptr bs :=
    s.archive_eq ptr bs (fun _ _ => ⟨rfl,rfl⟩)
  unfold tail
  split
  · rename_i done
    rw [heap,heap,rest]
    simp only [dequeue,done,ite_true,fields,buffers,batchEnd,dstEnd]
    ac_rfl
  · rename_i next
    rw [heap,heap,archive,rest]
    simp only [dequeue,released,next,ite_false,fields,buffers,batchEnd,
      dstEnd,archived,emp_sep]
    ac_rfl

theorem before (pass : W) (ptr : σ → W) (keys : List σ) (xs ys bs : List Batch)
    (nz : s.fresh ≠ 0) (available : 0 < s.headers.length) :
    wordAt (pass+176) (cursor (pass+168) xs) ⋆
      (queue (pass+168) (xs ++ ys) ⋆ s.heap pass ptr keys bs) =
    (s.take nz).before pass ptr keys xs ys ⋆ s.remainder ptr bs := by
  simp only [heap,remainder,PendingSpace.before,take,fields,PendingSpace.pointers,
    PendingSpace.buffers,buffers]
  cases eq : s.headers with
  | nil => simp [eq] at available
  | cons h hs =>
    simp only [freeHeaders,FreeHeader.atMem,List.headD_cons,List.tail_cons]
    ac_rfl

theorem split_buffers [LawfulBEq σ] (ptr : σ → W) (keys part : List σ)
    (nd : part.Nodup) (sub : part ⊆ keys) :
    ∃ G, s.buffers ptr keys = s.buffers ptr part ⋆ G := by
  obtain ⟨G,eq⟩ := PendingJob.take_scratch ptr nd sub
  refine ⟨G,?_⟩
  rw [buffers,buffers,eq]
  ac_rfl

theorem split_heap [LawfulBEq σ] (pass : W) (ptr : σ → W) (keys part : List σ)
    (bs : List Batch) (nd : part.Nodup) (sub : part ⊆ keys) :
    ∃ G, s.heap pass ptr keys bs = s.heap pass ptr part bs ⋆ G := by
  obtain ⟨G,eq⟩ := s.split_buffers ptr keys part nd sub
  refine ⟨G,?_⟩
  rw [heap,heap,eq]
  ac_rfl

variable {s : Storage σ} {keys : List σ} {bs : List Batch}

theorem Valid.restrict (h : s.Valid keys bs) {ys : List Batch} (sub : ys ⊆ bs) :
    s.Valid keys ys :=
  ⟨h.bound,h.small,h.fit,h.nonzero,h.headers,h.slots,h.short,
    fun b hb => h.earlier b (sub hb),fun b hb => h.subset b (sub hb),fun b hb => h.live b (sub hb)⟩

theorem Valid.room (h : s.Valid keys bs) (available : 0 < s.headers.length)
    {n : Nat} (positive : 0 < n) (size : n ≤ s.maxSlice) (credits : n ≤ s.slots.length) :
    (s.take h.nonzero).Room n := by
  refine ⟨size,h.small,Nat.lt_of_le_of_lt (Nat.le_trans (Capture.room n positive)
    (Nat.mul_le_mul_left 3 size)) h.fit,?_,rfl,credits,h.short⟩
  have := h.headers
  have neq := Loop.distinct s.fresh (40:W) (by decide) available (by
    change s.headers.length * 40 < 2 ^ 64
    omega)
  simpa [take,batchEnd,endAt] using neq

theorem Valid.dequeue {b : Batch} (h : s.Valid keys (b :: bs)) (ptr : σ → W) :
    (s.dequeue ptr b bs).Valid keys (tail b bs) := by
  refine ⟨h.bound,h.small,h.fit,h.nonzero,h.headers,h.slots,h.short,?_,?_,?_⟩
  all_goals
    unfold tail
    split
    · intro x hx
      first
      | exact h.earlier x (List.mem_cons_of_mem _ hx)
      | exact h.subset x (List.mem_cons_of_mem _ hx)
      | exact h.live x (List.mem_cons_of_mem _ hx)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · first
      | exact h.earlier b List.mem_cons_self
      | exact h.subset b List.mem_cons_self
      | exact h.live b List.mem_cons_self
    first
    | exact h.earlier x (List.mem_cons_of_mem _ hx)
    | exact h.subset x (List.mem_cons_of_mem _ hx)
    | exact h.live x (List.mem_cons_of_mem _ hx)

variable (s : Storage σ) (ptr : σ → W) (committed mask : W) (states : Std.HashSet σ)
  (n : Nat)

theorem consumed (available : 0 < s.headers.length) (count : n ≤ s.slots.length) :
    let t := s.consume ptr committed mask states n
    t.headers.length + 1 = s.headers.length ∧ t.slots.length + n = s.slots.length ∧
    t.batchEnd = s.batchEnd ∧ t.dstEnd = s.dstEnd := by
  have nh : s.headers.tail.length + 1 = s.headers.length := by simp; omega
  have ns : (s.slots.drop n).length + n = s.slots.length := by simp; omega
  refine ⟨nh,ns,?_,?_⟩
  · exact (endAt_succ _ _ _).symm.trans (congrArg (fun k => endAt s.fresh k 40) nh)
  · have eq : n + (s.slots.drop n).length = s.slots.length := by omega
    rw [dstEnd,dstEnd,← eq]
    simp only [consume,endAt,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]

theorem remember_old {a : W} (old : a.toNat < s.fresh.toNat) :
    s.remember states a = s.states a := by
  simp [remember,show a ≠ s.fresh from fun eq => by rw [eq] at old; omega]

theorem consume_stable {a : W} (old : a.toNat < s.fresh.toNat) :
    let t := s.consume ptr committed mask states n
    t.base a = s.base a ∧ t.states a = s.states a := by
  refine ⟨?_,s.remember_old states old⟩
  simp [consume,show a ≠ s.fresh from fun eq => by rw [eq] at old; omega]

theorem schedule_stable (old : s.Earlier bs) :
    schedule (s.remember states) bs = schedule s.states bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [schedule,schedule,List.flatMap_cons,List.flatMap_cons,s.remember_old states
      (old _ List.mem_cons_self)]
    exact congrArg (_ ++ ·) (ih (fun x hx => old _ (List.mem_cons_of_mem _ hx)))

theorem archive_stable (old : s.Earlier bs) :
    (s.consume ptr committed mask states n).archive ptr bs = s.archive ptr bs :=
  s.archive_eq ptr bs (fun b hb => s.consume_stable ptr committed mask states n (old b hb))

variable {s : Storage σ}

theorem Valid.fresh_toNat (h : s.Valid keys bs) (available : 0 < s.headers.length) :
    (s.fresh + 40).toNat = s.fresh.toNat + 40 := by
  have := h.headers
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by change s.fresh.toNat + 40 < 2 ^ 64; omega)

theorem Valid.dst_toNat (h : s.Valid keys bs) (count : n ≤ s.slots.length) :
    (endAt s.dst n 8).toNat = s.dst.toNat + 8*n := by
  have := h.slots
  rw [endAt,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  change (s.dst.toNat + n * 8 % 2 ^ 64) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (show n*8 < 2 ^ 64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Valid.consume {xs ys : List Batch} (h : s.Valid keys (xs ++ ys))
    (available : 0 < s.headers.length) (count : n ≤ s.slots.length)
    (sub : states.toList ⊆ keys) (live : states.isEmpty = false) :
    (s.consume ptr committed mask states n).Valid keys
      ((s.take h.nonzero).front xs committed mask ++ ys) := by
  let t := s.consume ptr committed mask states n
  have fresh : t.fresh.toNat = s.fresh.toNat + 40 := h.fresh_toNat available
  have dst : t.dst.toNat = s.dst.toNat + 8*n := h.dst_toNat n count
  have oldOrNew : ∀ b ∈ (s.take h.nonzero).front xs committed mask ++ ys,
      b ∈ xs ++ ys ∨ b.addr = s.fresh := by
    intro b hb
    rcases List.mem_append.mp hb with hx|hy
    · rcases List.mem_append.mp hx with hx|hn
      · exact .inl (List.mem_append_left _ hx)
      unfold newBatch at hn
      split at hn
      · contradiction
      obtain rfl := List.mem_singleton.mp hn
      exact .inr rfl
    · exact .inl (List.mem_append_right _ hy)
  have oldOrNewStates : ∀ b ∈ (s.take h.nonzero).front xs committed mask ++ ys,
      (b ∈ xs ++ ys ∧ t.states b.addr = s.states b.addr) ∨ t.states b.addr = states := by
    intro b hb
    rcases oldOrNew b hb with old|new
    · exact .inl ⟨old,s.remember_old states (h.earlier b old)⟩
    · exact .inr (by simp [t,Storage.consume,remember,new])
  obtain ⟨nh,ns,_,_⟩ := s.consumed ptr committed mask states n available count
  change t.headers.length + 1 = _ at nh
  change t.slots.length + n = _ at ns
  change t.Valid keys _
  refine ⟨h.bound,h.small,h.fit,?_,?_,?_,?_,?_,?_,?_⟩
  · intro eq
    rw [eq] at fresh
    change 0 = _ at fresh
    omega
  · have := h.headers
    omega
  · have := h.slots
    omega
  · have := h.short
    omega
  · intro b hb
    rcases oldOrNew b hb with old|new
    · exact Nat.lt_trans (h.earlier _ old) (by omega)
    rw [new]
    omega
  · intro b hb
    rcases oldOrNewStates b hb with ⟨old,eq⟩|eq
    · rw [eq]
      exact h.subset b old
    rw [eq]
    exact sub
  · intro b hb
    rcases oldOrNewStates b hb with ⟨old,eq⟩|eq
    · rw [eq]
      exact h.live b old
    rw [eq]
    exact live

variable (s : Storage σ)

/-- The saved root buffer and the unused headers shrink independently.
The archive split need not coincide with the queue split. A caller may
be reading the roots of an outstanding parent in its own frame. -/
theorem after (pass : W) (keys : List σ) (xs ys left right : List Batch)
    (nz : s.fresh ≠ 0) (available : 0 < s.headers.length) (count : n ≤ s.slots.length)
    (len : states.toList.length = n) (old : s.Earlier (left ++ right)) :
    let b := s.take nz
    let t := s.consume ptr committed mask states n
    b.after pass ptr keys xs ys committed mask n states.toList ⋆
      s.remainder ptr (left ++ right) =
    wordAt (pass+176) (cursor (pass+168) (b.front xs committed mask)) ⋆
      (queue (pass+168) (b.front xs committed mask ++ ys) ⋆
      t.heap pass ptr keys (b.front left committed mask ++ right)) := by
  intro b t
  have l : t.archive ptr left = s.archive ptr left :=
    s.archive_stable ptr committed mask states n (fun x hx => old _ (List.mem_append_left _ hx))
  have r : t.archive ptr right = s.archive ptr right :=
    s.archive_stable ptr committed mask states n (fun x hx => old _ (List.mem_append_right _ hx))
  obtain ⟨_,_,bh,dh⟩ := s.consumed ptr committed mask states n available count
  change t.batchEnd = _ at bh
  change t.dstEnd = _ at dh
  rw [heap,fields,bh,dh,archive_append,PendingSpace.front,PendingSpace.front,
    archive_append,l,r,remainder,archive_append]
  simp only [PendingSpace.after,PendingSpace.pointers,PendingSpace.stop,
    PendingSpace.buffers,PendingSpace.front,b,take,buffers,newBatch,spareAfter]
  split
  · rename_i none
    simp only [none,ite_true,archive,sep_emp,t,consume]
    ac_rfl
  · rename_i some
    simp only [some,ite_false,archive,sep_emp,t,consume,archived,remember,ite_true,len]
    ac_rfl

end Storage
end GenericLasso.Interned.Prune
