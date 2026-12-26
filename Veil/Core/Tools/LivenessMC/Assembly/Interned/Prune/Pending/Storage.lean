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

end Storage
end GenericLasso.Interned.Prune
