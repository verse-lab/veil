module

public import InternTable
public import Explore
import all Kraken.Separation

@[expose] public section

namespace GenericLace.Native.Snapshots
open Std.ExtHashMap

/-- Aligned byte offset given to the next unseen snapshot. Offset zero
belongs to the runtime pointer. -/
def ordinal (n : Nat) : W := .ofNat 64 ((n+1)*8)

/-- Logical names for the snapshots and their ordered rows. None of these
functions or lists is loaded by the assembly. -/
structure Catalog where
  keys : List W
  rows : Rows
  roots : List W
  payload : W → Payload
  width : Nat

structure Catalog.Valid (u : Catalog) : Prop where
  valid : Native.Valid u.keys u.rows
  initial : u.roots ⊆ u.keys
  few : u.roots.length < 2 ^ 24
  size : ∀ k ∈ u.keys, (u.payload k).length + 3 ≤ u.width
  distinct : ∀ x ∈ u.keys, ∀ y ∈ u.keys, u.payload x = u.payload y → x = y
  first : ∀ {st k pre x xs}, Cursor u.rows u.roots st k pre →
    u.rows k = some (pre ++ x :: xs) → x ∉ st.seen → x = ordinal st.seen.length

/-- Words occupied by the given snapshots, including size, link and key.
This sum is used only to state the storage bound. -/
def Catalog.recordWords (u : Catalog) (ks : List W) : Nat :=
  (ks.map fun k => (u.payload k).length + 3).sum

theorem Catalog.recordWords_mono (u : Catalog) {ks ls : List W}
    (nd : ks.Nodup) (sub : ks ⊆ ls) : u.recordWords ks ≤ u.recordWords ls := by
  induction ks generalizing ls with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem (sub (List.mem_cons_self (a := k)))
    have smaller : ks ⊆ pre ++ post := by
      intro x hx
      have h := sub (List.mem_cons_of_mem k hx)
      simp only [List.mem_append,List.mem_cons] at h ⊢
      rcases h with left | rfl | right
      · exact .inl left
      · contradiction
      · exact .inr right
    have := ih nd smaller
    simp only [recordWords,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at this ⊢
    omega

/-- Physical snapshots are adopted in place. The writable candidate
area shrinks only after successful insertion. -/
structure Store where
  d : Table
  bs : List W
  xs : List Node
  free : List W
  p : W
  words : Payload

namespace Store

structure Valid (u : Catalog) (seen : List W) (s : Store) : Prop where
  keys : s.xs.map Node.key = seen
  subset : seen ⊆ u.keys
  nodup : seen.Nodup
  nodes : ∀ x ∈ s.xs, x.ptr ≠ 0 ∧ x.ptr.toNat < s.p.toNat ∧ x.data = u.payload x.key
  separate : (s.xs.map Node.ptr).Nodup
  buckets : ∀ k ∈ u.keys, bucket s.d (u.payload k) ∈ s.bs
  addresses : s.bs.Nodup
  key : s.d.next = ordinal seen.length
  endAt : s.d.stop = s.d.next + bytes s.free
  slots : u.keys.length < seen.length + s.free.length
  tableSize : seen.length + s.free.length < 2 ^ 60
  pointer : s.p ≠ 0
  region : s.p.toNat + s.words.length * 8 < 2 ^ 64
  signed : s.words.length * 8 < 2 ^ 63
  /-- All remaining records and one worst-case candidate. A duplicate
  still needs a writable candidate after the last insertion. -/
  space : u.width + u.recordWords u.keys ≤ s.words.length + u.recordWords seen

variable {u : Catalog} {seen : List W} {s : Store}

theorem Valid.key_mem (h : Valid u seen s) {x : Node} (hx : x ∈ s.xs) : x.key ∈ u.keys :=
  h.subset (h.keys ▸ List.mem_map_of_mem hx)

theorem Valid.parent (h : Valid u seen s) {k : W} (hk : k ∈ seen) :
    ∃ x ∈ s.xs, x.key = k :=
  List.mem_map.mp (h.keys.symm ▸ hk)

theorem Valid.nonempty (h : Valid u seen s) : 0 < s.free.length := by
  have := h.nodup.length_le_of_subset h.subset
  have := h.slots
  omega

theorem Valid.capacity (h : Valid u seen s) : u.width ≤ s.words.length := by
  have := u.recordWords_mono h.nodup h.subset
  have := h.space
  omega

theorem Valid.next_ne_zero (h : Valid u seen s) : s.d.next ≠ 0 := by
  rw [h.key]
  intro eq
  have equal := congrArg BitVec.toNat eq
  simp [ordinal] at equal
  have := h.tableSize
  omega

theorem Valid.not_full (h : Valid u seen s) : s.d.next ≠ s.d.stop := by
  rw [h.endAt]
  intro eq
  have e := congrArg (fun w : W => (w-s.d.next).toNat) eq
  simp only [BitVec.sub_self,BitVec.add_comm s.d.next,BitVec.add_sub_cancel,
    bytes,BitVec.toNat_ofNat] at e
  have := h.nonempty
  have := h.tableSize
  omega

theorem Valid.width (h : Valid u seen s) (hu : Catalog.Valid u) (k : W) (hk : k ∈ u.keys) :
    (u.payload k).length * 8 < 2 ^ 64 := by
  have := hu.size k hk
  have := h.capacity
  have := h.signed
  omega

theorem Valid.absent (h : Valid u seen s) (hu : Catalog.Valid u) (k : W) (hk : k ∈ u.keys) :
    search (u.payload k) s.xs = none ↔ k ∉ seen := by
  rw [search_absent]
  constructor
  · intro differs present
    obtain ⟨x,hx,rfl⟩ := h.parent present
    exact differs x hx (h.nodes x hx).2.2
  · intro missing x hx equal
    have same := hu.distinct x.key (h.key_mem hx) k hk ((h.nodes x hx).2.2.symm.trans equal)
    apply missing
    rw [← h.keys, ← same]
    exact List.mem_map_of_mem hx

theorem Valid.result (h : Valid u seen s) (hu : Catalog.Valid u)
    {k : W} (hk : k ∈ u.keys) (fresh : k ∉ seen → k = ordinal seen.length) :
    answer s.d s.xs (u.payload k) = k := by
  unfold answer
  cases eq : search (u.payload k) s.xs with
  | none => exact (ite_eq_right h.not_full).trans (h.key.trans
      (fresh ((h.absent hu k hk).mp eq)).symm)
  | some x =>
    obtain ⟨hx,data⟩ := search_found eq
    exact hu.distinct _ (h.key_mem hx) _ hk ((h.nodes x hx).2.2.symm.trans data)

def insert (s : Store) (ys tail : Payload) : Store :=
  ⟨next s.d,s.bs,newNode s.d s.p ys :: s.xs,s.free.tail,s.p + (bytes ys + 24),tail⟩

theorem Valid.reuse (h : Valid u seen s) {ws : Payload} (len : ws.length = s.words.length) :
    Valid u seen {s with words := ws} := by
  refine ⟨h.keys,h.subset,h.nodup,h.nodes,h.separate,h.buckets,h.addresses,h.key,h.endAt,
    h.slots,h.tableSize,h.pointer,?_,?_,?_⟩
  · simpa only [len] using h.region
  · simpa only [len] using h.signed
  · simpa only [len] using h.space

theorem Valid.insert (h : Valid u seen s) (hu : Catalog.Valid u)
    {k : W} (hk : k ∈ u.keys) (missing : k ∉ seen) (key : k = ordinal seen.length)
    {tail : Payload} (len : s.words.length = (u.payload k).length + 3 + tail.length) :
    Valid u (k :: seen) (s.insert (u.payload k) tail) := by
  have count := h.tableSize
  have openSlot := h.nonempty
  have limit := h.region
  have signed := h.signed
  have step : s.d.next = k := h.key.trans key.symm
  have addr : (s.p + (bytes (u.payload k) + 24)).toNat =
      s.p.toNat + (u.payload k).length * 8 + 24 := by
    simp [BitVec.toNat_add,bytes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (h.width hu k hk)]
    omega
  have lt : s.p.toNat < (s.p + (bytes (u.payload k) + 24)).toNat := by omega
  have free := h.endAt
  have size := h.slots
  constructor
  · simp [Store.insert,newNode,step,h.keys]
  · exact List.cons_subset.mpr ⟨hk,h.subset⟩
  · exact List.nodup_cons.mpr ⟨missing,h.nodup⟩
  · intro x member
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨h.pointer,lt,by simp [newNode,step]⟩
    obtain ⟨nz,small,data⟩ := h.nodes _ old
    exact ⟨nz,Nat.lt_trans small lt,data⟩
  · refine List.nodup_cons.mpr ⟨?_,h.separate⟩
    intro used
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp used
    have smaller := (h.nodes x hx).2.1
    change x.ptr = s.p at eq
    rw [eq] at smaller
    exact Nat.lt_irrefl _ smaller
  · exact h.buckets
  · exact h.addresses
  · simp [Store.insert,next,h.key,ordinal,Nat.add_mul,BitVec.ofNat_add]
  · change s.d.stop = s.d.next + 8 + bytes s.free.tail
    rw [free,BitVec.add_assoc]
    cases eq : s.free with
    | nil => simp [eq] at openSlot
    | cons x xs => exact congrArg _ (bytes_cons x xs)
  · simp only [Store.insert,List.length_cons,List.length_tail]
    omega
  · simp only [Store.insert,List.length_cons,List.length_tail]
    omega
  · intro zero
    change s.p + (bytes (u.payload k) + 24) = 0 at zero
    rw [zero] at lt
    exact Nat.not_lt_zero _ lt
  · simp only [Store.insert,addr]
    omega
  · change tail.length * 8 < 2 ^ 63
    omega
  · have budget := h.space
    change u.width + u.recordWords u.keys ≤
      tail.length + ((u.payload k).length + 3 + u.recordWords seen)
    omega

def record (link key : W) (ys tail : Payload) :=
  bytes ys :: link :: key :: (ys ++ tail)

def commit (s : Store) (link key : W) (ys tail : Payload) :=
  if search ys s.xs = none then s.insert ys tail
  else {s with words := record link key ys tail}

theorem Valid.commit (h : Valid u seen s) (hu : Catalog.Valid u)
    {k : W} (hk : k ∈ u.keys) (fresh : k ∉ seen → k = ordinal seen.length)
    {tail : Payload} (len : s.words.length = (u.payload k).length + 3 + tail.length)
    (link key : W) (q : List W) :
    Valid u ((Fifo.mk seen q).add k).seen (s.commit link key (u.payload k) tail) := by
  rw [Store.commit,Fifo.add]
  by_cases hit : k ∈ seen
  · rw [ite_eq_right (fun e => (h.absent hu k hk).mp e hit),ite_eq_left hit]
    apply h.reuse
    simp [record,len]
    omega
  · rw [ite_eq_left ((h.absent hu k hk).mpr hit),ite_eq_right hit]
    exact h.insert hu hk hit (fresh hit) len

theorem words_append (p : W) (xs ys : Payload) :
    wordsAt p (xs ++ ys) = wordsAt p xs ⋆ wordsAt (p + bytes xs) ys := by
  induction xs generalizing p with
  | nil => simp [wordsAt,bytes,emp_sep]
  | cons x xs ih =>
    rw [List.cons_append,wordsAt,wordsAt,ih,sep_assoc,bytes_cons,BitVec.add_assoc]

theorem record_at (p link key : W) (ys tail : Payload) :
    wordsAt p (record link key ys tail) =
      candidateAt p link key ys ⋆ wordsAt (p + (bytes ys + 24)) tail := by
  simp only [record,wordsAt,words_append,candidateAt,dataAt,BitVec.add_assoc]
  simp only [show (8:W) + 8 = 16 from rfl,show (8:W) + 16 = 24 from rfl]
  ac_rfl

end Store
end GenericLace.Native.Snapshots
