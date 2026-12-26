module

public import Driver
import all Kraken.Separation

@[expose] public section

namespace GenericLace.Native.Snapshots
open Std.ExtHashMap

abbrev Payload := List W

def bytes (xs : Payload) := BitVec.ofNat 64 (xs.length * 8)

/-- Bucket selection never decides equality. Every collision is resolved
by comparing the length and the entire word sequence. -/
def mix (h x : W) :=
  let t := (h + (h <<< 5)) ^^^ x
  t ^^^ (t >>> 7)

def digest (xs : Payload) := xs.foldl mix (bytes xs)

structure Node where
  ptr : W
  key : W
  data : Payload

def head : List Node → W
  | [] => 0
  | x :: _ => x.ptr

def search (ys : Payload) : List Node → Option Node
  | [] => none
  | x :: xs => if ys = x.data then some x else search ys xs

theorem search_found {ys : Payload} {xs : List Node} {x : Node}
    (h : search ys xs = some x) : x ∈ xs ∧ x.data = ys := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [search] at h
    split at h
    · cases h; exact ⟨List.mem_cons_self,by symm; assumption⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem search_absent (ys : Payload) (xs : List Node) :
    search ys xs = none ↔ ∀ x ∈ xs, x.data ≠ ys := by
  induction xs with
  | nil => simp [search]
  | cons x xs ih =>
    rw [search,List.forall_mem_cons]
    split <;> grind

/-- Only one bucket and one unused key slot can be touched. The rest of
the table, previous key slots and the checker are part of the frame. -/
structure Table where
  addr : W
  heads : W
  mask : W
  index : W
  next : W
  stop : W

def bucket (d : Table) (ys : Payload) := d.heads + (digest ys &&& d.mask)

def newNode (d : Table) (p : W) (ys : Payload) : Node := ⟨p,d.next,ys⟩

def answer (d : Table) (xs : List Node) (ys : Payload) : W :=
  match search ys xs with
  | some x => x.key
  | none => if d.next = d.stop then 0 else d.next

def dataAt (p : W) (ys : Payload) :=
  wordAt p (bytes ys) ⋆ wordsAt (p+24) ys

def nodes : List Node → Mem 64 → Prop
  | [] => emp
  | x :: xs =>
    wordAt (x.ptr+8) (head xs) ⋆ (wordAt (x.ptr+16) x.key ⋆ (dataAt x.ptr x.data ⋆ nodes xs))

def header (d : Table) :=
  wordAt d.addr d.heads ⋆ (wordAt (d.addr+8) d.mask ⋆
    (wordAt (d.addr+16) d.index ⋆ wordAt (d.addr+32) d.stop))

def region (d : Table) (p oldLink oldKey oldSlot : W) (xs : List Node) (ys : Payload) :=
  wordAt (p+8) oldLink ⋆ (wordAt (p+16) oldKey ⋆ (wordAt (bucket d ys) (head xs) ⋆
    ((if d.next = d.stop then emp else wordAt (d.index+d.next) oldSlot) ⋆
    (wordAt (d.addr+24) d.next ⋆ (header d ⋆ (dataAt p ys ⋆ nodes xs))))))

def installed (d : Table) (p : W) (xs : List Node) (ys : Payload) :=
  let chain := newNode d p ys :: xs
  wordAt (d.addr+24) (d.next+8) ⋆ (header d ⋆ (wordAt (d.index+d.next) p ⋆
    (wordAt (bucket d ys) (head chain) ⋆ nodes chain)))

def result (d : Table) (p oldLink oldKey oldSlot : W) (xs : List Node) (ys : Payload) :=
  if search ys xs = none ∧ d.next ≠ d.stop then installed d p xs ys
  else region d p oldLink oldKey oldSlot xs ys

def readWords (m : Mem 64) : W → Payload → Prop
  | _, [] => True
  | p, y :: ys => Cell p y m ∧ readWords m (p+8) ys

def readNodes (m : Mem 64) : List Node → Prop
  | [] => True
  | x :: xs => Cell x.ptr (bytes x.data) m ∧ Cell (x.ptr+8) (head xs) m ∧
    Cell (x.ptr+16) x.key m ∧ readWords m (x.ptr+24) x.data ∧ readNodes m xs

variable {p oldLink oldKey oldSlot : W} {ys : Payload} {xs : List Node}
  {m : Mem 64} {F : Mem 64 → Prop} {d : Table}

private theorem read_words (h : (wordsAt p ys ⋆ F) m) : readWords m p ys := by
  induction ys generalizing p F with
  | nil => trivial
  | cons y ys ih =>
    rw [wordsAt,sep_assoc] at h
    refine ⟨⟨_,h⟩,?_⟩
    rw [sep_comm_l] at h
    exact ih h

private theorem read_nodes (h : (nodes xs ⋆ F) m) : readNodes m xs := by
  induction xs generalizing F with
  | nil => trivial
  | cons x xs ih =>
    simp only [nodes,dataAt,sep_assoc] at h
    refine ⟨?_,⟨_,h⟩,?_,?_,?_⟩
    · repeat rw [sep_comm_l _ (wordAt x.ptr _)] at h
      exact ⟨_,h⟩
    · rw [sep_comm_l] at h
      exact ⟨_,h⟩
    · repeat rw [sep_comm_l _ (wordsAt (x.ptr+24) _)] at h
      exact read_words h
    · repeat rw [sep_comm_l _ (nodes xs)] at h
      exact ih h

structure Readable (d : Table) (p : W) (xs : List Node) (ys : Payload) (m : Mem 64) : Prop where
  size : Cell p (bytes ys) m
  data : readWords m (p+24) ys
  heads : Cell d.addr d.heads m
  mask : Cell (d.addr+8) d.mask m
  index : Cell (d.addr+16) d.index m
  next : Cell (d.addr+24) d.next m
  stop : Cell (d.addr+32) d.stop m
  list : Cell (bucket d ys) (head xs) m
  chain : readNodes m xs

theorem readable (h : (region d p oldLink oldKey oldSlot xs ys ⋆ F) m) :
    Readable d p xs ys m := by
  simp only [region,header,dataAt,sep_assoc] at h
  constructor
  · repeat rw [sep_comm_l _ (wordAt p _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordsAt (p+24) _)] at h
    exact read_words h
  · repeat rw [sep_comm_l _ (wordAt d.addr _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (d.addr+8) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (d.addr+16) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (d.addr+24) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (d.addr+32) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (wordAt (bucket d ys) _)] at h
    exact ⟨_,h⟩
  · repeat rw [sep_comm_l _ (nodes xs)] at h
    exact read_nodes h

def install (d : Table) (p : W) (xs : List Node) (ys : Payload) (m : Mem 64) :=
  let a := write m (p+8) (head xs)
  let b := write a (p+16) d.next
  let c := write b (bucket d ys) p
  let e := write c (d.index+d.next) p
  write e (d.addr+24) (d.next+8)

def Writable (d : Table) (p : W) (xs : List Node) (ys : Payload) (m : Mem 64) :=
  let a := write m (p+8) (head xs)
  let b := write a (p+16) d.next
  let c := write b (bucket d ys) p
  let e := write c (d.index+d.next) p
  ∃ link key slot, Cell (p+8) link m ∧ Cell (p+16) key a ∧
    Cell (bucket d ys) (head xs) b ∧ Cell (d.index+d.next) slot c ∧ Cell (d.addr+24) d.next e

theorem write_node (room : d.next ≠ d.stop)
    (h : (region d p oldLink oldKey oldSlot xs ys ⋆ F) m) :
    Writable d p xs ys m ∧ (installed d p xs ys ⋆ F) (install d p xs ys m) := by
  simp only [region,sep_assoc,ite_eq_right room] at h
  have a := Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ (head xs).toInt
  rw [sep_comm_l] at a
  have b := Mem.storeInt_sep _ 8 _ _ _ ⟨a,Int.toBytes_length _ _⟩ d.next.toInt
  repeat rw [sep_comm_l _ (wordAt (bucket d ys) _)] at b
  have c := Mem.storeInt_sep _ 8 _ _ _ ⟨b,Int.toBytes_length _ _⟩ p.toInt
  repeat rw [sep_comm_l _ (wordAt (d.index+d.next) _)] at c
  have e := Mem.storeInt_sep _ 8 _ _ _ ⟨c,Int.toBytes_length _ _⟩ p.toInt
  repeat rw [sep_comm_l _ (wordAt (d.addr+24) _)] at e
  have post := Mem.storeInt_sep _ 8 _ _ _ ⟨e,Int.toBytes_length _ _⟩ (d.next+8).toInt
  refine ⟨⟨oldLink,oldKey,oldSlot,⟨_,h⟩,⟨_,a⟩,⟨_,b⟩,⟨_,c⟩,⟨_,e⟩⟩,?_⟩
  simpa only [installed,newNode,nodes,head,install,sep_assoc,sep_comm,sep_comm_l] using post

theorem bytes_cons (x : W) (xs : Payload) : bytes (x :: xs) = 8 + bytes xs := by
  simp [bytes,Nat.add_mul,BitVec.ofNat_add,BitVec.add_comm]

theorem bytes_ne (x : W) (xs : Payload) (i : W)
    (bound : (x :: xs).length * 8 < 2 ^ 64) :
    i ≠ i + bytes (x :: xs) := by
  intro eq
  have n := congrArg (· - i) eq
  rw [BitVec.sub_self,BitVec.add_comm,BitVec.add_sub_cancel] at n
  have h := congrArg BitVec.toNat n
  rw [bytes,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at h
  simp at h

theorem lengths_equal (xs ys : Payload) (hx : xs.length * 8 < 2 ^ 64)
    (hy : ys.length * 8 < 2 ^ 64) : bytes xs = bytes ys ↔ xs.length = ys.length := by
  simp only [← BitVec.toNat_inj,bytes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  omega

end GenericLace.Native.Snapshots
