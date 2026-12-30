module

public import Intern
import all Kraken.Separation

@[expose] public section

namespace GenericLace.Native.Snapshots
open Std.ExtHashMap

abbrev Heap := Mem 64 → Prop

/-- All previously adopted snapshots in reverse insertion order. Each
bucket is the subsequence of records whose computed address is that slot. -/
def chain (d : Table) (b : W) (xs : List Node) :=
  xs.filter fun x => bucket d x.data == b

def bucketsAt (d : Table) (xs : List Node) : List W → Heap
  | [] => emp
  | b :: bs => wordAt b (head (chain d b xs)) ⋆ (nodes (chain d b xs) ⋆ bucketsAt d xs bs)

def indexAt (i : W) : List Node → Heap
  | [] => emp
  | x :: xs => wordAt (i+x.key) x.ptr ⋆ indexAt i xs

def tableAt (d : Table) (bs : List W) (xs : List Node) (spare : List W) : Heap :=
  header d ⋆ (wordAt (d.addr+24) d.next ⋆ (bucketsAt d xs bs ⋆
    (indexAt d.index xs ⋆ wordsAt (d.index+d.next) spare)))

def candidateAt (p link key : W) (ys : Payload) : Heap :=
  wordAt (p+8) link ⋆ (wordAt (p+16) key ⋆ dataAt p ys)

def staged (d : Table) (bs : List W) (xs : List Node) (spare : List W)
    (p link key : W) (ys : Payload) :=
  candidateAt p link key ys ⋆ tableAt d bs xs spare

def next (d : Table) := {d with next := d.next+8}

def after (d : Table) (bs : List W) (xs : List Node) (spare : List W)
    (p link key : W) (ys : Payload) :=
  if search ys xs = none ∧ d.next ≠ d.stop then
    tableAt (next d) bs (newNode d p ys :: xs) spare.tail
  else staged d bs xs spare p link key ys

theorem search_chain (d : Table) (xs : List Node) (ys : Payload) :
    search ys (chain d (bucket d ys) xs) = search ys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [chain,List.filter_cons]
    split
    · unfold chain at ih
      simp only [search,ih]
    · rename_i h
      have ne : ys ≠ x.data := by intro e; subst ys; simp at h
      rw [search,ite_eq_right ne]
      exact ih

private theorem next_chain (d : Table) (b : W) (xs : List Node) :
    chain (next d) b xs = chain d b xs := rfl

private theorem other_buckets {d : Table} {bs : List W} {p : W} {ys : Payload} (xs : List Node)
    (other : bucket d ys ∉ bs) :
    bucketsAt (next d) (newNode d p ys :: xs) bs = bucketsAt d xs bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mem_cons,not_or] at other
    obtain ⟨ne,rest⟩ := other
    have same : chain (next d) b (newNode d p ys :: xs) = chain d b xs := by
      rw [next_chain,chain,List.filter_cons]
      simp [newNode,ne,chain]
    rw [bucketsAt,bucketsAt,same,ih rest]

private theorem focus_bucket {d : Table} {bs : List W} (xs : List Node) (p : W) (ys : Payload)
    (nd : bs.Nodup) (used : bucket d ys ∈ bs) :
    let b := bucket d ys
    let old := chain d b xs
    let new := newNode d p ys :: old
    ∃ G : Heap, bucketsAt d xs bs = wordAt b (head old) ⋆ (nodes old ⋆ G) ∧
      bucketsAt (next d) (newNode d p ys :: xs) bs = wordAt b (head new) ⋆ (nodes new ⋆ G) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp used with eq | tail
    · subst b
      refine ⟨bucketsAt d xs bs,rfl,?_⟩
      have h : chain (next d) (bucket d ys) (newNode d p ys :: xs) =
          newNode d p ys :: chain d (bucket d ys) xs := by
        rw [next_chain,chain,List.filter_cons]
        simp [newNode,chain]
      rw [bucketsAt,h,other_buckets xs absent]
    · have ne : bucket d ys ≠ b := fun e => absent (e ▸ tail)
      have same : chain (next d) b (newNode d p ys :: xs) = chain d b xs := by
        rw [next_chain,chain,List.filter_cons]
        simp [newNode,ne,chain]
      obtain ⟨G,old,new⟩ := ih nd tail
      refine ⟨wordAt b (head (chain d b xs)) ⋆ (nodes (chain d b xs) ⋆ G),?_,?_⟩
      · rw [bucketsAt,old]; ac_rfl
      · rw [bucketsAt,same,new]; ac_rfl

theorem focus_table (d : Table) (bs : List W) (xs : List Node) (spare : List W)
    (p link key : W) (ys : Payload)
    (nd : bs.Nodup) (used : bucket d ys ∈ bs)
    (endIndex : d.stop = d.next + bytes spare)
    (capacity : spare.length * 8 < 2 ^ 64) :
    let old := chain d (bucket d ys) xs
    ∃ G : Heap,
      staged d bs xs spare p link key ys = region d p link key (spare.headD 0) old ys ⋆ G ∧
      after d bs xs spare p link key ys = result d p link key (spare.headD 0) old ys ⋆ G := by
  obtain ⟨G,old,new⟩ := focus_bucket xs p ys nd used
  cases spare with
  | nil =>
    have full : d.next = d.stop := by rw [endIndex]; simp [bytes]
    have same : staged d bs xs [] p link key ys =
        region d p link key 0 (chain d (bucket d ys) xs) ys ⋆ (indexAt d.index xs ⋆ G) := by
      simp only [staged,candidateAt,tableAt,old,region,ite_eq_left full,wordsAt,sep_emp,emp_sep]
      ac_rfl
    refine ⟨_,same,?_⟩
    simpa only [after,result,search_chain,List.headD_nil,full,ne_eq,not_true_eq_false,
      and_false,ite_false] using same
  | cons z zs =>
    have room : d.next ≠ d.stop := by rw [endIndex]; exact bytes_ne _ _ _ capacity
    let rest := indexAt d.index xs ⋆ (wordsAt (d.index+d.next+8) zs ⋆ G)
    have same : staged d bs xs (z::zs) p link key ys =
        region d p link key z (chain d (bucket d ys) xs) ys ⋆ rest := by
      simp only [staged,candidateAt,tableAt,old,region,ite_eq_right room,wordsAt,rest]
      ac_rfl
    refine ⟨rest,same,?_⟩
    dsimp only [after,result,List.headD_cons]
    rw [search_chain]
    split
    · rw [tableAt,new,indexAt]
      simp only [installed,newNode,next,rest,BitVec.add_assoc]
      ac_rfl
    · exact same

end GenericLace.Native.Snapshots
