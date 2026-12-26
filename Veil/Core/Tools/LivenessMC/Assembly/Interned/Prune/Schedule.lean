module

public import Queue
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Prune
open GenericLace.Native Lasso Std.ExtHashMap

/-- A nonempty batch of siblings sharing an SCC. Fresh batches go at
the end of the current pass's prefix, before its caller's pending jobs. -/
structure Batch where
  addr : W
  committed : W
  todo : W
  live : addr ≠ 0
  work : todo ≠ 0

def head : List Batch → W
  | [] => 0
  | x :: _ => x.addr

def cursor (q : W) : List Batch → W
  | [] => q
  | x :: xs => cursor x.addr xs

def nodes : List Batch → Mem 64 → Prop
  | [] => emp
  | b :: bs => header b.addr (head bs) b.committed b.todo ⋆ nodes bs

def queue (q : W) (xs : List Batch) := wordAt q (head xs) ⋆ nodes xs

/-- A segment owns the incoming link and excludes the final link.
The final link belongs to the suffix, including when that suffix is empty. -/
def segment (q : W) : List Batch → Mem 64 → Prop
  | [] => emp
  | b :: bs => wordAt q b.addr ⋆ (wordAt (b.addr+8) b.committed ⋆
      (wordAt (b.addr+16) b.todo ⋆ segment b.addr bs))

theorem split (q : W) (xs ys : List Batch) :
    queue q (xs ++ ys) = segment q xs ⋆ queue (cursor q xs) ys := by
  induction xs generalizing q with
  | nil => simp [segment, cursor, emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, segment, cursor]
    rw [show queue q (x :: (xs ++ ys)) = wordAt q x.addr ⋆
       (wordAt (x.addr+8) x.committed ⋆ (wordAt (x.addr+16) x.todo ⋆ queue x.addr (xs ++ ys))) by
         simp only [queue, head, nodes, header, sep_assoc]; ac_rfl, ih]
    simp only [sep_assoc]

def newBatch (p c mask : W) (hp : p ≠ 0) : List Batch :=
  if h : eligible c mask = 0 then [] else [⟨p,c,eligible c mask,hp,h⟩]

def spareAfter (p c mask x y z : W) :=
  if eligible c mask = 0 then header p x y z else emp

theorem installed (q : W) (xs ys : List Batch) (p c mask x y z : W) (hp : p ≠ 0) :
    let tail := cursor q xs
    let extra := newBatch p c mask hp
    cursor q (xs ++ extra) = (if eligible c mask = 0 then tail else p) ∧
    install tail p (head ys) c mask x y z ⋆ (segment q xs ⋆ nodes ys) =
      queue q ((xs ++ extra) ++ ys) ⋆ spareAfter p c mask x y z := by
  intro tail extra
  have join : ∀ a : W, ∀ bs : List Batch, cursor a (xs ++ bs) = cursor (cursor a xs) bs := by
    clear tail
    induction xs with
    | nil => intros; rfl
    | cons b bs ih => intros; rw [List.cons_append, cursor, cursor, ih]
  rw [join, List.append_assoc, split]
  simp only [extra, newBatch, tail, install, spareAfter]
  split
  · simp only [cursor, List.nil_append, spare, queue, sep_assoc, true_and]
    ac_rfl
  · simp only [cursor, List.cons_append, List.nil_append, link, queue, nodes, head, sep_assoc,
      sep_emp, true_and]
    ac_rfl

def tail (b : Batch) (bs : List Batch) : List Batch :=
  if h : remaining b.todo = 0 then bs
  else {b with todo := remaining b.todo, work := h} :: bs

def released (b : Batch) (bs : List Batch) :=
  if remaining b.todo = 0 then header b.addr (head bs) b.committed 0 else emp

theorem advanced (q : W) (b : Batch) (bs : List Batch) :
    advance q b.addr (head bs) b.committed b.todo ⋆ nodes bs =
      queue q (tail b bs) ⋆ released b bs := by
  simp only [advance, tail, released]
  split
  · simp only [queue, sep_assoc]
    ac_rfl
  · simp only [queue, nodes, head, link, sep_assoc, sep_emp]

variable {σ : Type u} [BEq σ] [Hashable σ] (states : W → Std.HashSet σ)

def schedule (xs : List Batch) : List (Candidate σ) :=
  xs.flatMap fun b => candidates (states b.addr) b.committed b.todo

def chosen (b : Batch) : Candidate σ := ⟨states b.addr, (firstBit b.todo ||| b.committed).toNat⟩

theorem next_eq (b : Batch) (bs : List Batch) :
    schedule states (b :: bs) = chosen states b :: schedule states (tail b bs) := by
  rw [schedule, List.flatMap_cons, pop _ _ _ b.work, List.cons_append]
  simp only [chosen, schedule, tail]
  split
  · rename_i last
    simp [candidates, (none_iff _).mpr last]
  · rfl

theorem offer_eq (xs ys : List Batch) (p c mask : W) (hp : p ≠ 0) :
    schedule states ((xs ++ newBatch p c mask hp) ++ ys) =
      (schedule states xs ++ candidates (states p) c (eligible c mask)) ++ schedule states ys := by
  simp only [schedule, List.flatMap_append, newBatch]
  split
  · rename_i done
    simp [candidates, (none_iff _).mpr done]
  · simp

end GenericLasso.Interned.Prune
