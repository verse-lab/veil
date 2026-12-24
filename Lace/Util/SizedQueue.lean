module

public import Lean.Data.Json.FromToJson.Basic
meta import Aesop

@[expose] public section

/-! # Sized queues

The sequential search uses `SizedQueue` for its frontier, and a checked system can use it in its
states. Compared with `Std.Queue`, it has a constant-time size, `BEq` and `Hashable` instances, and
lemmas about its operations. The `simp` and `grind` lemmas are scoped: a proof that needs them should
`open scoped SizedQueue`. -/

/-- A functional FIFO queue that keeps track of its size, so that `size` takes constant time. -/
structure SizedQueue (α : Type) where
  front : List α
  back : List α
  size : Nat := 0
  h_size : size = front.length + back.length := by decide

namespace SizedQueue

instance : Membership α (SizedQueue α) where
  mem q x := x ∈ q.front ∨ x ∈ q.back

def empty {α} : SizedQueue α := ⟨[], [], 0, rfl⟩

instance {α} : Inhabited (SizedQueue α) := ⟨empty⟩

instance [BEq α] : BEq (SizedQueue α) where
  beq q1 q2 := q1.front == q2.front && q1.back == q2.back

private instance [BEq α] [PartialEquivBEq α] : PartialEquivBEq (List α) where
  symm {l1 l2} h := by
    induction l1 generalizing l2 with
    | nil => cases l2 <;> simp_all
    | cons x xs ih =>
      match l2 with
      | [] => simp at h
      | y :: ys =>
        simp [BEq.beq, List.beq] at h ⊢
        rw [PartialEquivBEq.symm]
        simp ; apply ih ; apply h.2 ; apply h.1
  trans {l1 l2 l3} h1 h2 := by
    induction l1 generalizing l2 l3 with
    | nil =>
      match l2 with
      | [] => simpa using h2
      | _ :: _ => simp at h1
    | cons x xs ih =>
      match l2, l3 with
      | [], _ => simp at h1
      | _ :: _, [] => simp at h2
      | y :: ys, z :: zs =>
        show List.beq (x :: xs) (z :: zs) = true
        have h1 : List.beq (x :: xs) (y :: ys) = true := h1
        have h2 : List.beq (y :: ys) (z :: zs) = true := h2
        rw [List.beq_cons_cons, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨BEq.trans h1.1 h2.1, ih h1.2 h2.2⟩

instance [BEq α] [EquivBEq α] : EquivBEq (SizedQueue α) where
  symm {a b} h := by
    change (b.front == a.front && b.back == a.back) = true
    have h : (a.front == b.front && a.back == b.back) = true := h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨(BEq.comm (α := List α) ▸ h.1 :), (BEq.comm (α := List α) ▸ h.2 :)⟩
  trans {a b c} h1 h2 := by
    change (a.front == c.front && a.back == c.back) = true
    have h1 : (a.front == b.front && a.back == b.back) = true := h1
    have h2 : (b.front == c.front && b.back == c.back) = true := h2
    simp only [Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨BEq.trans (α := List α) h1.1 h2.1, BEq.trans (α := List α) h1.2 h2.2⟩
  rfl {a} := by
    change (a.front == a.front && a.back == a.back) = true
    simp

instance [BEq α] [LawfulBEq α] : LawfulBEq (SizedQueue α) where
  eq_of_beq {q1 q2} h := by
    rcases q1 with ⟨f1, b1, s1, hs1⟩
    rcases q2 with ⟨f2, b2, s2, hs2⟩
    change (f1 == f2 && b1 == b2) = true at h
    rw [Bool.and_eq_true] at h
    have hf := eq_of_beq h.1; have hb := eq_of_beq h.2
    subst hf; subst hb
    have : s1 = s2 := by omega
    subst this; rfl

instance [Hashable α] : Hashable (SizedQueue α) where
  hash q :=
    -- Step 1: hash front left-to-right
    let h1 := q.front.foldl (init := 0) fun acc x => mixHash acc (hash x)
    -- Step 2: continue hashing rear right-to-left (= rear.reverse order)
    q.back.foldr (init := h1) fun x acc => mixHash acc (hash x)

instance [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] : LawfulHashable (SizedQueue α) where
  hash_eq {q1 q2} h := by
    rcases q1 with ⟨f1, b1, s1, hs1⟩
    rcases q2 with ⟨f2, b2, s2, hs2⟩
    change (f1 == f2 && b1 == b2) = true at h
    rw [Bool.and_eq_true] at h
    have hf := eq_of_beq h.1; have hb := eq_of_beq h.2
    subst hf; subst hb; rfl

@[scoped grind]
def norm {α} (q : SizedQueue α) : SizedQueue α :=
  match hf : q.front with
  | []    => ⟨q.back.reverse, [], q.size, by simp [q.h_size, hf, List.length_reverse]⟩
  | _::_  => q

@[scoped simp]
theorem norm_size {α} (q : SizedQueue α) : (norm q).size = q.size := by
  unfold norm
  split <;> rfl

@[scoped grind]
def enqueue {α} (q : SizedQueue α) (x : α) : SizedQueue α :=
  ⟨q.front, x :: q.back, q.size + 1, by simp [q.h_size, List.length_cons]; omega⟩ -- O(1)

@[scoped grind]
def dequeue? {α} (q : SizedQueue α) : Option (α × SizedQueue α) :=
  let nq := norm q
  match hf : nq.front with
  | []        => none
  | x :: xs   => some (x, ⟨xs, nq.back, q.size - 1, by
      have h1 := nq.h_size
      have h2 : nq.size = q.size := norm_size q
      simp only [hf, List.length_cons] at h1
      omega⟩)

def dequeueD {α} [Inhabited α] (q : SizedQueue α) : α × SizedQueue α :=
  let nq := norm q
  match hf : nq.front with
  | []        => (default, nq)
  | x :: xs   => (x, ⟨xs, nq.back, q.size - 1, by
      have h1 := nq.h_size
      have h2 : nq.size = q.size := norm_size q
      simp only [hf, List.length_cons] at h1
      omega⟩)

@[scoped grind]
def toList {α} (q : SizedQueue α) : List α :=
  q.front ++ q.back.reverse

instance [Repr α] : Repr (SizedQueue α) where
  reprPrec q p := reprPrec q.toList p

/-- Display the FIFO contents, independently of the queue's storage layout. -/
instance [Lean.ToJson α] : Lean.ToJson (SizedQueue α) where
  toJson q := Lean.toJson q.toList

@[scoped grind]
def isEmpty {α} (q : SizedQueue α) : Bool := q.size = 0

@[scoped grind]
def toArray {α} (q : SizedQueue α) : Array α :=
  -- CHECK Is there an implementation with better complexity
  q.front.toArray ++ q.back.toArray.reverse

@[scoped grind]
def ofList {α} (xs : List α) : SizedQueue α :=
  ⟨xs, [], xs.length, rfl⟩

def ofListWithKnownLength {α} (xs : List α) (len : { n : Nat // n = xs.length }) : SizedQueue α :=
  ⟨xs, [], len.val, len.property⟩

@[scoped simp] theorem ofListWithKnownLength_eq_ofList {α} (xs : List α)
    (len : { n : Nat // n = xs.length }) : ofListWithKnownLength xs len = ofList xs := by
  rcases len with ⟨n, rfl⟩ ; rfl

/-- Enqueue multiple elements, maintaining FIFO order. O(|items|). -/
def enqueueBatch {α} (q : SizedQueue α) (items : List α) : SizedQueue α :=
  ⟨q.front, items.reverseAux q.back, q.size + items.length, by
    simp [List.reverseAux_eq, List.length_append, List.length_reverse, q.h_size]
    omega⟩

/-- Dequeue up to `n` elements. Returns dequeued elements (in FIFO order)
    and the remaining queue. O(min(n, size)) amortized. -/
def dequeueBatch {α} (q : SizedQueue α) (n : Nat) : List α × SizedQueue α :=
  if h : q.size ≤ n then
    -- Not enough elements — return everything
    (q.toList, ⟨[], [], 0, rfl⟩)
  else
    -- q.size > n: will dequeue exactly n elements
    let res := q.front.splitAt n
    match h' : res with
    | (fromFront, frontRest) =>
      let nFront := fromFront.length
      if h'' : nFront ≥ n then
        -- Got all n from front
        (fromFront, ⟨frontRest, q.back, q.size - n, by
          rcases q with ⟨f, b, size, h_size⟩
          subst res nFront ; dsimp only at *
          grind
          ⟩)
      else
        -- front had < n, need (n - nFront) more from back.
        -- Since q.size > n, back has enough → result size = q.size - n.
        let res' := q.back.reverse.splitAt (n - nFront)
        match h''' : res' with
        | (fromBack, backRest) =>
          (fromFront ++ fromBack, ⟨backRest, [], q.size - n, by
            rcases q with ⟨f, b, size, h_size⟩
            subst res nFront ; dsimp only at *
            grind⟩)

-- ## Functional correctness of the functional queue

@[scoped simp, scoped grind =]
theorem toList_empty {α : Type} : SizedQueue.toList (SizedQueue.empty : SizedQueue α) = ([] : List α) := by
  simp [SizedQueue.empty, SizedQueue.toList]

@[scoped simp, scoped grind =]
theorem toList_enqueue {α : Type} (q : SizedQueue α) (x : α) :
    SizedQueue.toList (SizedQueue.enqueue q x) = SizedQueue.toList q ++ [x] := by
  simp only [toList, enqueue, List.reverse_cons, List.append_assoc]

@[scoped simp, scoped grind! .]
theorem dequeue?_spec {α : Type} (q : SizedQueue α) :
    match SizedQueue.dequeue? q with
    | none => SizedQueue.toList q = []
    | some (x, q') => SizedQueue.toList q = x :: SizedQueue.toList q' := by grind

/-- If an element is in the queue after a dequeue, it is in the original queue -/
@[scoped grind →]
theorem mem_of_mem_dequeue_tail {α : Type} (q q' : SizedQueue α) (x y : α)
    (h_dequeue : SizedQueue.dequeue? q = some (x, q'))
    (h_mem : y ∈ q') :
    y ∈ q := by
  have spec := dequeue?_spec q
  rw [h_dequeue] at spec
  -- spec: toList q = x :: toList q'
  unfold Membership.mem instMembership at h_mem ⊢
  cases h_mem with
  | inl h_front =>
    -- y ∈ q'.front
    -- Need to show: y ∈ q.front ∨ y ∈ q.back
    unfold toList at spec
    have : y ∈ q.front ++ q.back.reverse := by
      rw [spec]
      simp [h_front]
    simp [List.mem_append, List.mem_reverse] at this
    exact this
  | inr h_back =>
    -- y ∈ q'.back
    unfold toList at spec
    have : y ∈ q.front ++ q.back.reverse := by
      rw [spec]
      simp [List.mem_append, List.mem_reverse, h_back]
    simp [List.mem_append, List.mem_reverse] at this
    exact this

@[scoped grind →]
theorem mem_of_dequeue {α : Type} (q q' : SizedQueue α) (x : α)
    (h_dequeue : SizedQueue.dequeue? q = some (x, q')) :
    x ∈ q := by
  have spec := dequeue?_spec q
  rw [h_dequeue] at spec
  unfold Membership.mem instMembership
  unfold toList at spec
  have h_mem : x ∈ q.front ++ q.back.reverse := by
    grind
  unfold Membership.mem
  grind

/-- isEmpty returns true iff both front and back are empty -/
@[scoped grind =]
theorem isEmpty_iff_empty_lists {α : Type} (q : SizedQueue α) :
    q.isEmpty = true ↔ q.front = [] ∧ q.back = [] := by cases q ; simp [isEmpty] ; aesop

/-- isEmpty returns true iff no element is in the queue -/
@[scoped grind =]
theorem not_mem_iff_isEmpty {α : Type} (q : SizedQueue α) :
    q.isEmpty = true ↔ ∀ a : α, a ∉ q := by
  simp +instances [isEmpty_iff_empty_lists, SizedQueue.instMembership, List.eq_nil_iff_forall_not_mem]
  grind

/-- If an element is in a list, it is in the queue constructed from that list -/
theorem mem_ofList {α : Type} (L : List α) (x : α) :
  x ∈ L ↔ x ∈ SizedQueue.ofList L := by
  unfold SizedQueue.ofList ; simp +instances [SizedQueue.instMembership] at *

theorem mem_toList {α : Type} (L : SizedQueue α) (x : α) :
  x ∈ L ↔ x ∈ SizedQueue.toList L := by
  unfold SizedQueue.toList ; simp +instances [SizedQueue.instMembership] at *

@[scoped grind =]
theorem mem_enqueue_iff {α : Type} (q : SizedQueue α) (x y : α) :
  x ∈ q.enqueue y ↔ x ∈ q ∨ x = y := by
  rw [mem_toList, mem_toList, toList_enqueue] ; simp

@[scoped grind .]
theorem mem_dequeue_iff {α : Type} (q q' : SizedQueue α) (x y : α)
  (h : q.dequeue? = some (y, q')) :
  x ∈ q ↔ x ∈ q' ∨ x = y := by
  have tmp := dequeue?_spec q ; simp [h] at tmp
  rw [mem_toList, mem_toList, tmp] ; grind

end SizedQueue
