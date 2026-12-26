module

public import Commit

/-! A pointer-free key for online interning. Every value contributes words
to the fixed fields and to the variable-length payload. Equality of an
encoding followed by arbitrary further fields determines both the value
and the remainder. This lets us keep the per-server fields contiguous. -/

@[expose] public section

namespace RaftWords
open GenericLace.Native
open RaftCommit (word)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Tape where
  fields : List W
  payload : List W
  deriving Inhabited

def Tape.join (x y : Tape) : Tape := ⟨x.fields ++ y.fields, x.payload ++ y.payload⟩
def Tape.flat (x : Tape) := x.fields ++ x.payload

def Separate {α : Type} (f : α → Tape) : Prop :=
  ∀ a b h k, (f a).fields ++ h = (f b).fields ++ k →
    h = k ∧ ∀ x y, (f a).payload ++ x = (f b).payload ++ y → a = b ∧ x = y

structure Codec (α : Type) where
  put : α → Tape
  separate : Separate put

namespace Codec
variable {α β : Type}

def words (c : Codec α) (a : α) := (c.put a).flat

theorem cancel (c : Codec α) (a b : α) (xs ys : List W)
    (h : c.words a ++ xs = c.words b ++ ys) : a = b ∧ xs = ys := by
  simp only [words, Tape.flat, List.append_assoc] at h
  obtain ⟨eq, rest⟩ := c.separate a b _ _ h
  exact rest xs ys eq

theorem injective (c : Codec α) {a b : α} (h : c.words a = c.words b) : a = b :=
  (c.cancel a b [] [] (by simpa using h)).1

def via (c : Codec β) (f : α → β) (inj : ∀ a b, f a = f b → a = b) : Codec α :=
  ⟨fun a => c.put (f a), by
    intro a b h k eq
    obtain ⟨hk, rest⟩ := c.separate (f a) (f b) h k eq
    refine ⟨hk, fun x y e => ?_⟩
    obtain ⟨ab, xy⟩ := rest x y e
    exact ⟨inj _ _ ab, xy⟩⟩

def pair (c : Codec α) (d : Codec β) : Codec (α × β) :=
  ⟨fun x => (c.put x.1).join (d.put x.2), by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h k eq
    simp only [Tape.join, List.append_assoc] at eq
    obtain ⟨tail, ca⟩ := c.separate a a' _ _ eq
    obtain ⟨hk, db⟩ := d.separate b b' h k tail
    refine ⟨hk, fun x y e => ?_⟩
    simp only [Tape.join, List.append_assoc] at e
    obtain ⟨rfl, e1⟩ := ca _ _ e
    obtain ⟨rfl, e2⟩ := db _ _ e1
    exact ⟨rfl, e2⟩⟩

/-- Only the largest unsigned word is reserved. Larger naturals use
an escape, one low limb and a recursively encoded high part. -/
def digits (n : Nat) : List W :=
  if n < 2 ^ 64 - 1 then [word n]
  else word (2^64-1) :: word (n % (2^64)) :: digits (n / (2^64))
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem eq_word (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    word x = word y ↔ x = y := by
  simp only [word, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem digits_cancel (a b : Nat) (xs ys : List W)
    (h : digits a ++ xs = digits b ++ ys) : a = b ∧ xs = ys := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rw [digits.eq_def a, digits.eq_def b] at h
    split at h <;> split at h
    · simp only [List.cons_append, List.nil_append, List.cons.injEq,
        eq_word a b (by omega) (by omega)] at h
      exact h
    · simp only [List.cons_append, List.cons.injEq, eq_word a (2^64-1) (by omega) (by decide)] at h
      omega
    · simp only [List.cons_append, List.cons.injEq, eq_word (2^64-1) b (by decide) (by omega)] at h
      omega
    · simp only [List.cons_append, List.cons.injEq,
        eq_word _ _ (Nat.mod_lt a (by decide : 0 < 2^64)) (Nat.mod_lt b (by decide : 0 < 2^64))] at h
      obtain ⟨high, tail⟩ := ih (a / 2^64) (Nat.div_lt_self (by omega) (by decide)) _ h.2.2
      exact ⟨by omega, tail⟩

def nat : Codec Nat :=
  ⟨fun n => ⟨digits n, []⟩, by
    intro a b h k eq
    obtain ⟨rfl, rfl⟩ := digits_cancel a b _ _ eq
    exact ⟨rfl, fun _ _ e => ⟨rfl, e⟩⟩⟩

private theorem list_cancel (c : Codec α) (as bs : List α) (len : as.length = bs.length)
    (x y : List W) (h : as.flatMap c.words ++ x = bs.flatMap c.words ++ y) :
    as = bs ∧ x = y := by
  induction as generalizing bs with
  | nil => cases bs <;> first | exact ⟨rfl, h⟩ | simp at len
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := c.cancel a b _ _ h
      obtain ⟨rfl, h2⟩ := ih bs (by simpa using len) h1
      exact ⟨rfl, h2⟩

def list (c : Codec α) : Codec (List α) :=
  ⟨fun xs => ⟨digits xs.length, xs.flatMap c.words⟩, by
    intro as bs h k eq
    obtain ⟨len, rfl⟩ := digits_cancel as.length bs.length _ _ eq
    exact ⟨rfl, list_cancel c as bs len⟩⟩

def vector (n : Nat) (c : Codec α) : Codec (Fin n → α) :=
  ⟨fun a => (List.ofFn fun i => c.put (a i)).foldr Tape.join ⟨[], []⟩, by
    induction n with
    | zero =>
      intro a b h k eq
      exact ⟨eq, fun _ _ e => ⟨funext (fun i => Fin.elim0 i), e⟩⟩
    | succ n ih =>
      intro a b h k eq
      simp only [List.ofFn_succ, List.foldr_cons, Tape.join, List.append_assoc] at eq
      obtain ⟨tail, ca⟩ := c.separate (a 0) (b 0) _ _ eq
      obtain ⟨hk, db⟩ := ih (fun i => a i.succ) (fun i => b i.succ) h k tail
      refine ⟨hk, fun x y e => ?_⟩
      simp only [List.ofFn_succ, List.foldr_cons, Tape.join, List.append_assoc] at e
      obtain ⟨head, e⟩ := ca _ _ e
      obtain ⟨rest, e⟩ := db _ _ e
      refine ⟨?_, e⟩
      funext i
      exact Fin.cases head (fun j => congrFun rest j) i⟩

def optional [DecidableEq α] (c : Codec α) (zero : α) : Codec α :=
  ⟨fun x => if x = zero then ⟨[0], []⟩ else ⟨[1], c.words x⟩, by
    intro a b h k eq
    by_cases ha : a = zero <;> by_cases hb : b = zero <;> simp [ha, hb] at eq ⊢
    · exact eq
    · exact ⟨eq, fun x y => c.cancel a b x y⟩⟩

end Codec
end RaftWords
