module

public import ExpandMemory
import all Kraken.Separation

@[expose] public section

namespace PaxosNative.Agreement
open GenericLace.Native Input Std.ExtHashMap

abbrev Members := List (W × Bool)

def supports (x : Row) (a : W) (y : Row) : Bool :=
  y.tag == 4 && y.acc == a && y.bal == x.bal && y.value == x.value

def voted (xs : List Row) (x : Row) (a : W) := xs.any (supports x a)

def covers (xs : List Row) (x : Row) (q : Members) :=
  q.all fun a => !a.2 || voted xs x a.1

def accepted (xs : List Row) (qs : List Members) (x : Row) :=
  qs.any (covers xs x)

/-- A quorum must contain a member, so every chosen (ballot, value) pair
occurs among the votes. Once a chosen value is known, further votes for
that same value need no checks. -/
def scan (xs : List Row) (qs : List Members) : List Row → W → Bool
  | [], _ => true
  | x :: tail, seen =>
    if x.tag ≠ 4 then scan xs qs tail seen
    else if x.value = seen then scan xs qs tail seen
    else if accepted xs qs x then
      if seen = 0 then scan xs qs tail x.value else false
    else scan xs qs tail seen

def Elected (xs : List Row) (qs : List Members) (ys : List Row) (v : W) :=
  ∃ x ∈ ys, x.tag = 4 ∧ accepted xs qs x = true ∧ x.value = v

def Known (xs : List Row) (qs : List Members) (ys : List Row) (seen v : W) :=
  Elected xs qs ys v ∨ (seen ≠ 0 ∧ seen = v)

theorem scan_iff (xs : List Row) (qs : List Members) (ys : List Row) (seen : W)
    (positive : ∀ x ∈ ys, x.tag = 4 → x.value ≠ 0) :
    scan xs qs ys seen = true ↔ ∀ a b, Known xs qs ys seen a → Known xs qs ys seen b → a = b := by
  induction ys generalizing seen with
  | nil => simp [scan,Known,Elected]; grind
  | cons x ys ih =>
    obtain ⟨nz, tail⟩ := List.forall_mem_cons.mp positive
    have next (v : W) : Elected xs qs (x :: ys) v ↔
        (x.tag = 4 ∧ accepted xs qs x = true ∧ x.value = v) ∨ Elected xs qs ys v := by
      simp [Elected]
    rw [scan]
    (repeat' split) <;> simp only [ih _ tail,Known,next]
    all_goals try grind
    rename_i tag different accepted nonzero
    exact ⟨by intro h; contradiction, fun h => False.elim <| different <|
      h x.value seen (.inl (.inl ⟨Classical.byContradiction tag,accepted,rfl⟩)) (.inr ⟨nonzero,rfl⟩)⟩

/-- Only fields already present in the expansion descriptor are used.
Membership entries now need both the key and the membership flag. -/
structure Input where
  header : W
  rows : W
  messages : List Row
  quorums : W
  members : List Members
  count : Nat
  fields : Heap

namespace Input

variable (d : Input)

def live (F : Heap) := rowsAt d.rows d.messages ⋆ (d.fields ⋆ F)

structure Valid : Prop where
  width : d.count < 2 ^ 64
  span : d.messages.length * 40 < 2 ^ 64
  length : ∀ q ∈ d.members, q.length = d.count
  source : Word d.fields d.header d.rows
  stop : Word d.fields (d.header+8) (endAt d.rows d.messages)
  acceptors : Word d.fields (d.header+24) (.ofNat 64 d.count)
  firstQuorum : Word d.fields (d.header+48) d.quorums
  quorums : Chain d.fields (Selection d.fields) d.quorums d.members

end Input
end PaxosNative.Agreement
