module

public import InternTable
public import Maps
public import ExpandMemory
import all Kraken.Separation

@[expose] public section

namespace PaxosNative.Snapshot
open GenericLace.Native GenericLace.Native.Snapshots Maps Std.ExtHashMap

def fields : List Slot → Payload
  | [] => []
  | x :: xs => x.acc :: x.maximum :: x.prior :: x.value :: fields xs

def packets : List Row → Payload
  | [] => []
  | x :: xs => x.tag :: x.bal :: x.acc :: x.prior :: x.value :: packets xs

/-- All the words in one state, excluding the hash chain and key. -/
def pack (slots : List Slot) (rows : List Row) : Payload :=
  BitVec.ofNat 64 rows.length :: (fields slots ++ packets rows)

def stride (slots : List Slot) : W := BitVec.ofNat 64 slots.length * 32

def source (p : W) (slots : List Slot) : W := p + 32 + stride slots

def size (slots : List Slot) (rows : List Row) : W :=
  8 + stride slots + BitVec.ofNat 64 rows.length * 40

theorem stride_cons (x : Slot) (xs : List Slot) : stride (x::xs) = 32 + stride xs := by
  simp [stride,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_comm]

theorem fields_length (xs : List Slot) : (fields xs).length = xs.length * 4 := by
  induction xs <;> simp [fields, *,Nat.add_mul]

theorem packets_length (xs : List Row) : (packets xs).length = xs.length * 5 := by
  induction xs <;> simp [packets, *,Nat.add_mul]

theorem width (ss : List Slot) (xs : List Row) : bytes (pack ss xs) = size ss xs := by
  simp [pack,bytes,size,fields_length,packets_length,stride,Nat.add_mul,BitVec.ofNat_add,
    BitVec.ofNat_mul,BitVec.mul_assoc]
  bv_omega

theorem last (p : W) (ss : List Slot) (xs : List Row) :
    endAt (source p ss) xs = size ss xs + p + 24 := by
  unfold endAt source size
  bv_omega

theorem count (p : W) (ss : List Slot) (xs : List Row) :
    endAt (source p ss) xs - p - 24 = size ss xs := by
  rw [last]
  bv_omega

private theorem fieldsAt (p : W) (ss : List Slot) (rest : Payload) :
    wordsAt p (fields ss ++ rest) = slotsAt p ss ⋆ wordsAt (p + stride ss) rest := by
  induction ss generalizing p with
  | nil => simp [fields,slotsAt,stride,emp_sep]
  | cons s ss ih =>
    simp only [fields,List.cons_append,wordsAt,slotsAt,slotAt,stride_cons,sep_assoc,ih]
    simp only [← BitVec.add_assoc,show p+8+8 = p+16 by bv_omega,
      show p+16+8 = p+24 by bv_omega,show p+24+8 = p+32 by bv_omega]

private theorem packetsAt (p : W) (xs : List Row) :
    wordsAt p (packets xs) = rowsAt p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [packets,wordsAt,rowsAt,rowAt,sep_assoc,ih]
    simp [BitVec.add_assoc]

theorem data (p : W) (ss : List Slot) (xs : List Row) :
    dataAt p (pack ss xs) =
      wordAt p (size ss xs) ⋆ (wordAt (p+24) (.ofNat 64 xs.length) ⋆
        (slotsAt (p+32) ss ⋆ rowsAt (source p ss) xs)) := by
  rw [dataAt,width,pack,wordsAt,fieldsAt,packetsAt,source]
  simp [BitVec.add_assoc]

private theorem packets_equal {xs ys : List Row} (h : packets xs = packets ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [packets]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases x; cases y
      simp only [packets,List.cons.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl,rfl,e⟩ := h
      exact congrArg (List.cons _) (ih e)

/-- With a fixed runtime acceptor domain, key equality compares precisely
all three maps and the full ordered message list. -/
theorem equal {ss ts : List Slot} {xs ys : List Row} (length : ss.length = ts.length) :
    pack ss xs = pack ts ys ↔ ss = ts ∧ xs = ys := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  induction ss generalizing ts with
  | nil =>
    cases ts with
    | nil => exact ⟨rfl,packets_equal (List.cons.inj h).2⟩
    | cons => contradiction
  | cons s ss ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      cases s; cases t
      simp only [pack,fields,List.cons_append,List.cons.injEq] at h
      obtain ⟨n,rfl,rfl,rfl,rfl,e⟩ := h
      obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj length) (List.cons.injEq .. |>.mpr ⟨n,e⟩)
      exact ⟨rfl,rfl⟩

end PaxosNative.Snapshot
