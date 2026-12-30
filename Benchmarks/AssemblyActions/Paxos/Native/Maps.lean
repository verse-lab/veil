module

public import Rows
import all Kraken.Separation

@[expose] public section

namespace PaxosNative.Maps
open GenericLace.Native Std.ExtHashMap

/-- A zero operation initializes the three maps. Every normal operation
is a change row exactly as written by the transition enumerator. -/
def applyRow (x : Row) (s : Slot) : Slot :=
  if x.tag = 0 then ⟨s.acc, 0, 0, x.value⟩
  else if s.acc ≠ x.acc then s
  else if x.tag = 4 then ⟨s.acc, x.bal, x.bal, x.value⟩
  else if x.tag = 3 then {s with maximum := x.bal}
  else s

def fits (s : Slot) := s.maximum.toNat < 2 ^ 63 ∧ s.prior.toNat < 2 ^ 63

theorem apply_fits {x : Row} {s : Slot} (hb : x.bal.toNat < 2 ^ 63) (hs : fits s) :
    fits (applyRow x s) := by
  unfold applyRow
  split
  · exact ⟨by change 0 < 2 ^ 63; decide, by change 0 < 2 ^ 63; decide⟩
  split
  · exact hs
  split
  · exact ⟨hb, hb⟩
  split
  · exact ⟨hb,hs.2⟩
  · exact hs

def check (s : Slot) (ok : W) := if s.maximum < s.prior then (0 : W) else ok

def verdict : List Slot → W → W
  | [], ok => ok
  | s :: ss, ok => verdict ss (check s ok)

theorem verdict_one (ss : List Slot) (ok : W) :
    verdict ss ok = 1 ↔ ok = 1 ∧ ∀ s ∈ ss, s.prior ≤ s.maximum := by
  induction ss generalizing ok with
  | nil => simp [verdict]
  | cons s ss ih =>
    rw [verdict, ih, check, List.forall_mem_cons]
    split <;> simp_all [BitVec.lt_def, BitVec.le_def] <;> grind

def slotsAt : W → List Slot → Mem 64 → Prop
  | _, [] => emp
  | p, s :: ss => slotAt p s ⋆ slotsAt (p+32) ss

def putSlot (p : W) (s : Slot) (m : Mem 64) :=
  write (write (write (write m p s.acc) (p+8) s.maximum) (p+16) s.prior) (p+24) s.value

def WritableSlot (p : W) (s : Slot) (m : Mem 64) :=
  let m₁ := write m p s.acc
  let m₂ := write m₁ (p+8) s.maximum
  let m₃ := write m₂ (p+16) s.prior
  ∃ x : Slot, Cell p x.acc m ∧ Cell (p+8) x.maximum m₁ ∧
    Cell (p+16) x.prior m₂ ∧ Cell (p+24) x.value m₃

theorem write_slot {p : W} {x : Slot} {m : Mem 64} {R : Mem 64 → Prop}
    (s : Slot) (h : (slotAt p x ⋆ R) m) :
    WritableSlot p s m ∧ (slotAt p s ⋆ R) (putSlot p s m) := by
  simp only [WritableSlot, slotAt, sep_assoc] at h ⊢
  have a := Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ s.acc.toInt
  rw [sep_comm_l] at a
  have b := Mem.storeInt_sep _ 8 _ _ _ ⟨a, Int.toBytes_length _ _⟩ s.maximum.toInt
  repeat rw [sep_comm_l _ (wordAt (p+16) _)] at b
  have c := Mem.storeInt_sep _ 8 _ _ _ ⟨b, Int.toBytes_length _ _⟩ s.prior.toInt
  repeat rw [sep_comm_l _ (wordAt (p+24) _)] at c
  have d := Mem.storeInt_sep _ 8 _ _ _ ⟨c, Int.toBytes_length _ _⟩ s.value.toInt
  refine ⟨⟨x, ⟨_,h⟩, ⟨_,a⟩, ⟨_,b⟩, ⟨_,c⟩⟩, ?_⟩
  simpa only [putSlot, sep_assoc, sep_comm, sep_comm_l] using d

def region (p ptr dst : W) (op : Row) (xs spare : List Slot) :=
  slotsAt p xs ⋆ (rowAt ptr op ⋆ slotsAt dst spare)

inductive Steps (ptr : W) (op : Row) : W → W → List Slot → Mem 64 → Mem 64 → Prop where
  | done {p dst m} : Steps ptr op p dst [] m m
  | step {p dst xs m out x} :
      ReadSlot p x m → ReadRow ptr op m → fits (applyRow op x) →
      WritableSlot dst (applyRow op x) m →
      Steps ptr op (p+32) (dst+32) xs (putSlot dst (applyRow op x) m) out →
      Steps ptr op p dst (x::xs) m out

theorem steps {ptr p dst : W} {op : Row} {xs spare : List Slot} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : op.bal.toNat < 2 ^ 63) (bound : ∀ s ∈ xs, fits s)
    (len : spare.length = xs.length) (h : (region p ptr dst op xs spare ⋆ R) m) :
    ∃ out, Steps ptr op p dst xs m out ∧
      (region p ptr dst op xs (xs.map (applyRow op)) ⋆ R) out := by
  induction xs generalizing p dst spare m R with
  | nil =>
    simp at len
    subst spare
    exact ⟨_, .done, h⟩
  | cons x xs ih =>
    cases spare with
    | nil => simp at len
    | cons z zs =>
      simp only [region, slotsAt, sep_assoc] at h
      have slot := read_slot h
      repeat rw [sep_comm_l _ (rowAt ptr op)] at h
      have row := read_row h
      repeat rw [sep_comm_l _ (slotAt dst z)] at h
      obtain ⟨can, next⟩ := write_slot (applyRow op x) h
      obtain ⟨small,rest⟩ := List.forall_mem_cons.mp bound
      have before : (region (p+32) ptr (dst+32) op xs zs ⋆
          (slotAt p x ⋆ (slotAt dst (applyRow op x) ⋆ R))) (putSlot dst (applyRow op x) m) := by
        simpa only [region, sep_assoc, sep_comm, sep_comm_l] using next
      obtain ⟨out,tail,post⟩ := ih rest (Nat.succ.inj len) before
      refine ⟨out, .step slot row (apply_fits hb small) can tail, ?_⟩
      simpa only [region, List.map_cons, slotsAt, sep_assoc, sep_comm, sep_comm_l] using post

end PaxosNative.Maps
