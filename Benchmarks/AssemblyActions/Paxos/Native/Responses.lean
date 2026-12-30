module

public import Rows
import all Kraken.Separation

@[expose] public section

namespace PaxosNative
open GenericLace.Native Std.ExtHashMap

def triggered (phase : W) (s : Slot) (x : Row) : Bool :=
  x.tag == phase && if phase = 1 then decide (s.maximum < x.bal) else !(decide (x.bal < s.maximum))

def reply (phase : W) (s : Slot) (x : Row) : Row :=
  ⟨phase + 2, x.bal, s.acc, if phase = 1 then s.prior else 0,
    if phase = 1 then s.value else x.value⟩

def responses (phase : W) (s : Slot) (xs : List Row) : List Row :=
  (xs.filter (triggered phase s)).map (reply phase s)

def buffer (p ptr dst : W) (s : Slot) (xs spare : List Row) : Mem 64 → Prop :=
  rowsAt p xs ⋆ (slotAt ptr s ⋆ rowsAt dst spare)

/-- Operational read/write obligations of one loop iteration. -/
def Result (phase : W) (s : Slot) (x : Row) (dst : W) (m : Mem 64) (dst' : W) (m' : Mem 64) : Prop :=
  if triggered phase s x then
    Writable dst (reply phase s x) m ∧ dst' = dst + 40 ∧ m' = put dst (reply phase s x) m
  else dst' = dst ∧ m' = m

inductive Sweep (phase ptr : W) (s : Slot) :
    W → Nat → W → Mem 64 → W → Mem 64 → Prop where
  | done {p dst m} : Sweep phase ptr s p 0 dst m dst m
  | step {p n dst m dst' m' stop out x} :
      ReadRow p x m → ReadSlot ptr s m → x.bal.toNat < 2 ^ 63 →
      Result phase s x dst m dst' m' →
      Sweep phase ptr s (p+40) n dst' m' stop out →
      Sweep phase ptr s p (n+1) dst m stop out

/-- The scan is safe with one spare row per input, independent of how many
responses are enabled. All unfilled rows retain their original contents. -/
theorem sweep {phase p ptr dst : W} {s : Slot} {xs spare : List Row} {m : Mem 64}
    {R : Mem 64 → Prop} (fit : ∀ x ∈ xs, x.bal.toNat < 2^63) (capacity : xs.length ≤ spare.length)
    (h : (buffer p ptr dst s xs spare ⋆ R) m) :
    let ys := responses phase s xs
    ∃ out, Sweep phase ptr s p xs.length dst m (endAt dst ys) out ∧
      (buffer p ptr dst s xs (ys ++ spare.drop ys.length) ⋆ R) out := by
  induction xs generalizing p dst m spare R with
  | nil =>
    exact ⟨m, by simp [responses, endAt, Sweep.done], h⟩
  | cons x xs ih =>
    obtain ⟨small, fit⟩ := List.forall_mem_cons.mp fit
    simp only [buffer, rowsAt, sep_assoc] at h
    have row := read_row h
    rw [sep_comm_l _ (slotAt ptr s), sep_comm_l _ (slotAt ptr s)] at h
    have slot := read_slot h
    rw [sep_comm_l _ (rowsAt dst spare), sep_comm_l _ (rowsAt dst spare),
      sep_comm_l _ (rowsAt dst spare)] at h
    dsimp only
    rw [responses, List.filter_cons]
    split
    · rename_i yes
      cases spare with
      | nil => simp at capacity
      | cons z zs =>
        have cap := Nat.le_of_succ_le_succ capacity
        rw [rowsAt, sep_assoc] at h
        obtain ⟨hw, post⟩ := write_row (reply phase s x) h
        have ordered : (buffer (p+40) ptr (dst+40) s xs zs ⋆
            (rowAt dst (reply phase s x) ⋆ (rowAt p x ⋆ R))) (put dst (reply phase s x) m) := by
          rw [show (buffer (p+40) ptr (dst+40) s xs zs ⋆
              (rowAt dst (reply phase s x) ⋆ (rowAt p x ⋆ R))) =
             rowAt dst (reply phase s x) ⋆ (rowsAt (dst+40) zs ⋆
              (slotAt ptr s ⋆ (rowAt p x ⋆ (rowsAt (p+40) xs ⋆ R)))) by unfold buffer; ac_rfl]
          exact post
        obtain ⟨out, tail, after⟩ := ih fit cap ordered
        rw [List.map_cons, endAt_cons, List.length_cons, List.length_cons, List.drop_succ_cons, List.cons_append]
        refine ⟨out, .step row slot small ?_ tail, ?_⟩
        · rw [Result, ite_eq_left yes]
          exact ⟨hw, rfl, rfl⟩
        · simp only [buffer, rowsAt, responses] at after ⊢
          simpa only [sep_assoc, sep_comm, sep_comm_l] using after
    · rename_i no
      have cap : xs.length ≤ spare.length := Nat.le_trans (Nat.le_succ _) capacity
      have ordered : (buffer (p+40) ptr dst s xs spare ⋆ (rowAt p x ⋆ R)) m := by
        rw [show (buffer (p+40) ptr dst s xs spare ⋆ (rowAt p x ⋆ R)) =
             rowsAt dst spare ⋆ (slotAt ptr s ⋆ (rowAt p x ⋆ (rowsAt (p+40) xs ⋆ R))) by
             unfold buffer; ac_rfl]
        exact h
      obtain ⟨out, tail, after⟩ := ih fit cap ordered
      refine ⟨out, .step row slot small ?_ tail, ?_⟩
      · rw [Result, ite_eq_right no]
        exact ⟨rfl, rfl⟩
      · simp only [buffer, rowsAt, responses] at after ⊢
        simpa only [sep_assoc, sep_comm, sep_comm_l] using after

end PaxosNative
