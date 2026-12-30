module

public import Lasso.InternNat.Check
public import Driver
import all Kraken.Separation
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP

/-!
The live-edge and non-root return cases of the interned DFS share one merge.
The two result registers replace the parent's lowlink and acceptance mask.
The caller owns the stack and retained successors. It supplies the edge
mask, the child's mask (zero on a live edge), and the cycle bit.
-/

@[expose] public section

namespace GenericLasso.Interned.Merge
open Lasso
universe u w

abbrev Word := BitVec 64

/-- Six input words followed by the two return registers. -/
abbrev Routine := Word → Word → Word → Word → Word → Word → Word → Word → Prop

def Computes (returns : Routine) : Prop :=
  ∀ (low mask target edge child cycleBit : Word),
    low.toNat < 2^63 → target.toNat < 2^63 →
    returns low mask target edge child cycleBit
      (if low < target then low else target) (mask ||| edge ||| child ||| cycleBit)

/-- For a live edge, replacing the top frame from the two return registers
agrees with the whole update, including the stop flag. -/
def UpdateCorrect (returns : Routine) : Prop :=
  ∀ {State : Type u} [BEq State] [Hashable State]
    (aux : StreettAuxF State) (marks : Std.HashSet Nat) (target n low mask : Nat),
    aux.dstack.back? = some (low, mask) →
    low < 2^63 → target < 2^63 → n < 64 →
    mask < 2^64 → marksToBitmask marks < 2^64 →
    ∃ low' mask' : Word,
      returns (.ofNat 64 low) (.ofNat 64 mask) (.ofNat 64 target)
        (.ofNat 64 (marksToBitmask marks)) 0 (.ofNat 64 (1 <<< n)) low' mask' ∧
      streettUpdateP n aux marks target =
        ({ aux with dstack := aux.dstack.pop.push (low'.toNat, mask'.toNat) }, false)

/-- When a non-root child returns, the caller stashes its successors,
pops the child and replaces the parent's frame with the returned pair. -/
def PopCorrect (returns : Routine) : Prop :=
  ∀ {State : Type u} {L : Type w} [BEq State] [Hashable State] [Inhabited State]
    (cs : CompiledSpec State L) (curRegions : Nat) (aux : StreettAuxF State)
    (step : DFSStep State Nat) (low mask childLow childMask : Nat),
    aux.dstack.back? = some (childLow, childMask) →
    aux.dstack.pop.back? = some (low, mask) → childLow ≠ step.pos →
    low < 2^63 → childLow < 2^63 → cs.numMarks < 64 →
    mask < 2^64 → step.acc < 2^64 → childMask < 2^64 →
    ∃ low' mask' : Word,
      returns (.ofNat 64 low) (.ofNat 64 mask) (.ofNat 64 childLow)
        (.ofNat 64 step.acc) (.ofNat 64 childMask) (.ofNat 64 (1 <<< cs.numMarks)) low' mask' ∧
      streettPopF cs curRegions aux step =
        ({ aux with
             dstack := aux.dstack.pop.pop.push (low'.toNat, mask'.toNat)
             liveSuccs := aux.liveSuccs.setIfInBounds step.pos step.succ
             liveOpts := aux.liveOpts.setIfInBounds step.pos step.succOpts }, false)

theorem compareWords (x y : Word) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x - y).msb = true ↔ x < y := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_sub, BitVec.lt_def]
  omega

private theorem merge_numbers {returns : Routine} (h : Computes returns)
    {low mask target edge child n : Nat}
    (hl : low < 2^63) (ht : target < 2^63) (hn : n < 64)
    (hm : mask < 2^64) (he : edge < 2^64) (hc : child < 2^64) :
    ∃ low' mask' : Word,
      returns (.ofNat 64 low) (.ofNat 64 mask) (.ofNat 64 target)
        (.ofNat 64 edge) (.ofNat 64 child) (.ofNat 64 (1 <<< n)) low' mask' ∧
      low'.toNat = min low target ∧
      mask'.toNat = mask ||| edge ||| child ||| (1 <<< n) := by
  have hb : (1 <<< n : Nat) < 2^64 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hn
  have l : (BitVec.ofNat 64 low).toNat = low := Nat.mod_eq_of_lt (by omega)
  have t : (BitVec.ofNat 64 target).toNat = target := Nat.mod_eq_of_lt (by omega)
  refine ⟨_, _, h _ _ _ _ _ _ (by rwa [l]) (by rwa [t]), ?_, ?_⟩
  · simp only [BitVec.lt_def, l, t]
    split <;> omega
  · simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt he,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hb]

theorem update_correct {returns : Routine} (h : Computes returns) : UpdateCorrect returns := by
  intro State _ _ aux marks target n low mask top hl ht hn hm he
  obtain ⟨low', mask', call, hlow, hmask⟩ := merge_numbers h hl ht hn hm he (show 0 < 2^64 by decide)
  refine ⟨low', mask', call, ?_⟩
  simp only [streettUpdateP, top, hlow, hmask, Nat.or_zero]

theorem pop_correct {returns : Routine} (h : Computes returns) : PopCorrect returns := by
  intro State L _ _ _ cs curRegions aux step low mask childLow childMask top parent nonroot
    hl ht hn hm he hc
  obtain ⟨low', mask', call, hlow, hmask⟩ := merge_numbers h hl ht hn hm he hc
  refine ⟨low', mask', call, ?_⟩
  simp only [streettPopF, top, parent, nonroot, ite_false, hlow, hmask]

section Driver
open Lasso.InternNat

variable {State : Type u} {L : Type w} [BEq State] [Hashable State] [Inhabited State]
  [LawfulBEq State] [LawfulHashable State]
  {returns : Routine}
  (cs : CompiledSpec State L) (cr : Nat)
  (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
  {μ : Type x} (expand : μ → State → Expansion State × μ) (m : μ)
  (aux : StreettAuxF State) (step : DFSStep State Nat) (hs : step.succMarks.size = step.succ.size)
  (rest : List (Frame State Nat))

/-- The actual Lasso driver resumes at the next edge after the live-edge
merge. Equality preserves the optional witness, counts and all retained data. -/
theorem dfs_update (correct : UpdateCorrect.{u} returns) (target low mask : Nat)
    (index : step.idx < step.succ.size)
    (live : (streettOpsP cs cr).getStatus aux step.succ[step.idx] = .live target)
    (top : aux.dstack.back? = some (low, mask))
    (hl : low < 2^63) (ht : target < 2^63) (hn : cs.numMarks < 64)
    (hm : mask < 2^64) (he : marksToBitmask (step.succMarks[step.idx]'(by omega)) < 2^64) :
    ∃ low' mask' : Word,
      returns (.ofNat 64 low) (.ofNat 64 mask) (.ofNat 64 target)
        (.ofNat 64 (marksToBitmask (step.succMarks[step.idx]'(by omega)))) 0
        (.ofNat 64 (1 <<< cs.numMarks)) low' mask' ∧
      low'.toNat ≤ low ∧
      dfsGoM (streettOpsP cs cr) succs edgeMarks expand m aux (⟨step, hs⟩ :: rest) =
        dfsGoM (streettOpsP cs cr) succs edgeMarks expand m
          { aux with dstack := aux.dstack.pop.push (low'.toNat, mask'.toNat) }
          (⟨{ step with idx := step.idx + 1 }, hs⟩ :: rest) := by
  obtain ⟨low', mask', call, update⟩ :=
    correct aux _ target cs.numMarks low mask top hl ht hn hm he
  refine ⟨low', mask', call, ?_, ?_⟩
  · have key := congrArg (fun r : StreettAuxF State × Bool => r.1.dstack.back?) update
    simp [streettUpdateP, top] at key
    exact key.1 ▸ Nat.min_le_left _ _
  rw [dfsGoM.eq_def]
  simp only [index, dite_true, live]
  change (streettOpsP cs cr).update aux (step.succMarks[step.idx]'(by omega)) target = _ at update
  simp only [update, Bool.false_eq_true, ite_false]

/-- On a non-root return the driver resumes at the parent, with both
successor arrays retained for the eventual root scan. -/
theorem dfs_pop (correct : PopCorrect.{u, w} returns) (low mask childLow childMask : Nat)
    (done : ¬step.idx < step.succ.size)
    (top : aux.dstack.back? = some (childLow, childMask))
    (parent : aux.dstack.pop.back? = some (low, mask)) (nonroot : childLow ≠ step.pos)
    (hl : low < 2^63) (ht : childLow < 2^63) (hn : cs.numMarks < 64)
    (hm : mask < 2^64) (he : step.acc < 2^64) (hc : childMask < 2^64) :
    ∃ low' mask' : Word,
      returns (.ofNat 64 low) (.ofNat 64 mask) (.ofNat 64 childLow)
        (.ofNat 64 step.acc) (.ofNat 64 childMask) (.ofNat 64 (1 <<< cs.numMarks)) low' mask' ∧
      low'.toNat ≤ low ∧
      dfsGoM (streettOpsP cs cr) succs edgeMarks expand m aux (⟨step, hs⟩ :: rest) =
        dfsGoM (streettOpsP cs cr) succs edgeMarks expand m
          { aux with
              dstack := aux.dstack.pop.pop.push (low'.toNat, mask'.toNat)
              liveSuccs := aux.liveSuccs.setIfInBounds step.pos step.succ
              liveOpts := aux.liveOpts.setIfInBounds step.pos step.succOpts } rest := by
  obtain ⟨low', mask', call, pop⟩ :=
    correct cs cr aux step low mask childLow childMask top parent nonroot hl ht hn hm he hc
  refine ⟨low', mask', call, ?_, ?_⟩
  · have key := congrArg (fun r : StreettAuxF State × Bool => r.1.dstack.back?) pop
    simp [streettPopF, top, nonroot, parent] at key
    exact key.1 ▸ Nat.min_le_left _ _
  rw [dfsGoM.eq_def]
  change (streettOpsP cs cr).pop succs edgeMarks aux step = _ at pop
  simp only [done, dite_false, pop]

end Driver

section Frame

open GenericLace.Native Std.ExtHashMap

/-- Only the parent frame's first two words and the cycle bit in the pass
record are accessed by the combine block. -/
def frameAt (frame pass low mask cycleBit : Word) : Mem 64 → Prop :=
  wordAt frame low ⋆ wordAt (frame + 8) mask ⋆ wordAt (pass + 96) cycleBit

variable {frame pass low mask cycleBit : Word} {m : Mem 64} {R : Mem 64 → Prop}

theorem loads (h : (frameAt frame pass low mask cycleBit ⋆ R) m) :
    Cell frame low m ∧ Cell (frame + 8) mask m ∧ Cell (pass + 96) cycleBit m := by
  simp only [frameAt, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_, ?_⟩
  · rw [sep_comm_l] at h
    exact ⟨_, h⟩
  · rw [sep_comm_l _ (wordAt _ cycleBit), sep_comm_l _ (wordAt _ cycleBit)] at h
    exact ⟨_, h⟩

theorem stores (low' mask' : Word) (h : (frameAt frame pass low mask cycleBit ⋆ R) m) :
    Cell frame low m ∧ Cell (frame + 8) mask (write m frame low') ∧
    (frameAt frame pass low' mask' cycleBit ⋆ R)
      (write (write m frame low') (frame + 8) mask') := by
  simp only [frameAt, sep_assoc] at h ⊢
  have first := Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ low'.toInt
  rw [sep_comm_l] at first
  refine ⟨⟨_, h⟩, ⟨_, first⟩, ?_⟩
  rw [sep_comm_l]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨first, Int.toBytes_length _ _⟩ mask'.toInt

end Frame

end GenericLasso.Interned.Merge
