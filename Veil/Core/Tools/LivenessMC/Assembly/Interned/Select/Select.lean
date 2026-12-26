module

public import Driver
public import Lasso.SCC.StreettPrune
import all Lasso.SCC.StreettPrune

namespace GenericLasso.Interned.Select
open GenericLace.Native Std.ExtHashMap

@[expose] public section

/-- Each pair stores an option's required marks and its singleton option bit. -/
def live (seen : W) : List (W × W) → W → W
  | [], acc => acc
  | (need, bit) :: rest, acc =>
    live seen rest (if need &&& seen = need then acc ||| bit else acc)

/-- Prefer the lowest committed available option, falling back to the lowest
available option. Subtracting from zero isolates its least significant bit. -/
def pick (available committed : W) : W :=
  let preferred := available &&& committed
  let choices := if preferred = 0 then available else preferred
  (0 - choices) &&& choices

/-- The mask names the selected options on success (count = 0) or all live
branches of the first unsatisfied conjunct on failure (count > 0). -/
def choose (committed available good : W) : List W → W → W × Nat
  | [], selected => (selected, 0)
  | mask :: rest, selected =>
    let a := mask &&& available
    if a = 0 then (if committed &&& mask = 0 then mask &&& good else 0, rest.length + 1)
    else choose committed available good rest (selected ||| pick a committed)

def run (opts : List (W × W)) (groups : List W) (committed alive seen : W) : W × Nat :=
  let good := live seen opts 0
  choose committed (alive &&& good) good groups 0

def GroupCells (m : Mem 64) : W → List W → Prop
  | _, [] => True
  | p, g :: gs => Cell p g m ∧ GroupCells m (p + 8) gs

def Readable (m : Mem 64) : W → List (W × W) → List W → Prop
  | p, [], gs => GroupCells m p gs
  | p, (need, bit) :: opts, gs =>
    Cell p need m ∧ Cell (p + 8) bit m ∧ Readable m (p + 16) opts gs

theorem length_ne (n : Nat) (h : n + 1 < 2^64) :
    BitVec.ofNat 64 (n + 1) ≠ 0 := by
  simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt h]

theorem pred (n : Nat) : BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ 1

end
open Lasso
variable {State : Type u} {L : Type w} {cs : CompiledSpec State L}

@[expose] public section

/-- Only the property contributes to the read-only input. Each option has
one record. Each conjunct has a mask for its contiguous range of options. -/
def options (cs : CompiledSpec State L) (i : Nat) : List (W × W) :=
  if i < cs.numOptions then
    (.ofNat 64 cs.optMarkMask[i]!, .ofNat 64 (2^i)) :: options cs (i + 1)
  else []
termination_by cs.numOptions - i

def interval (lo hi : Nat) : W :=
  .ofNat 64 (((1 <<< (hi - lo)) - 1) <<< lo)

def groups (cs : CompiledSpec State L) (i : Nat) : List W :=
  if i < cs.conjunctStart.size - 1 then
    interval cs.conjunctStart[i]! cs.conjunctStart[i+1]! :: groups cs (i + 1)
  else []
termination_by cs.conjunctStart.size - 1 - i

/-- The mask lists option indices in increasing order, including for failure. -/
def decode (w : W) : Array Nat := ((List.range 64).filter w.getLsbD).toArray

/-- Lasso queries the selected options only for an accepting component. -/
def Agrees (result : W × Nat) (failed : Option (Array Nat)) (selected : Array Nat) : Prop :=
  result.2 < 2^64 ∧
  if result.2 = 0 then failed = none ∧ selected = decode result.1
  else failed = some (decode result.1)

theorem options_length (cs : CompiledSpec State L) (i : Nat) :
    (options cs i).length = cs.numOptions - i := by
  induction i using options.induct cs with
  | case1 i hi ih => rw [options, ite_eq_left hi, List.length_cons, ih]; omega
  | case2 i hi => rw [options, ite_eq_right hi, List.length_nil]; omega

theorem groups_length (cs : CompiledSpec State L) (i : Nat) :
    (groups cs i).length = cs.conjunctStart.size - 1 - i := by
  induction i using groups.induct cs with
  | case1 i hi ih => rw [groups, ite_eq_left hi, List.length_cons, ih]; omega
  | case2 i hi => rw [groups, ite_eq_right hi, List.length_nil]; omega

end

private theorem interval_bit {lo hi : Nat} (h : hi ≤ 64) (j : Nat) :
    (interval lo hi).getLsbD j = true ↔ lo ≤ j ∧ j < hi := by
  simp only [interval, BitVec.getLsbD_ofNat, Bool.and_eq_true, decide_eq_true_eq,
    mask_testBit_iff]
  omega

private theorem test_live [BEq State] (hw : cs.WF) (hm : cs.numOptMarks ≤ 64)
    {i : Nat} (hi : i < cs.numOptions) (ms : Nat) :
    BitVec.ofNat 64 cs.optMarkMask[i]! &&& BitVec.ofNat 64 ms = BitVec.ofNat 64 cs.optMarkMask[i]! ↔
    optionLive cs ms i = true := by
  have fit : cs.optMarkMask[i]! < 2^64 := by
    by_contra h
    obtain ⟨j, hj, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_gt h)
    rw [hw.mask_eq _ hi, mask_testBit_iff] at hb
    have := hw.bit_lt hi hb.2
    omega
  rw [← BitVec.ofNat_and, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left fit), Nat.mod_eq_of_lt fit]
  simp [optionLive, Nat.and_comm]

private theorem live_bit [BEq State] (hw : cs.WF) (hn : cs.numOptions ≤ 64)
    (hm : cs.numOptMarks ≤ 64) (ms j i : Nat) (acc : W) :
    (live (.ofNat 64 ms) (options cs i) acc).getLsbD j = true ↔
      acc.getLsbD j = true ∨ i ≤ j ∧ j < cs.numOptions ∧ optionLive cs ms j = true := by
  induction i using options.induct cs generalizing acc with
  | case1 i hi ih =>
    rw [options, ite_eq_left hi, live, ih]
    simp only [test_live hw hm hi]
    by_cases hj : i = j
    · subst j
      have h64 : i < 64 := by omega
      split <;> simp_all [BitVec.getLsbD_ofNat]
    · have hle : i + 1 ≤ j ↔ i ≤ j := by omega
      split <;> simp [BitVec.getLsbD_ofNat, hj, hle]
  | case2 i hi =>
    rw [options, ite_eq_right hi, live]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, _, _⟩)
      · exact h
      · omega

private theorem decode_eq {arr : Array Nat} {w : W}
    (order : arr.toList.Pairwise (· < ·)) (bits : ∀ i, w.getLsbD i = true ↔ i ∈ arr) :
    arr = decode w := by
  apply Array.toList_inj.mp
  rw [decode, List.toList_toArray]
  have ord := (List.pairwise_lt_range (n := 64)).filter w.getLsbD
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => by omega) order ord
  apply (List.perm_ext_iff_of_nodup (order.imp Nat.ne_of_lt) (ord.imp Nat.ne_of_lt)).mpr
  intro i
  have hi : i ∈ arr.toList ↔ w.getLsbD i = true := by simpa using (bits i).symm
  rw [hi, List.mem_filter, List.mem_range]
  exact ⟨fun h => ⟨BitVec.lt_of_getLsbD h, h⟩, And.right⟩

private theorem ordered_push {arr : Array Nat} {o : Nat}
    (order : arr.toList.Pairwise (· < ·)) (lt : ∀ j ∈ arr, j < o) :
    (arr.push o).toList.Pairwise (· < ·) := by
  simpa [List.pairwise_append, order] using lt

/-- A common presentation of Lasso's two leftmost-option searches. -/
private def first (p : Nat → Bool) (lo hi : Nat) : Option Nat :=
  if lo < hi then if p lo then some lo else first p (lo+1) hi else none
termination_by hi - lo

private theorem first_one (cs : CompiledSpec State L) (a s lo hi : Nat) :
    selectOne cs a s lo hi = first (optionAvailable cs a s) lo hi := by
  induction lo using anyBitIn.induct hi with
  | case1 i h ih => rw [selectOne, first, ite_eq_left h, ite_eq_left h, ih]
  | case2 i h => rw [selectOne, first, ite_eq_right h, ite_eq_right h]

private theorem first_committed (cs : CompiledSpec State L) (b a s lo hi : Nat) :
    selectCommitted cs b a s lo hi =
      first (fun i => b.testBit i && optionAvailable cs a s i) lo hi := by
  induction lo using anyBitIn.induct hi with
  | case1 i h ih => rw [selectCommitted, first, ite_eq_left h, ite_eq_left h, ih]
  | case2 i h => rw [selectCommitted, first, ite_eq_right h, ite_eq_right h]

private theorem first_any (b lo hi : Nat) :
    anyBitIn b lo hi = (first b.testBit lo hi).isSome := by
  induction lo using anyBitIn.induct hi with
  | case1 i h ih =>
    rw [anyBitIn, first, ite_eq_left h, ite_eq_left h, ih]
    cases b.testBit i <;> rfl
  | case2 i h => rw [anyBitIn, first, ite_eq_right h, ite_eq_right h]; rfl

private def Lowest (w : W) : Option Nat → Prop
  | none => w = 0
  | some i => w.getLsbD i = true ∧ ∀ j, j < i → w.getLsbD j = false

private theorem lowest_first (w : W) (p : Nat → Bool) (lo hi : Nat)
    (bits : ∀ j, w.getLsbD j = true ↔ lo ≤ j ∧ j < hi ∧ p j = true) :
    Lowest w (first p lo hi) := by
  induction lo using anyBitIn.induct hi with
  | case1 i h ih =>
    rw [first, ite_eq_left h]
    split
    · next yes =>
      refine ⟨(bits i).mpr ⟨Nat.le_refl _, h, yes⟩, ?_⟩
      intro j hj
      apply Bool.eq_false_iff.mpr
      exact fun he => Nat.not_le_of_lt hj ((bits j).mp he).1
    · next no =>
      apply ih
      intro j
      rw [bits]
      by_cases hj : i = j
      · subst j; simp [no]
      · rw [show i + 1 ≤ j ↔ i ≤ j by omega]
  | case2 i h =>
    rw [first, ite_eq_right h, Lowest]
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    rw [show (0 : W).getLsbD j = false by simp]
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨_, _, _⟩ := (bits j).mp he
    omega

private theorem Lowest.empty {w : W} {o : Option Nat} (h : Lowest w o) :
    w = 0 ↔ o = none := by
  cases o with
  | none => exact ⟨fun _ => rfl, fun _ => h⟩
  | some i =>
    have he := h.1
    exact ⟨fun h0 => by simp [h0] at he, by simp⟩

private theorem Lowest.isolate {w : W} {i : Nat} (h : Lowest w (some i)) (j : Nat) :
    ((0 - w) &&& w).getLsbD j = true ↔ j = i := by
  obtain ⟨hi, hlt⟩ := h
  rw [show (0 : W) - w = -w by simp, BitVec.getLsbD_and, BitVec.getLsbD_neg]
  by_cases hj : j = i
  · subst j
    have hno : ¬ ∃ k < i, w.getLsbD k = true := by
      rintro ⟨k, hk, h⟩
      simp [hlt k hk] at h
    simp [hi, hno]
  · have ne : ¬j = i := hj
    by_cases hji : j < i
    · simp [hlt j hji, ne]
    by_cases hj64 : j < 64
    · have hex : ∃ k < j, w.getLsbD k = true := ⟨i, by omega, hi⟩
      cases hbit : w.getLsbD j <;> simp [hj64, hex, ne]
    · simp [BitVec.getLsbD_of_ge w j (Nat.le_of_not_gt hj64), ne]

private theorem pick_first {w c : W} {preferred any : Option Nat}
    (hp : Lowest (w &&& c) preferred) (ha : Lowest w any) (hne : w ≠ 0) :
    ∃ i, preferred.or any = some i ∧ w.getLsbD i = true ∧
      ∀ j, (pick w c).getLsbD j = true ↔ j = i := by
  cases preferred with
  | none =>
    cases any with
    | none => exact (hne ha).elim
    | some i =>
      refine ⟨i, rfl, ha.1, ?_⟩
      simp only [pick, ite_eq_left (show w &&& c = 0 from hp)]
      exact ha.isolate
  | some i =>
    have hne' : w &&& c ≠ 0 := (fun h => by cases hp.empty.mp h)
    have h := hp.1
    rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
    refine ⟨i, rfl, h.1, ?_⟩
    simp only [pick, ite_eq_right hne']
    exact hp.isolate

private theorem liveOptions_eq (cs : CompiledSpec State L) (s lo hi : Nat) (arr : Array Nat)
    (w : W) (order : arr.toList.Pairwise (· < ·)) (lt : ∀ j ∈ arr, j < lo)
    (bits : ∀ j, w.getLsbD j = true ↔ j ∈ arr ∨ lo ≤ j ∧ j < hi ∧ optionLive cs s j = true) :
    liveOptionsIn cs s lo hi arr = decode w := by
  induction lo using anyBitIn.induct hi generalizing arr with
  | case1 i hi' ih =>
    rw [liveOptionsIn, ite_eq_left hi']
    split
    · next yes =>
      apply ih _ (ordered_push order lt)
      · intro j hj
        rcases Array.mem_push.mp hj with h | rfl
        · exact Nat.lt_succ_of_lt (lt j h)
        · exact Nat.lt_succ_self _
      intro j
      rw [bits, Array.mem_push]
      by_cases hj : i = j
      · subst j; simp [yes, hi']
      · rw [show i + 1 ≤ j ↔ i ≤ j by omega]
        simp [Ne.symm hj]
    · next no =>
      apply ih _ order (fun j hj => Nat.lt_succ_of_lt (lt j hj))
      intro j
      rw [bits]
      by_cases hj : i = j
      · subst j; simp [no]
      · rw [show i + 1 ≤ j ↔ i ≤ j by omega]
  | case2 i hi' =>
    rw [liveOptionsIn, ite_eq_right hi']
    apply decode_eq order
    intro j
    rw [bits]
    constructor
    · rintro (h | ⟨_, _, _⟩)
      · exact h
      · omega
    · exact Or.inl

private theorem failed_eq (cs : CompiledSpec State L) (b s lo hi : Nat)
    (good : W) (small : hi ≤ 64)
    (bits : ∀ j, j < hi → (good.getLsbD j = true ↔ optionLive cs s j = true)) :
    (if anyBitIn b lo hi then some #[] else some (liveOptionsIn cs s lo hi #[])) =
      some (decode (if BitVec.ofNat 64 b &&& interval lo hi = 0
        then interval lo hi &&& good else 0)) := by
  have hb : Lowest (BitVec.ofNat 64 b &&& interval lo hi) (first b.testBit lo hi) := by
    apply lowest_first
    intro j
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Bool.and_eq_true, decide_eq_true_eq,
      interval_bit small]
    exact ⟨fun ⟨⟨_, h⟩, hlo, hhi⟩ => ⟨hlo, hhi, h⟩, fun ⟨hlo, hhi, h⟩ =>
      ⟨⟨Nat.lt_of_lt_of_le hhi small, h⟩, hlo, hhi⟩⟩
  rw [first_any]
  simp only [hb.empty]
  cases first b.testBit lo hi with
  | some i =>
    have hz : decode 0#64 = #[] := (decode_eq (by simp) (by simp)).symm
    simp [hz]
  | none =>
    suffices h : liveOptionsIn cs s lo hi #[] = decode (interval lo hi &&& good) by
      simpa using h
    apply liveOptions_eq _ _ _ _ _ _ (by simp) (by simp)
    intro j
    simp only [BitVec.getLsbD_and, Bool.and_eq_true, interval_bit small, Array.not_mem_empty,
      false_or, and_assoc]
    by_cases hj : j < hi
    · rw [bits j hj]
    · simp [hj]

private theorem available_bits (cs : CompiledSpec State L) (a s lo hi : Nat)
    (good : W) (small : hi ≤ 64)
    (bits : ∀ j, j < hi → (good.getLsbD j = true ↔ optionLive cs s j = true)) (j : Nat) :
    (interval lo hi &&& (BitVec.ofNat 64 a &&& good)).getLsbD j = true ↔
      lo ≤ j ∧ j < hi ∧ optionAvailable cs a s j = true := by
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, interval_bit small, optionAvailable,
    BitVec.getLsbD_ofNat, decide_eq_true_eq, and_assoc]
  by_cases hj : j < hi
  · rw [bits j hj]
    simp [Nat.lt_of_lt_of_le hj small]
  · simp [hj]

private theorem choose_agrees [BEq State] (hw : cs.WF) (hn : cs.numOptions ≤ 64)
    (ng : cs.conjunctStart.size - 1 < 2^64) (b a s : Nat) (good : W)
    (bits : ∀ j, j < cs.numOptions → (good.getLsbD j = true ↔ optionLive cs s j = true))
    (i : Nat) (sel : W) (arr : Array Nat)
    (order : arr.toList.Pairwise (· < ·)) (lt : ∀ j ∈ arr, j < cs.conjunctStart[i]!)
    (enc : ∀ j, sel.getLsbD j = true ↔ j ∈ arr) :
    Agrees (choose (.ofNat 64 b) (.ofNat 64 a &&& good) good (groups cs i) sel)
      (firstUnsatFrom cs b a s i) (selectFrom cs b a s i arr) := by
  induction i using groups.induct cs generalizing sel arr with
  | case2 i hi =>
    rw [groups, ite_eq_right hi, choose, firstUnsatFrom, ite_eq_right hi, selectFrom, ite_eq_right hi]
    exact ⟨show 0 < 2^64 by decide, by simpa using decode_eq order enc⟩
  | case1 i hi ih =>
    let lo := cs.conjunctStart[i]!
    let stop := cs.conjunctStart[i+1]!
    have hstop : stop ≤ cs.numOptions := by
      rw [hw.numOptions_eq]
      exact starts_mono (sz := fun k => (cs.spec.conjuncts[k]!).size) hw.start_succ
        _ (Nat.le_refl _) (i+1) (by rw [hw.conjunctStart_size] at hi; omega)
    have small := Nat.le_trans hstop hn
    have localBits := fun j (hj : j < stop) => bits j (Nat.lt_of_lt_of_le hj hstop)
    let available := interval lo stop &&& (BitVec.ofNat 64 a &&& good)
    have hb := available_bits cs a s lo stop good small localBits
    have ha : Lowest available (selectOne cs a s lo stop) := by
      rw [first_one]
      exact lowest_first _ _ _ _ hb
    rw [groups, ite_eq_left hi, choose, firstUnsatFrom, ite_eq_left hi, selectFrom, ite_eq_left hi]
    by_cases empty : available = 0
    · have hnone := ha.empty.mp empty
      dsimp only [available, lo, stop] at empty hnone
      simp only [empty, ite_true, hnone, Option.isSome_none, Bool.false_eq_true, ite_false]
      refine ⟨by rw [groups_length]; omega, ?_⟩
      exact failed_eq cs b s lo stop good small localBits
    · have hp : Lowest (available &&& BitVec.ofNat 64 b) (selectCommitted cs b a s lo stop) := by
        rw [first_committed]
        apply lowest_first
        intro j
        rw [BitVec.getLsbD_and, Bool.and_eq_true, BitVec.getLsbD_ofNat, Bool.and_eq_true,
          decide_eq_true_eq, Bool.and_eq_true]
        change (available.getLsbD j = true ∧ _) ↔ _
        dsimp only [available]
        rw [hb]
        exact ⟨fun ⟨⟨hl, hh, hv⟩, _, he⟩ => ⟨hl, hh, he, hv⟩, fun ⟨hl, hh, he, hv⟩ =>
          ⟨⟨hl, hh, hv⟩, Nat.lt_of_lt_of_le hh small, he⟩⟩
      obtain ⟨o, ho, hoBit, hoPick⟩ := pick_first hp ha empty
      have ⟨hlo, hhi, _⟩ := (hb o).mp hoBit
      have hsome : (selectOne cs a s lo stop).isSome = true := by
        cases hh : selectOne cs a s lo stop with
        | none => exact (empty (ha.empty.mpr hh)).elim
        | some => rfl
      change selectPref cs b a s lo stop = some o at ho
      dsimp only [available, lo, stop] at empty ho hsome
      simp only [empty, ite_false, ho, hsome, ite_true]
      refine ih _ _ (ordered_push order (fun j hj => Nat.lt_of_lt_of_le (lt j hj) hlo)) ?_ ?_
      · intro j hj
        rcases Array.mem_push.mp hj with h | rfl
        · exact Nat.lt_trans (lt j h) (Nat.lt_of_le_of_lt hlo hhi)
        · exact hhi
      · intro j
        rw [BitVec.getLsbD_or, Bool.or_eq_true, enc, Array.mem_push]
        exact or_congr_right (hoPick j)

/-- For a well-formed compiled spec the masks decode to the very arrays
returned by Lasso, including committed preferences and empty branch lists. -/
public theorem correct [BEq State] (hw : cs.WF) (hn : cs.numOptions ≤ 64)
    (hm : cs.numOptMarks ≤ 64) (ng : cs.conjunctStart.size - 1 < 2^64) (b a s : Nat) :
    Agrees (run (options cs 0) (groups cs 0) (.ofNat 64 b) (.ofNat 64 a) (.ofNat 64 s))
      (firstUnsatisfied cs b a s) (selectedOptions cs b a s) := by
  unfold run firstUnsatisfied selectedOptions
  apply choose_agrees hw hn ng
  · intro j hj
    rw [live_bit hw hn hm]
    simp [hj]
  · simp
  · simp
  · simp

public theorem Agrees.words {r : W × Nat} {failed : Option (Array Nat)} {selected : Array Nat}
    (h : Agrees r failed selected) :
    if BitVec.ofNat 64 r.2 = 0 then failed = none ∧ selected = decode r.1
    else failed = some (decode r.1) := by
  have hz : BitVec.ofNat 64 r.2 = 0 ↔ r.2 = 0 := by
    simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt h.1]
  simpa only [hz] using h.2

end GenericLasso.Interned.Select
