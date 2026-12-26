module

public import WitnessResult
public import Select
import all Lasso.SCC.StreettPrune
import all Lasso.SCC.StreettPruneFast

/-! The report-time fairness test uses the same selector as SCC closure.
A cycle is fair iff every edge has a realization in the reporting region
and the selector fails on no conjunct. Option marks must be checked on
that edge, inside its own option and the reporting restriction. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Lasso

variable {σ : Type u} {L : Type w} [BEq σ] {cs : CompiledSpec σ L}

private theorem options_iff (wf : cs.WF) (edges : List (σ × σ)) :
    cs.fairCycleOpts edges = true ↔
      (∀ e ∈ edges, (cs.spec.regionSuccs cs.restrict e.1).contains e.2) ∧
      firstUnsatisfied cs 0 (scanLetters cs edges).1 (scanLetters cs edges).2 = none := by
  rw [CompiledSpec.fairCycleOpts,Bool.and_eq_true,List.all_eq_true]
  apply and_congr_right
  intro _
  simp only [List.all_eq_true,List.mem_range,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,Array.all_eq_true]
  rw [firstUnsatisfied]
  constructor
  · intro satisfied
    cases eq : firstUnsatFrom cs 0 (scanLetters cs edges).1 (scanLetters cs edges).2 0 with
    | none => rfl
    | some bad =>
      obtain ⟨i,_,lim,fail,_⟩ := firstUnsatFrom_eq_some 0 bad eq
      rw [wf.conjunctStart_size] at lim
      obtain ⟨o,good,⟨⟨lo,hi⟩,regions⟩,marks⟩ := satisfied i (by omega)
      have := (optionAvailable_letters cs wf edges o good).mpr ⟨regions,by intro g mem; obtain ⟨i,h,rfl⟩ := Array.getElem_of_mem mem; exact marks i h⟩
      rw [fail o lo hi] at this
      contradiction
  · intro all i hi
    have lim : i < cs.conjunctStart.size-1 := by rw [wf.conjunctStart_size];omega
    obtain ⟨o,lo,stop,found⟩ := firstUnsatFrom_eq_none 0 all i (Nat.zero_le _) lim
    have good : o < cs.numOptions := by
      rw [wf.numOptions_eq]
      exact Nat.lt_of_lt_of_le stop (wf.start_mono _ (Nat.le_refl _) (i+1) hi)
    obtain ⟨regions,marks⟩ := (optionAvailable_letters cs wf edges o good).mp found
    exact ⟨o,good,⟨⟨lo,stop⟩,regions⟩,fun i h => marks _ (Array.getElem_mem h)⟩

def selected (cs : CompiledSpec σ L) (alive seen : W) :=
  Select.run (Select.options cs 0) (Select.groups cs 0) 0 alive seen

theorem fair_iff (wf : cs.WF) (small : cs.numOptions ≤ 64)
    (marks : cs.numOptMarks ≤ 64) (fit : cs.conjunctStart.size-1 < 2 ^ 64)
    (edges : List (σ × σ)) :
    let r := scanLetters cs edges
    cs.fairCycleOpts edges = true ↔
      (∀ e ∈ edges, (cs.spec.regionSuccs cs.restrict e.1).contains e.2) ∧
      BitVec.ofNat 64 (selected cs (.ofNat 64 r.1) (.ofNat 64 r.2)).2 = 0 := by
  intro r
  rw [options_iff wf]
  apply and_congr_right
  intro _
  have ok := (Select.correct wf small marks fit 0 r.1 r.2).words
  split at ok
  · rename_i eq
    exact iff_of_true ok.1 eq
  · rename_i ne
    exact iff_of_false (by rw [ok];simp) ne

def mask (n : Nat) : W := .ofNat 64 ((1 <<< n)-1)

def alive (cs : CompiledSpec σ L) : List (σ × σ) → W
  | [] => mask cs.numOptions
  | e::es => .ofNat 64 (cs.edgeBits e) &&& alive cs es

def seen (cs : CompiledSpec σ L) : List (σ × σ) → W
  | [] => 0
  | e::es => .ofNat 64 (cs.edgeBits e >>> cs.numOptions) ||| seen cs es

omit [BEq σ] in
theorem alive_eq (cs : CompiledSpec σ L) (es : List (σ × σ)) :
    alive cs es = BitVec.ofNat 64 (scanLetters cs es).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  induction es with
  | nil => simp [alive,mask,scanLetters,scanLabels]
  | cons e es ih =>
    rw [alive,BitVec.getLsbD_and,ih]
    simp only [BitVec.getLsbD_ofNat,decide_eq_true lt,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    by_cases small : i < cs.numOptions
    · simp [Bool.and_eq_true,cs.edgeBits_testBit_lt e small,scanLetters_fst_testBit _ _ _ small]
    simp [scanLetters,scanLabels_fst_testBit,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,small]

theorem seen_eq (wf : cs.WF) (es : List (σ × σ)) :
    seen cs es = BitVec.ofNat 64 (scanLetters cs es).2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  induction es with
  | nil => simp [seen,scanLetters,scanLabels]
  | cons e es ih =>
    rw [seen,BitVec.getLsbD_or,ih]
    simp only [BitVec.getLsbD_ofNat,decide_eq_true lt,Bool.true_and,Nat.testBit_shiftRight]
    apply Bool.eq_iff_iff.mpr
    simp [cs.edgeBits_testBit_ge wf,scanLetters_snd_testBit _ wf]

end GenericLasso.Interned.Path.Validate
