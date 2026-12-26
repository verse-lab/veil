module

public import Lasso.InternNat.Check
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Lasso.SCC.StreettPruneFast

/-!
The assembly stores each successor row immediately after expansion.
The reference assigns it only when the corresponding frame pops. This
file relates these two representations at every depth. Active ancestors
are below the first index inspected by the SCC scan and witness slice.
-/

namespace GenericLasso.Interned.Recorded
open Lasso Lasso.InternNat

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ]

private theorem shrink_row {α : Type u} (a : Array α) (x : α) {j lo : Nat} (_h : j < lo) :
    (a.setIfInBounds j x).shrink lo = (a.shrink lo).setIfInBounds j x := by
  apply Array.ext
  · simp only [Array.size_shrink, Array.size_setIfInBounds]
  intro k hk hk'
  have bound : k < a.size := by simp only [Array.size_shrink, Array.size_setIfInBounds] at hk; omega
  have below : k < (a.shrink lo).size := by simpa only [Array.size_setIfInBounds] using hk'
  rw [Array.getElem_shrink, Array.getElem_setIfInBounds bound, Array.getElem_setIfInBounds below]
  split <;> first | rfl | rw [Array.getElem_shrink]

private theorem suffix {α : Type u} (a : Array α) (x : α) {j lo : Nat} (h : j < lo) (stop : Nat) :
    (a.setIfInBounds j x).extract lo stop = a.extract lo stop := by
  rw [Array.setIfInBounds_def]
  split
  · rw [Array.extract_set, dite_eq_left h]
  · rfl

private theorem scan_tail (cs : CompiledSpec σ L) (idx : Std.HashMap σ Nat)
    (ss : Array (Array σ)) (os : Array (Array Nat)) (j : Nat) (xs : Array σ) (ys : Array Nat)
    (lo full i alive marks : Nat) (h : j < i) :
    scanLiveF cs idx (ss.setIfInBounds j xs) (os.setIfInBounds j ys) lo full i alive marks =
      scanLiveF cs idx ss os lo full i alive marks := by
  rw [scanLiveF.eq_def, scanLiveF.eq_def cs idx ss os]
  by_cases inside : i < ss.size
  · have other : i < (ss.setIfInBounds j xs).size := by simpa using inside
    have same : (os.setIfInBounds j ys)[i]! = os[i]! := by
      rw [getElem!_def, getElem!_def, Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt h)]
    rw [dite_eq_left other, dite_eq_left inside, Array.getElem_setIfInBounds_ne inside (Nat.ne_of_lt h), same]
    split
    · rfl
    · exact scan_tail cs idx ss os j xs ys lo full (i+1) _ _ (by omega)
  · have other : ¬ i < (ss.setIfInBounds j xs).size := by simpa using inside
    rw [dite_eq_right other, dite_eq_right inside]
termination_by ss.size - i

@[expose] public section

def row (a : StreettAuxF σ) (step : DFSStep σ Nat) : StreettAuxF σ :=
  { a with
    liveSuccs := a.liveSuccs.setIfInBounds step.pos step.succ
    liveOpts := a.liveOpts.setIfInBounds step.pos step.succOpts }

def materialize (a : StreettAuxF σ) : List (Frame σ Nat) → StreettAuxF σ
  | [] => a
  | f :: rest => row (materialize a rest) f.val

private theorem pop_row [Inhabited σ] (cs : CompiledSpec σ L) (cr : Nat)
    (a : StreettAuxF σ) (step ancestor : DFSStep σ Nat) (earlier : ancestor.pos < step.pos) :
    streettPopF cs cr (row a ancestor) step =
      let result := streettPopF cs cr a step
      (row result.1 ancestor, result.2) := by
  have scan (ss : Array (Array σ)) (os : Array (Array Nat)) :
      scanFrameF cs a.liveIndex (ss.setIfInBounds ancestor.pos ancestor.succ)
        (os.setIfInBounds ancestor.pos ancestor.succOpts) step.pos =
      scanFrameF cs a.liveIndex ss os step.pos :=
    scan_tail cs a.liveIndex ss os _ _ _ _ _ _ _ _ earlier
  simp only [row, streettPopF,
    Array.setIfInBounds_comm ancestor.succ step.succ (Nat.ne_of_lt earlier),
    Array.setIfInBounds_comm ancestor.succOpts step.succOpts (Nat.ne_of_lt earlier),
    scan, shrink_row _ _ earlier, suffix _ _ earlier]
  split
  · rfl
  split
  · split
    · rfl
    split <;> rfl
  split <;> rfl

/-- Recording all ancestors early preserves the entire pop result,
including the exact pending work, witness rows and stopping flag. -/
theorem pop [Inhabited σ] (cs : CompiledSpec σ L) (cr : Nat) (a : StreettAuxF σ)
    (step : DFSStep σ Nat) (rest : List (Frame σ Nat))
    (earlier : ∀ f ∈ rest, f.val.pos < step.pos) :
    streettPopF cs cr (materialize a rest) step =
      let result := streettPopF cs cr a step
      (materialize result.1 rest, result.2) := by
  induction rest with
  | nil => rfl
  | cons f rest ih =>
    rw [materialize, pop_row _ _ _ _ _ (earlier f List.mem_cons_self),
        ih (fun g hg => earlier g (List.mem_cons_of_mem _ hg))]
    rfl

/-- Materializing the closing row itself has no further effect at pop. -/
theorem pop_top [Inhabited σ] (cs : CompiledSpec σ L) (cr : Nat) (a : StreettAuxF σ)
    (f : Frame σ Nat) (rest : List (Frame σ Nat))
    (earlier : ∀ g ∈ rest, g.val.pos < f.val.pos) :
    streettPopF cs cr (materialize a (f :: rest)) f.val =
      let result := streettPopF cs cr a f.val
      (materialize result.1 rest, result.2) := by
  refine Eq.trans ?_ (pop cs cr a f.val rest earlier)
  simp only [materialize, row, streettPopF, Array.setIfInBounds_setIfInBounds]
  split <;> rfl

@[simp] theorem preserved (a : StreettAuxF σ) (stack : List (Frame σ Nat)) :
    let b := materialize a stack
    b.live = a.live ∧ b.liveIndex = a.liveIndex ∧ b.dead = a.dead ∧ b.dstack = a.dstack ∧
    b.liveSuccs.size = a.liveSuccs.size ∧ b.liveOpts.size = a.liveOpts.size := by
  induction stack with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons f rest ih => simpa only [materialize, row, Array.size_setIfInBounds] using ih

theorem update (a : StreettAuxF σ) (stack : List (Frame σ Nat)) (n : Nat)
    (marks : Std.HashSet Nat) (i : Nat) :
    streettUpdateP n (materialize a stack) marks i =
      (materialize (streettUpdateP n a marks i).1 stack, false) := by
  induction stack with
  | nil => simp only [materialize, streettUpdateP]; split <;> rfl
  | cons f rest ih =>
    rw [materialize, materialize]
    have commute (b : StreettAuxF σ) : streettUpdateP n (row b f.val) marks i =
        (row (streettUpdateP n b marks i).1 f.val, false) := by
      simp only [streettUpdateP, row]
      split <;> rfl
    rw [commute, ih]

private theorem append_row {α : Type u} (xs : Array α) (x y : α) (j : Nat)
    (h : j < xs.size) :
    (xs.setIfInBounds j x).push y = (xs.push y).setIfInBounds j x := by
  rw [Array.push_eq_append, Array.push_eq_append, Array.setIfInBounds_append_left h]

/-- A fresh slot is allocated after every materialized ancestor. -/
theorem push (a : StreettAuxF σ) (stack : List (Frame σ Nat)) (q : σ) (marks : Std.HashSet Nat)
    (hs : a.liveSuccs.size = a.live.size) (ho : a.liveOpts.size = a.live.size)
    (bounds : ∀ f ∈ stack, f.val.pos < a.live.size) :
    streettPushF (materialize a stack) q marks =
      (materialize (streettPushF a q marks).1 stack, a.live.size) := by
  induction stack with
  | nil => rfl
  | cons f rest ih =>
    have i := bounds f List.mem_cons_self
    have ⟨_,_,_,_,ss,os⟩ := preserved a rest
    have commute (b : StreettAuxF σ) (x : f.val.pos < b.liveSuccs.size)
        (y : f.val.pos < b.liveOpts.size) :
        streettPushF (row b f.val) q marks =
          (row (streettPushF b q marks).1 f.val, (streettPushF b q marks).2) := by
      simp only [streettPushF, row, append_row _ _ _ _ x, append_row _ _ _ _ y]
    rw [materialize, materialize, commute _ (by omega) (by omega),
        ih (fun g hg => bounds g (List.mem_cons_of_mem _ hg))]

end
end GenericLasso.Interned.Recorded
