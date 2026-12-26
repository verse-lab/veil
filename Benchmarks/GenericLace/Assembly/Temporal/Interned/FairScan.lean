module

public import InternedDriver
public import FairBits
import all Lasso.SCC.StreettPruneFast

/-!
Pack the Streett scan's region and mark masks into one word where they fit.
Scan and pop operations adapted from Lasso/SCC/StreettPruneFast.lean (Apache-2.0).
-/

@[expose] public section

namespace GenericLasso.Interned

open Lasso Lasso.InternNat

namespace FairScan

/-- Intersect the live regions and collect marks from one internal edge.
Check the shift before forming any powers of two. -/
def foldEdge (merge : Mix) (shift ra ms bits : Nat) : Nat × Nat :=
  if shift < 64 ∧ ra < 1 <<< shift ∧ ms < 1 <<< (64 - shift) ∧ bits < 2 ^ 64 then
    let mask := (1 <<< shift) - 1
    let acc := (ms <<< shift) ||| ra
    let packed := (merge (.ofNat acc) (.ofNat bits) (.ofNat mask)).toNat
    (packed &&& mask, packed >>> shift)
  else (ra &&& bits, ms ||| (bits >>> shift))

private theorem mix_nat (acc bits mask : Nat) (ha : acc < 2 ^ 64)
    (hb : bits < 2 ^ 64) (hm : mask < 2 ^ 64) :
    (mix (.ofNat acc) (.ofNat bits) (.ofNat mask)).toNat =
      (acc ||| bits) ^^^ ((acc ^^^ bits) &&& mask) := by
  simp only [mix, UInt64.toNat_xor, UInt64.toNat_or, UInt64.toNat_and,
    UInt64.toNat_ofNat_of_lt' ha, UInt64.toNat_ofNat_of_lt' hb, UInt64.toNat_ofNat_of_lt' hm]

theorem foldEdge_eq (shift ra ms bits : Nat) :
    foldEdge mix shift ra ms bits = (ra &&& bits, ms ||| (bits >>> shift)) := by
  simp only [foldEdge, Nat.one_shiftLeft]
  split
  · rename_i fits
    obtain ⟨hs, hr, hm, hb⟩ := fits
    have low : 2 ^ shift ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hs)
    have high : ms <<< shift < 2 ^ 64 := by
      have h := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos shift)
      rwa [← Nat.shiftLeft_eq, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)] at h
    have ha := Nat.or_lt_two_pow high (Nat.lt_of_lt_of_le hr low)
    have hmask := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos shift) (Nat.zero_lt_succ 0)) low
    rw [mix_nat _ _ _ ha hb hmask]
    -- The low mask turns OR into AND. Above the boundary it leaves OR intact.
    apply Prod.ext
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases h : i < shift
      · simp [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
          h, Nat.not_le.mpr h]
        cases ra.testBit i <;> cases bits.testBit i <;> rfl
      · have ge := Nat.le_of_not_gt h
        have clear := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr
          (Nat.pow_le_pow_right (by decide) ge))
        simp [Nat.testBit_and, h, clear]
    · apply Nat.eq_of_testBit_eq
      intro i
      have ge := Nat.le_add_right shift i
      have clear := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr
        (Nat.pow_le_pow_right (by decide) ge))
      simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, ge, Nat.not_lt_of_ge ge, clear]
  · rfl

variable (merge : Mix)

/-- Process the internal edges of one vertex. If all edges carry the
same option bits, a single internal edge suffices. -/
def edges (liveIndex : Std.HashMap Vertex Nat) (lo shift : Nat)
    (ss : Array Vertex) (os : Array Nat) (uniform : Bool) (k ra ms : Nat) : Nat × Nat :=
  if h : k < ss.size then
    match liveIndex[ss[k]]? with
    | some j =>
      if lo ≤ j then
        let (ra', ms') := foldEdge merge shift ra ms os[k]!
        if uniform then (ra', ms')
        else edges liveIndex lo shift ss os uniform (k + 1) ra' ms'
      else edges liveIndex lo shift ss os uniform (k + 1) ra ms
    | none => edges liveIndex lo shift ss os uniform (k + 1) ra ms
  else (ra, ms)
termination_by ss.size - k

/-- Lasso's private uniformity test, restated for the executable scan. -/
def uniformFrom (os : Array Nat) (n k b : Nat) : Bool :=
  if h : k < n then (os[k]! == b) && uniformFrom os n (k + 1) b else true
termination_by n - k

/-- Stop scanning once no region remains and every mark is present. -/
def live (cs : CompiledSpec Vertex (Std.HashSet Nat)) (liveIndex : Std.HashMap Vertex Nat)
    (lsuccs : Array (Array Vertex)) (lopts : Array (Array Nat)) (lo fullMarks i ra ms : Nat) :
    Nat × Nat :=
  if h : i < lsuccs.size then
    if ra == 0 && ms == fullMarks then (ra, ms)
    else
      let (ra', ms') := edges merge liveIndex lo cs.numOptions lsuccs[i] lopts[i]!
        (uniformFrom lopts[i]! lsuccs[i].size 0 (lopts[i]!)[0]!) 0 ra ms
      live cs liveIndex lsuccs lopts lo fullMarks (i + 1) ra' ms'
  else (ra, ms)
termination_by lsuccs.size - i

def frame (cs : CompiledSpec Vertex (Std.HashSet Nat)) (liveIndex : Std.HashMap Vertex Nat)
    (lsuccs : Array (Array Vertex)) (lopts : Array (Array Nat)) (lo : Nat) : Nat × Nat :=
  live merge cs liveIndex lsuccs lopts lo ((1 <<< cs.numOptMarks) - 1) lo ((1 <<< cs.numOptions) - 1) 0

private theorem uniformFrom_eq (os : Array Nat) (n k b : Nat) :
    uniformFrom os n k b = sameBitsFrom os n k b := by
  induction k using sameBitsFrom.induct n with
  | case1 k h ih => rw [uniformFrom, sameBitsFrom]; simp [h, ih]
  | case2 k h => rw [uniformFrom, sameBitsFrom]; simp [h]

private theorem edges_eq (liveIndex : Std.HashMap Vertex Nat) (lo shift : Nat)
    (ss : Array Vertex) (os : Array Nat) (uniform : Bool) (k ra ms : Nat) :
    edges mix liveIndex lo shift ss os uniform k ra ms =
      scanEdgesF liveIndex lo shift ss os uniform k ra ms := by
  induction k, ra, ms using scanEdgesF.induct liveIndex lo shift ss os uniform <;>
    rw [edges, scanEdgesF] <;> simp [*, foldEdge_eq]
  case case2 =>
    rename_i ih
    simpa [*] using ih

private theorem live_eq (cs : CompiledSpec Vertex (Std.HashSet Nat))
    (liveIndex : Std.HashMap Vertex Nat) (lsuccs : Array (Array Vertex)) (lopts : Array (Array Nat))
    (lo fullMarks i ra ms : Nat) :
    live mix cs liveIndex lsuccs lopts lo fullMarks i ra ms =
      scanLiveF cs liveIndex lsuccs lopts lo fullMarks i ra ms := by
  induction i, ra, ms using scanLiveF.induct cs liveIndex lsuccs lopts lo fullMarks with
  | case1 i ra ms h done =>
    rw [live, scanLiveF]
    simp only [h, dite_true, done, ite_true]
  | case2 i ra ms h next ra' ms' hem ih =>
    rw [live, scanLiveF]
    simp only [h, dite_true, next, edges_eq, uniformFrom_eq, hem, ih]
  | case3 i ra ms h =>
    rw [live, scanLiveF]
    simp [h]

theorem frame_eq : frame mix = scanFrameF (State := Vertex) (L := Std.HashSet Nat) := by
  funext cs idx ss os lo
  exact live_eq cs idx ss os lo _ _ _ _

/-- Lasso's component completion step with the packed fairness scan. -/
def popComponent (cs : CompiledSpec Vertex (Std.HashSet Nat)) (curRegions : Nat)
    (aux : StreettAuxF Vertex) (step : DFSStep Vertex Nat) : StreettAuxF Vertex × Bool :=
  let ⟨live, liveIndex, dead, dstack0, wit, wopts, pending, ls0, lo0, ws⟩ := aux
  let ls := ls0.setIfInBounds step.pos step.succ
  let lo := lo0.setIfInBounds step.pos step.succOpts
  match dstack0.back? with
  | none => (⟨live, liveIndex, dead, dstack0, wit, wopts, pending, ls, lo, ws⟩, false)
  | some (ll, acc) =>
    let dstack := dstack0.pop
    if ll = step.pos then
      if acc != fullAccMask cs.numMarks then
        let (live', liveIndex', dead') := liveFlush live liveIndex dead step.pos
        (⟨live', liveIndex', dead', dstack, wit, wopts, pending,
          ls.shrink step.pos, lo.shrink step.pos, ws⟩, false)
      else
        let (regionAlive, marksSeen) := frame merge cs liveIndex ls lo step.pos
        let blame : Array Nat → Array (Candidate Vertex) := fun liveOpts =>
          liveOpts.foldl (init := pending) fun ps o =>
            let C : Candidate Vertex := ⟨sccSetOf live step.pos, curRegions ||| (1 <<< o)⟩
            if C.states.isEmpty || curRegions.testBit o then ps else ps.push C
        match firstUnsatisfied cs curRegions regionAlive marksSeen with
        | none =>
          let wit' := live.extract step.pos live.size
          let ws' := ls.extract step.pos live.size
          let wopts' := selectedOptions cs curRegions regionAlive marksSeen
          let (live', liveIndex', dead') := liveFlush live liveIndex dead step.pos
          (⟨live', liveIndex', dead', dstack, wit', wopts', pending,
            ls.shrink step.pos, lo.shrink step.pos, ws'⟩, true)
        | some liveOpts =>
          let (live', liveIndex', dead') := liveFlush live liveIndex dead step.pos
          (⟨live', liveIndex', dead', dstack, wit, wopts, blame liveOpts,
            ls.shrink step.pos, lo.shrink step.pos, ws⟩, false)
    else
      match dstack.back? with
      | none => (⟨live, liveIndex, dead, dstack, wit, wopts, pending, ls, lo, ws⟩, false)
      | some (pll, pacc) =>
        let merged := (min pll ll, pacc ||| step.acc ||| acc ||| (1 <<< cs.numMarks))
        (⟨live, liveIndex, dead, dstack.pop.push merged, wit, wopts, pending, ls, lo, ws⟩, false)

theorem popComponent_eq :
    popComponent mix = streettPopF (State := Vertex) (L := Std.HashSet Nat) := by
  funext cs regions aux step
  unfold popComponent streettPopF
  rw [frame_eq]
  rfl

def pop (cs : CompiledSpec Vertex (Std.HashSet Nat)) (regions : Nat)
    {τ : Type} (s : Dfs.Search τ) : Dfs.Search τ × UInt64 :=
  match s.stack with
  | [] => (s, 0)
  | f :: rest =>
    let (aux, found) := popComponent merge cs regions s.aux f.val
    if found then ({ s with aux }, 1) else ({ s with aux, stack := rest }, 0)

theorem pop_eq (cs : CompiledSpec Vertex (Std.HashSet Nat)) (regions : Nat) {τ : Type} :
    @pop mix cs regions τ = @Dfs.pop τ cs regions := by
  funext s
  unfold pop
  rw [popComponent_eq]
  rfl

end FairScan

def fairHandler (merge : Mix) {τ : Type} (cs : CompiledSpec Vertex (Std.HashSet Nat))
    (regions : Nat) (expand : St τ → Vertex → Expansion Vertex × St τ) : Handler (Dfs.Search τ) :=
  fun s request =>
    if request = 0 then Dfs.inspect s
    else if request = 1 then Dfs.readEdge cs regions s
    else if request = 2 then Dfs.update cs regions s
    else if request = 3 then Dfs.push cs regions expand s
    else FairScan.pop merge cs regions s

theorem fairHandler_eq {τ : Type} : @fairHandler mix τ = @Dfs.handler τ := by
  funext cs regions expand s request
  unfold fairHandler Dfs.handler
  rw [FairScan.pop_eq]

/-- Use the supplied word operation on each internal edge whose masks fit. -/
def fairDfsWith (loop : Loop) (merge : Mix) {τ : Type}
    (cs : CompiledSpec Vertex (Std.HashSet Nat)) (regions : Nat)
    (expand : St τ → Vertex → Expansion Vertex × St τ)
    (m : St τ) (aux : StreettAuxF Vertex) (stack : List (Frame Vertex Nat)) :
    Option (Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ) :=
  (loop (fairHandler merge cs regions expand) ⟨m, aux, stack, .none⟩ 0).map Dfs.finish

/-- Replacing the scan preserves the full DFS result for any request loop. -/
theorem fairDfsWith_eq (loop : Loop) {τ : Type} :
    @fairDfsWith loop mix τ = @dfsWith loop τ := by
  funext cs regions expand m aux stack
  unfold fairDfsWith dfsWith
  rw [fairHandler_eq]

end GenericLasso.Interned
