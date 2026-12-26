module

public import ScanFrame
public import Select
public import Lasso.InternNat.Check
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP

/-!
The full-acceptance case of POP. The scan sees the closing frame's own row.
The selector consumes the two scan registers, and the continuation interprets
its two return words before flushing the component.
-/

namespace GenericLasso.Interned.Close
open GenericLace.Native Lasso

variable {State : Type u} {L : Type w} [BEq State] [Hashable State]

@[expose] public section

def edges (aux : StreettAuxF State) (step : DFSStep State Nat) : List Scan.Edge :=
  Scan.records aux.liveIndex (aux.liveSuccs.setIfInBounds step.pos step.succ)
    (aux.liveOpts.setIfInBounds step.pos step.succOpts) step.pos

def scan (cs : CompiledSpec State L) (aux : StreettAuxF State)
    (step : DFSStep State Nat) : W × W :=
  let r := Scan.fold (step.pos + 1) (edges aux step) ((1 <<< cs.numOptions) - 1) 0
  (.ofNat 64 r.1, .ofNat 64 r.2)

/-- The witness preserves the closed slice and its successor rows. A failed
conjunct contributes one candidate per returned option in increasing order. -/
def resume [Inhabited State] (committed : Nat) (aux : StreettAuxF State)
    (step : DFSStep State Nat) (mask status : W) : StreettAuxF State × Bool :=
  let rows := aux.liveSuccs.setIfInBounds step.pos step.succ
  let opts := aux.liveOpts.setIfInBounds step.pos step.succOpts
  let (live, index, dead) := liveFlush aux.live aux.liveIndex aux.dead step.pos
  let next := { aux with
    live := live, liveIndex := index, dead, dstack := aux.dstack.pop,
    liveSuccs := rows.shrink step.pos, liveOpts := opts.shrink step.pos }
  if status = 0 then
    ({ next with
      witness := aux.live.extract step.pos aux.live.size
      witnessOpts := Select.decode mask
      witnessSuccs := rows.extract step.pos aux.live.size }, true)
  else
    let states := sccSetOf aux.live step.pos
    let pending := (Select.decode mask).foldl (init := aux.pending) fun ps o =>
      if states.isEmpty || committed.testBit o then ps
      else ps.push ⟨states, committed ||| (1 <<< o)⟩
    ({ next with pending }, false)

def run [Inhabited State] (cs : CompiledSpec State L) (committed : Nat)
    (aux : StreettAuxF State) (step : DFSStep State Nat) : StreettAuxF State × Bool :=
  let (alive, raw) := scan cs aux step
  let r := Select.run (Select.options cs 0) (Select.groups cs 0) (.ofNat 64 committed)
    alive (raw >>> cs.numOptions)
  resume committed aux step r.1 (.ofNat 64 r.2)

end

private theorem fits {es : List Scan.Edge} {lower a b : Nat}
    (small : ∀ e ∈ es, e.bits < 2^64) (ha : a < 2^64) (hb : b < 2^64) :
    (Scan.fold lower es a b).1 < 2^64 ∧ (Scan.fold lower es a b).2 < 2^64 := by
  induction es generalizing a b with
  | nil => exact ⟨ha, hb⟩
  | cons e es ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp small
    rw [Scan.fold]
    split
    · exact ih rest ha hb
    · exact ih rest (Nat.lt_of_le_of_lt Nat.and_le_left ha) (Nat.or_lt_two_pow hb h)

public theorem scan_eq (cs : CompiledSpec State L) (aux : StreettAuxF State)
    (step : DFSStep State Nat) (fit : cs.numOptions + cs.numOptMarks ≤ 64)
    (bits : ∀ e ∈ edges aux step, e.bits < 2 ^ (cs.numOptions + cs.numOptMarks)) :
    ((scan cs aux step).1.toNat, (scan cs aux step).2.toNat >>> cs.numOptions) =
      scanFrameF cs aux.liveIndex (aux.liveSuccs.setIfInBounds step.pos step.succ)
        (aux.liveOpts.setIfInBounds step.pos step.succOpts) step.pos := by
  have ha : (1 <<< cs.numOptions) - 1 < 2^64 := by
    rw [Nat.one_shiftLeft]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : cs.numOptions ≤ 64)
    omega
  have ⟨h1, h2⟩ := fits (lower := step.pos+1) (es := edges aux step)
    (fun e he => Nat.lt_of_lt_of_le (bits e he) (Nat.pow_le_pow_right (by decide) fit))
    ha (by decide : 0 < 2^64)
  simp only [scan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  exact Scan.fold_eq_scanFrameF cs _ _ _ _ bits

variable [Inhabited State]

/-- Compose the two postconditions directly. No assumption about how the
returned registers were computed is required. -/
public theorem resume_eq_streettPopF (cs : CompiledSpec State L) (committed : Nat)
    (aux : StreettAuxF State) (step : DFSStep State Nat) (alive raw mask status : W)
    (top : aux.dstack.back? = some (step.pos, fullAccMask cs.numMarks))
    (scanned : (alive.toNat, raw.toNat >>> cs.numOptions) =
      scanFrameF cs aux.liveIndex (aux.liveSuccs.setIfInBounds step.pos step.succ)
        (aux.liveOpts.setIfInBounds step.pos step.succOpts) step.pos)
    (selected :
      let marks := raw.toNat >>> cs.numOptions
      if status = 0 then
        firstUnsatisfied cs committed alive.toNat marks = none ∧
        selectedOptions cs committed alive.toNat marks = Select.decode mask
      else firstUnsatisfied cs committed alive.toNat marks = some (Select.decode mask)) :
    resume committed aux step mask status = streettPopF cs committed aux step := by
  simp only [streettPopF, top, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true,
    ← scanned, resume]
  by_cases found : status = 0
  · rw [ite_eq_left found] at selected ⊢
    rw [selected.1, selected.2]
  · rw [ite_eq_right found] at selected ⊢
    rw [selected]

/-- The scan and selection word operations followed by the live-stack flush
give Lasso's complete updated auxiliary state and found flag. -/
public theorem run_eq_streettPopF (cs : CompiledSpec State L) (committed : Nat)
    (aux : StreettAuxF State) (step : DFSStep State Nat)
    (hw : cs.WF) (fit : cs.numOptions + cs.numOptMarks ≤ 64)
    (groups : cs.conjunctStart.size - 1 < 2^64)
    (top : aux.dstack.back? = some (step.pos, fullAccMask cs.numMarks))
    (bits : ∀ e ∈ edges aux step, e.bits < 2 ^ (cs.numOptions + cs.numOptMarks)) :
    run cs committed aux step = streettPopF cs committed aux step := by
  unfold run
  apply resume_eq_streettPopF cs committed aux step _ _ _ _ top (scan_eq cs aux step fit bits)
  have h := (Select.correct hw (by omega) (by omega) groups committed
    (scan cs aux step).1.toNat ((scan cs aux step).2.toNat >>> cs.numOptions)).words
  simpa only [← BitVec.toNat_ushiftRight, BitVec.ofNat_toNat, BitVec.setWidth_eq, scan] using h

section Driver
open Lasso.InternNat

/-- At the last successor this is the actual interned DFS continuation.
The success branch includes the exact stem and model state. -/
public theorem dfs_close [LawfulBEq State] [LawfulHashable State]
    (cs : CompiledSpec State L) (committed : Nat)
    (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
    {μ : Type x} (expand : μ → State → Expansion State × μ) (m : μ)
    (aux : StreettAuxF State) (step : DFSStep State Nat)
    (hs : step.succMarks.size = step.succ.size) (rest : List (Frame State Nat))
    (done : ¬step.idx < step.succ.size)
    (hw : cs.WF) (fit : cs.numOptions + cs.numOptMarks ≤ 64)
    (groups : cs.conjunctStart.size - 1 < 2^64)
    (top : aux.dstack.back? = some (step.pos, fullAccMask cs.numMarks))
    (bits : ∀ e ∈ edges aux step, e.bits < 2 ^ (cs.numOptions + cs.numOptMarks)) :
    dfsGoM (streettOpsP cs committed) succs edgeMarks expand m aux (⟨step, hs⟩ :: rest) =
      let (next, found) := run cs committed aux step
      if found then some (some (step.state, (step.state :: rest.map (·.1.state)).reverse), next, m)
      else dfsGoM (streettOpsP cs committed) succs edgeMarks expand m next rest := by
  rw [dfsGoM.eq_def, run_eq_streettPopF cs committed aux step hw fit groups top bits]
  simp only [done, dite_false]
  simp only [streettOpsP]
  cases h : streettPopF cs committed aux step with
  | mk next found => cases found <;> rfl

end Driver

section Bounds

omit [Inhabited State] in
private theorem row_bound {ss : Array State} {opts : Array Nat} {n : Nat}
    (idx : Std.HashMap State Nat) (k : Nat) (h : ∀ x ∈ opts, x < 2^n) :
    ∀ e ∈ Scan.row idx ss opts k, e.bits < 2^n := by
  induction k using Scan.row.induct ss with
  | case1 k hk ih =>
    rw [Scan.row, dite_eq_left hk, List.forall_mem_cons]
    refine ⟨?_, ih⟩
    by_cases small : k < opts.size
    · simpa only [getElem?_pos opts k small, Option.getD_some] using h opts[k] (Array.getElem_mem small)
    · simpa only [getElem?_neg opts k small, Option.getD_none] using
        Nat.pow_pos (n := n) (by decide : 0 < 2)
  | case2 k hk => simp [Scan.row, hk]

omit [Inhabited State] in
private theorem records_bound {ss : Array (Array State)} {opts : Array (Array Nat)} {n : Nat}
    (idx : Std.HashMap State Nat) (lo : Nat)
    (h : ∀ i, lo ≤ i → i < ss.size → ∀ x ∈ opts[i]?.getD #[], x < 2^n) :
    ∀ e ∈ Scan.records idx ss opts lo, e.bits < 2^n := by
  induction lo using Scan.records.induct ss with
  | case1 i hi ih =>
    rw [Scan.records, dite_eq_left hi, List.forall_mem_append]
    exact ⟨row_bound _ _ (h i (Nat.le_refl _) hi),
      ih (fun j hj => h j (Nat.le_of_succ_le hj))⟩
  | case2 i hi => simp [Scan.records, hi]

/-- A retained row was filled from one expansion. The closing frame supplies
its own row, and every higher row has already been popped. -/
public theorem bits_of_inv {cs : CompiledSpec State L}
    {aux : StreettAuxF State} {step : DFSStep State Nat} {rest : List (DFSStep State Nat)}
    {succs : State → Array State}
    {expand : State → Array State × Array (Std.HashSet Nat) × Array Nat}
    (inv : InvF succs expand (step :: rest) aux)
    (bound : ∀ q, ∀ b ∈ (expand q).2.2, b < 2 ^ (cs.numOptions + cs.numOptMarks)) :
    ∀ e ∈ edges aux step, e.bits < 2 ^ (cs.numOptions + cs.numOptMarks) := by
  unfold edges
  apply records_bound
  intro i hlow hi
  rw [Array.size_setIfInBounds, inv.size1] at hi
  have hopt : i < aux.liveOpts.size := by rwa [inv.size2]
  rw [getElem?_pos _ i (by rwa [Array.size_setIfInBounds]), Option.getD_some]
  rcases Nat.eq_or_lt_of_le hlow with rfl | lt
  · rw [Array.getElem_setIfInBounds_self, (inv.frames _ (List.mem_cons_self ..)).2.2.2]
    exact bound _
  · rw [Array.getElem_setIfInBounds_ne hopt (Nat.ne_of_lt lt), ← getElem!_pos aux.liveOpts i hopt]
    rcases inv.retained i hi with ⟨st, hs, he⟩ | ⟨_, he⟩ | orphan
    · rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · have := (List.pairwise_cons.mp inv.sorted).1 st hs
        omega
    · rw [he]; exact bound _
    · have := orphan step (List.mem_cons_self ..)
      omega

omit [Inhabited State] [Hashable State] in
private theorem edge_bound {cs : CompiledSpec State L} (hw : cs.WF) (e : State × State) :
    cs.edgeBits e < 2 ^ (cs.numOptions + cs.numOptMarks) := by
  by_contra h
  obtain ⟨i, hi, he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_gt h)
  have no := cs.edgeBits_testBit_ge_false hw e (b := i - cs.numOptions) (by omega)
  rw [show cs.numOptions + (i - cs.numOptions) = i by omega, he] at no
  contradiction

/-- With the standard expansion format, the bit bound follows from Lasso's
invariant. This also transfers its invariant and the verdict of the original
callback-based POP to the word implementation. -/
public theorem projected [LawfulBEq State] [LawfulHashable State]
    (cs : CompiledSpec State L) (committed : Nat)
    {aux : StreettAuxF State} {step : DFSStep State Nat} {rest : List (DFSStep State Nat)}
    {succs : State → Array State}
    {expand : State → Array State × Array (Std.HashSet Nat) × Array Nat}
    (hw : cs.WF) (fit : cs.numOptions + cs.numOptMarks ≤ 64)
    (groups : cs.conjunctStart.size - 1 < 2^64)
    (top : aux.dstack.back? = some (step.pos, fullAccMask cs.numMarks))
    (inv : InvF succs expand (step :: rest) aux)
    (packed : ∀ q, (expand q).2.2 =
      if cs.numOptions = 0 then #[] else (succs q).map fun t => cs.edgeBits (q, t)) :
    let r := run cs committed aux step
    (r.1.proj, r.2) = streettPop cs committed succs aux.proj step ∧
      InvF succs expand rest r.1 := by
  have bound : ∀ q, ∀ b ∈ (expand q).2.2, b < 2 ^ (cs.numOptions + cs.numOptMarks) := by
    intro q b hb
    rw [packed] at hb
    split at hb
    · simp at hb
    · obtain ⟨t, _, rfl⟩ := Array.mem_map.mp hb
      exact edge_bound hw _
  rw [run_eq_streettPopF cs committed aux step hw fit groups top (bits_of_inv inv bound)]
  obtain ⟨verdict, same, next⟩ := streettPopF_spec cs hw committed
    (fun no q => by rw [packed, ite_eq_right no]) inv
  exact ⟨Prod.ext same verdict, next⟩

end Bounds

end GenericLasso.Interned.Close
