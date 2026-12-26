module

public import CodeArm64
public import Explore
import Kraken.Tactics
import Kraken.AArch64.Parser
import Kraken.AArch64.Sep

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser Kraken.AArch64.Stack Kraken.AArch64.AAPCS64
open Std.ExtHashMap

public section

namespace GenericLace.Native.Arm64

variable (provider : Program) [WellFormedLayout (prog provider)] (orig : MachineData)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem init_loop {s f h b p n m} (hs : (driver provider orig).entry f h b p n m s) :
    Eventually (driver provider orig).step
      ((driver provider orig).seed ⟨f, h, b, h, 2⟩ p n m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hf, hh, hb, hp, hn⟩
  dsimp only at hpc hm hf hh hb hp hn
  subst pc m
  dsimp only [driver]
  sym => kstep 4; tactic =>
  refine .done _ ⟨rfl, rfl, fr, ⟨hf, hh, hb, ?_, ?_⟩, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hh, hp, hn]

private theorem seedDone {s v p m} (hs : (driver provider orig).seed v p 0 m s) :
    Eventually (driver provider orig).step ((driver provider orig).loop v m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hr, _, hn⟩
  dsimp only at hpc hm hn
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_left (show (a == 0) = true by simp (config := { zetaDelta := true }) [hn])]
  exact .done _ ⟨rfl, rfl, fr, hr⟩

/-- After reading an initial key and its marker, before `cbnz x8, lace_advance`. -/
private def seedTested (v : V) (p n k value : W) (m : Mem 64) (s : MachineState) : Prop :=
  s.pc = (prog provider).toExecutable.addrOf 9 ∧
  s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
  s.data.regs.X5.toBitVec = p ∧ s.data.regs.X6.toBitVec = n ∧
  s.data.regs.X7.toBitVec = k ∧ s.data.regs.X8.toBitVec = value

private theorem seedRead {s v p n k m value} (hs : (driver provider orig).seed v p n m s)
    (h : n ≠ 0) (hkey : Cell p k m) (hcell : Cell (v.base + k) value m) :
    Eventually (driver provider orig).step (seedTested provider orig v p n k value m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hr, hp, hn⟩
  have hb := hr.2.2.1
  dsimp only at hpc hm hp hn hb
  subst pc m
  rcases hkey with ⟨_, hkey⟩
  rcases hcell with ⟨_, hcell⟩
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [hn]; exact h)]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [hp]
      exact hkey
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [hb, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
      exact hcell
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hp, hn, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

private theorem seedDuplicate {s v p n k m value} (hs : (driver provider orig).seed v p n m s)
    (h : n ≠ 0) (hkey : Cell p k m) (hcell : Cell (v.base + k) value m) (hne : value ≠ 0) :
    Eventually (driver provider orig).step
      ((driver provider orig).seed v (p + 8) (n - 1) m) s := by
  refine eventually_trans _ _ _ _ (seedRead provider orig hs h hkey hcell) ?_
  rintro ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hp, hn, _, hv⟩
  dsimp only at hpc hm hp hn hv
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_left (show (a != 0) = true by simp (config := { zetaDelta := true }) [hv]; exact hne)]
  sym => kstep 3; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hp, hn]

private theorem seedFresh {s v p n k m} (hs : (driver provider orig).seed v p n m s)
    (h : n ≠ 0) (hkey : Cell p k m) (hcell : Cell (v.base + k) 0 m)
    (hslot : Cell (v.head - 8) 0 (mark m v.base k n)) :
    Eventually (driver provider orig).step
      ((driver provider orig).seed v.prepend (p + 8) (n - 1)
        (write (mark m v.base k n) (v.head - 8) k)) s := by
  refine eventually_trans _ _ _ _ (seedRead provider orig hs h hkey hcell) ?_
  rintro ⟨t, pc⟩ ⟨hpc, hm, fr, ⟨hf, hh, hb, ht, hc⟩, hp, hn, hk, hv⟩
  dsimp only at hpc hm hp hn hv hk hb hh hc
  subst pc m
  rcases hcell with ⟨_, hcell⟩
  rcases hslot with ⟨_, hslot⟩
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a != 0) = true by simp (config := { zetaDelta := true }) [hv])]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [hb, hk]
      exact hcell
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [hh, hb, hk, hn]
      exact hslot
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, ?_, fr, ⟨hf, ?_, hb, ht, ?_⟩, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hh, hb, hk, hp, hn, hc, V.prepend]

private theorem exhausted {s v m} (hs : (driver provider orig).loop v m s) (h : v.fuel = 0) :
    Eventually (driver provider orig).step ((driver provider orig).exit 0 0 m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hf, hh, hb, ht, hc⟩
  dsimp only at hpc hm hf
  subst pc m
  have hz := hf.trans h
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_left (show (a == 0) = true by simp (config := { zetaDelta := true }) [hz])]
  sym => kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl, fr, hz, rfl⟩

private theorem empty {s v m} (hs : (driver provider orig).loop v m s)
    (h : v.fuel ≠ 0) (e : v.head = v.tail) :
    Eventually (driver provider orig).step ((driver provider orig).exit v.count 0 m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hf, hh, hb, ht, hc⟩
  dsimp only at hpc hm hf hh ht hc
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [hf]; exact h)]
  sym => kstep 2; tactic =>
  rename_i b
  rw [ite_eq_left (show (b == 0) = true by simp (config := { zetaDelta := true }) [hh, ht, e])]
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, ?_, rfl⟩
  simp (config := { zetaDelta := true }) [hc]

private theorem pop {s v m k} (hs : (driver provider orig).loop v m s)
    (h : v.fuel ≠ 0) (e : v.head ≠ v.tail) (hcell : Cell v.head k m) :
    Eventually (driver provider orig).step ((driver provider orig).ask v.pop k 0 m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hf, hh, hb, ht, hc⟩
  dsimp only at hpc hm hf hh ht hc
  subst pc m
  rcases hcell with ⟨_, hcell⟩
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [hf]; exact h)]
  sym => kstep 2; tactic =>
  rename_i b
  rw [ite_eq_right (show ¬(b == 0) = true by simp (config := { zetaDelta := true }) [hh, ht]; exact e)]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [hh]
      exact hcell
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, fr, ⟨?_, ?_, hb, ht, hc⟩, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hh, hf, V.pop, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

private theorem finish {s v k i m} (hs : (driver provider orig).accept v k i 0 m s) :
    Eventually (driver provider orig).step ((driver provider orig).loop v m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, regs, _, _, hx⟩
  dsimp only at hpc hm hx
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_left (show (a == 0) = true by simp (config := { zetaDelta := true }) [hx])]
  exact .done _ ⟨rfl, rfl, fr, regs⟩

private theorem fail {s v k i m} (hs : (driver provider orig).accept v k i 1 m s) :
    Eventually (driver provider orig).step ((driver provider orig).exit 1 k m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, regs, hk, _, hx⟩
  dsimp only at hpc hm hk hx
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [hx])]
  sym => kstep 2; tactic =>
  rename_i b
  rw [ite_eq_left (show (b == 0) = true by simp (config := { zetaDelta := true }) [hx])]
  sym => kstep 3; tactic =>
  refine .done _ ⟨rfl, rfl, fr, rfl, ?_⟩
  simp (config := { zetaDelta := true }) [hk]

/-- After loading the marker, before branching on it at `cbnz x8, lace_skip`. -/
private def tested (v : V) (k i x value : W) (m : Mem 64) (s : MachineState) : Prop :=
  s.pc = (prog provider).toExecutable.addrOf 38 ∧
  s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
  s.data.regs.X5.toBitVec = k ∧ s.data.regs.X6.toBitVec = i ∧
  s.data.regs.X7.toBitVec = x ∧ s.data.regs.X8.toBitVec = value

private theorem readFlag {s v k i x m value} (hs : (driver provider orig).accept v k i x m s)
    (hz : x ≠ 0) (ho : x ≠ 1) (hcell : Cell (v.base + x) value m) :
    Eventually (driver provider orig).step (tested provider orig v k i x value m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hr, hk, hi, hx⟩
  have hb := hr.2.2.1
  dsimp only at hpc hm hx hb
  subst pc m
  rcases hcell with ⟨_, hcell⟩
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [hx]; exact hz)]
  sym => kstep 2; tactic =>
  rename_i b
  rw [ite_eq_right (show ¬(b == 0) = true by simp (config := { zetaDelta := true }) [hx]; exact ho)]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [hb, hx]
      exact hcell
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, hx, ?_⟩
  simp (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

private theorem duplicate {s v k i x m value} (hs : (driver provider orig).accept v k i x m s)
    (hz : x ≠ 0) (ho : x ≠ 1) (hcell : Cell (v.base + x) value m) (hne : value ≠ 0) :
    Eventually (driver provider orig).step ((driver provider orig).ask v k (i + 1) m) s := by
  refine eventually_trans _ _ _ _ (readFlag provider orig hs hz ho hcell) ?_
  rintro ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi, _, hv⟩
  dsimp only at hpc hm hi hv
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_left (show (a != 0) = true by simp (config := { zetaDelta := true }) [hv]; exact hne)]
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, ?_⟩
  simp (config := { zetaDelta := true }) [hi]

private theorem fresh {s v k i x m} (hs : (driver provider orig).accept v k i x m s)
    (hz : x ≠ 0) (ho : x ≠ 1) (hcell : Cell (v.base + x) 0 m)
    (hslot : Cell v.tail 0 (mark m v.base x (stepWord k i))) :
    Eventually (driver provider orig).step
      ((driver provider orig).ask v.push k (i + 1) (write (mark m v.base x (stepWord k i)) v.tail x)) s := by
  refine eventually_trans _ _ _ _ (readFlag provider orig hs hz ho hcell) ?_
  rintro ⟨t, pc⟩ ⟨hpc, hm, fr, hf', hk, hi, hx, hv⟩
  rcases hf' with ⟨hf, hh, hb, ht, hc⟩
  dsimp only at hpc hm hk hi hv hx hb ht hc
  subst pc m
  rcases hcell with ⟨_, hcell⟩
  rcases hslot with ⟨_, hslot⟩
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a != 0) = true by simp (config := { zetaDelta := true }) [hv])]
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [hb, hx]
      exact hcell
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) [ht, hb, hx, hk, hi]
      simp [stepWord, BitVec.add_comm (k <<< 24)] at hslot
      exact hslot
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, ?_, fr, ⟨hf, hh, hb, ?_, ?_⟩, hk, ?_⟩
  all_goals simp (config := { zetaDelta := true })
    [ht, hb, hx, hk, hi, hc, V.push, stepWord, BitVec.add_comm (k <<< 24)]

/-- All driver paths hold independently of the instructions after `lace_next`. -/
theorem blocks : Blocks (driver provider orig) where
  init := init_loop provider orig
  seedDone := seedDone provider orig
  seedDuplicate := seedDuplicate provider orig
  seedFresh := seedFresh provider orig
  exhausted := exhausted provider orig
  empty := empty provider orig
  pop := pop provider orig
  finish := finish provider orig
  fail := fail provider orig
  duplicate := duplicate provider orig
  fresh := fresh provider orig

/-- The two return registers and all first-discovery words match the
logged FIFO search. The caller also recovers its disjoint frame. -/
@[expose] def Checks (keys : List W) (rows : Rows) : Prop :=
  ∀ (roots : List W), roots ⊆ keys → roots.length < 2^24 →
    ∀ (fuel head base ptr : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec (prog provider) "lace" ra
      (Inputs keys roots fuel head base ptr R ra)
      (fun t u => let out := logged rows fuel.toNat roots
        ∃ (h : W) (n : Nat) (q : List W),
          AAPCS64.Ret 0 (arena base h n keys out.marks q (wordsAt ptr roots ⋆ R)) ra t u ∧
          RetU64 u (BitVec.ofNat 64 out.code) ∧ u.regs.X1.toBitVec = out.bad) (by exact .head _)

/-- The provider owns a disjoint region described by the same invariant
before and after the call. It may depend on the entry stack pointer. -/
@[expose] def ChecksWithPrivate (keys : List W) (rows : Rows) (I : MachineData → Mem 64 → Prop) : Prop :=
  ∀ (roots : List W), roots ⊆ keys → roots.length < 2^24 →
    ∀ (fuel head base ptr : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec (prog provider) "lace" ra
      (fun t => Inputs keys roots fuel head base ptr (I t ⋆ R) ra t)
      (fun t u => let out := logged rows fuel.toNat roots
        ∃ (h : W) (n : Nat) (q : List W),
          AAPCS64.Ret 0 (arena base h n keys out.marks q (wordsAt ptr roots ⋆ (I t ⋆ R))) ra t u ∧
          RetU64 u (BitVec.ofNat 64 out.code) ∧ u.regs.X1.toBitVec = out.bad) (by exact .head _)

/-- Execute the final `ret` using the saved link register. -/
theorem checks_of_runs_with_private {keys : List W} {rows : Rows}
    {I : MachineData → Mem 64 → Prop}
    (run : ∀ t, RunsWithPrivate (driver provider t) keys rows (I t)) :
    ChecksWithPrivate provider keys rows I := by
  intro roots hk small fuel head base ptr R ra
  erw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, hf, hh, hb, hp, hn⟩
  simp only [Owned.zero, emp_sep] at hmem
  have hframe : frame t t := by simp [frame, SavedRegs]
  refine eventually_trans _ _ _ _ (run t roots hk small fuel head base ptr R t.dmem
    ⟨t, (prog provider).toExecutable.addrOf 0⟩ ⟨rfl, rfl, hframe, hf, hh, hb, hp, hn⟩ hmem) ?_
  rintro ⟨u, pc⟩ ⟨m, h, n, q, ⟨hpc, hm, ⟨hsp, h30, hregs⟩, hv, hbad⟩, ha⟩
  dsimp only at hpc hm hsp h30 hregs hv hbad
  subst pc m
  sym => kstep 1; tactic =>
  refine .done _ ⟨?_, h, n, q, ⟨?_, hregs, ?_⟩, hv, hbad⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, h30, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · exact congrArg UInt64.toBitVec hsp
  · simp only [Owned.zero, emp_sep]
    exact ha

theorem checks_with_private {keys : List W} {rows : Rows} {I : MachineData → Mem 64 → Prop}
    (valid : Valid keys rows) (model : ∀ t, ProviderWithPrivate (driver provider t) keys rows (I t)) :
    ChecksWithPrivate provider keys rows I :=
  checks_of_runs_with_private provider (I := I) fun t =>
    (blocks provider t).runsWithPrivate valid (model t)

theorem checks_of_runs {keys : List W} {rows : Rows}
    (run : ∀ t, Runs (driver provider t) keys rows) : Checks provider keys rows := by
  have h : ∀ t, RunsWithPrivate (driver provider t) keys rows emp := by
    simpa only [RunsWithPrivate, Runs, emp_sep] using run
  simpa only [ChecksWithPrivate, Checks, emp_sep] using
    checks_of_runs_with_private provider (I := fun _ => emp) h

theorem checks {keys : List W} {rows : Rows} (valid : Valid keys rows)
    (model : ∀ t, Provider (driver provider t) keys rows) : Checks provider keys rows :=
  checks_of_runs provider fun t => (blocks provider t).runs valid (model t)

end GenericLace.Native.Arm64

#print axioms GenericLace.Native.Arm64.blocks
#print axioms GenericLace.Native.Arm64.checks
