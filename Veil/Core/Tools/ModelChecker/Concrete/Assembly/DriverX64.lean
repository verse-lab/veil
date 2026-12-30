module

public import CodeX64
public import Explore
import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

public section

namespace GenericLace.Native.X64

variable (provider : Program) [WellFormedLayout (prog provider)] (orig : MachineData)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem init : ∀ {s f h b p n m}, (driver provider orig).entry f h b p n m s →
    Eventually (step1 (prog provider).toExecutable)
      ((driver provider orig).seed ⟨f, h, b, h, 2⟩ p n m) s := by
  rintro ⟨t, pc⟩ f h b p n m ⟨hpc, hm, fr, hf, hh, hb, hp, hn⟩
  dsimp only at hpc hm hf hh hb hp hn
  subst pc m
  sym => kstep 4; tactic =>
  refine .done _ ⟨rfl, rfl, fr, ⟨hf, hh, hb, ?_, rfl⟩, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hh, hp, hn]

private theorem seedDone : ∀ {s v p m}, (driver provider orig).seed v p 0 m s →
    Eventually (step1 (prog provider).toExecutable) ((driver provider orig).loop v m) s := by
  rintro ⟨t, pc⟩ v p m ⟨hpc, hm, fr, regs, hp, hn⟩
  dsimp only at hpc hm hn
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = true by grind, ite_true]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, rfl, fr, regs⟩

private theorem seedDuplicate : ∀ {s v p n k m y}, (driver provider orig).seed v p n m s →
    n ≠ 0 → Cell p k m → Cell (v.base + k) y m → y ≠ 0 →
    Eventually (step1 (prog provider).toExecutable)
      ((driver provider orig).seed v (p+8) (n-1) m) s := by
  rintro ⟨t, pc⟩ v p n k m y ⟨hpc, hm, fr, ⟨hf, hh, hb, ht, hc⟩, hp, hn⟩ nz ⟨_, src⟩ ⟨_, mem⟩ hy
  dsimp only at hpc hm hf hh hb ht hc hp hn
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hp]; exact src
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hb, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact hy, Bool.not_false, ite_true]
  sym => kstep 3; tactic =>
  refine .done _ ⟨rfl, rfl, fr, ⟨hf, hh, hb, ht, hc⟩, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hp, hn, BitVec.add_comm]

/-- Normal form of the effective address for the store after subtracting
eight bytes from the head register. -/
private theorem head_sub (x : W) :
    BitVec.ofNat 64 ((18446744073709551608 + x.toNat) % 18446744073709551616) = x - 8#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem seedFresh : ∀ {s v p n k m}, (driver provider orig).seed v p n m s →
    n ≠ 0 → Cell p k m → Cell (v.base + k) 0 m → Cell (v.head - 8) 0 (mark m v.base k n) →
    Eventually (step1 (prog provider).toExecutable)
      ((driver provider orig).seed v.prepend (p+8) (n-1)
        (write (mark m v.base k n) (v.head - 8) k)) s := by
  rintro ⟨t, pc⟩ v p n k m ⟨hpc, hm, fr, ⟨hf, hh, hb, ht, hc⟩, hp, hn⟩ nz ⟨_, src⟩ ⟨_, mem⟩ ⟨_, slot⟩
  dsimp only at hpc hm hf hh hb ht hc hp hn
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hp]; exact src
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hb, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = true by rfl, Bool.not_true, Bool.false_eq_true, ite_false]
  sym =>
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hb, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hh, hb, hn, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    rw [head_sub]
    exact slot
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, ?_, fr, ⟨hf, ?_, hb, ht, ?_⟩, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [V.prepend, hh, hb, hc, hp, hn,
    BitVec.add_comm, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  rw [head_sub]

private theorem exhausted : ∀ {s v m}, (driver provider orig).loop v m s → v.fuel = 0 →
    Eventually (step1 (prog provider).toExecutable) ((driver provider orig).exit 0 0 m) s := by
  rintro ⟨t, pc⟩ v m ⟨hpc, hm, fr, hf, hh, hb, ht, hc⟩ hz
  dsimp only at hpc hm hf hh hb ht hc
  subst pc m
  sym => kstep 3; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = true by grind, ite_true]
  sym => kstep 1; tactic =>
  exact .done _ ⟨rfl, rfl, fr, rfl, by simp (config := { zetaDelta := true })⟩

private theorem empty : ∀ {s v m}, (driver provider orig).loop v m s → v.fuel ≠ 0 → v.head = v.tail →
    Eventually (step1 (prog provider).toExecutable) ((driver provider orig).exit v.count 0 m) s := by
  rintro ⟨t, pc⟩ v m ⟨hpc, hm, fr, hf, hh, hb, ht, hc⟩ hz he
  dsimp only at hpc hm hf hh hb ht hc
  subst pc m
  sym => kstep 3; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym => kstep 3; tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = true by grind, ite_true]
  sym => kstep 1; tactic =>
  refine .done _ ⟨rfl, rfl, fr, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hc]

private theorem pop : ∀ {s v m k}, (driver provider orig).loop v m s → v.fuel ≠ 0 → v.head ≠ v.tail →
    Cell v.head k m → Eventually (step1 (prog provider).toExecutable)
      ((driver provider orig).ask v.pop k 0 m) s := by
  rintro ⟨t, pc⟩ v m k ⟨hpc, hm, fr, hf, hh, hb, ht, hc⟩ hz ne ⟨_, mem⟩
  dsimp only at hpc hm hf hh hb ht hc
  subst pc m
  sym => kstep 3; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym => kstep 3; tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hh]; exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, fr, ⟨?_, ?_, hb, ht, hc⟩, ?_, rfl⟩
  all_goals simp (config := { zetaDelta := true }) [V.pop, hf, hh, BitVec.add_comm,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

private theorem finish : ∀ {s v k i m}, (driver provider orig).accept v k i 0 m s →
    Eventually (step1 (prog provider).toExecutable) ((driver provider orig).loop v m) s := by
  rintro ⟨t, pc⟩ v k i m ⟨hpc, hm, fr, regs, hk, hi, hx⟩
  dsimp only at hpc hm hx
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = true by grind, ite_true]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, rfl, fr, regs⟩

private theorem fail : ∀ {s v k i m}, (driver provider orig).accept v k i 1 m s →
    Eventually (step1 (prog provider).toExecutable) ((driver provider orig).exit 1 k m) s := by
  rintro ⟨t, pc⟩ v k i m ⟨hpc, hm, fr, regs, hk, hi, hx⟩
  dsimp only at hpc hm hx
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym => kstep 2; tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = true by grind, ite_true]
  sym => kstep 2; tactic =>
  exact .done _ ⟨rfl, rfl, fr, hx, hk⟩

private theorem duplicate : ∀ {s v k i x m y}, (driver provider orig).accept v k i x m s → x ≠ 0 → x ≠ 1 →
    Cell (v.base + x) y m → y ≠ 0 → Eventually (step1 (prog provider).toExecutable)
      ((driver provider orig).ask v k (i+1) m) s := by
  rintro ⟨t, pc⟩ v k i x m y ⟨hpc, hm, fr, ⟨hf, hh, hb, ht, hc⟩, hk, hi, hx⟩ h0 h1 ⟨_, mem⟩ hy
  dsimp only at hpc hm hf hh hb ht hc hk hi hx
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym => kstep 2; tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hb,hx]; exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i c _
  simp only [show (c == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    exact hy, Bool.not_false, ite_true]
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, ⟨hf,hh,hb,ht,hc⟩, hk, ?_⟩
  simp (config := { zetaDelta := true }) [hi, BitVec.add_comm]

/-- Normalize the value computed in r11 by the shift and addition. -/
private theorem normalized_step (k i : W) :
    BitVec.ofNat 64 ((i.toNat + (k.toNat <<< 24)) % 2^64) = stepWord k i := by
  apply BitVec.eq_of_toNat_eq
  simp [stepWord, Nat.add_comm]

private theorem fresh : ∀ {s v k i x m}, (driver provider orig).accept v k i x m s → x ≠ 0 → x ≠ 1 →
    Cell (v.base + x) 0 m → Cell v.tail 0 (mark m v.base x (stepWord k i)) →
    Eventually (step1 (prog provider).toExecutable)
      ((driver provider orig).ask v.push k (i+1) (write (mark m v.base x (stepWord k i)) v.tail x)) s := by
  rintro ⟨t, pc⟩ v k i x m ⟨hpc, hm, fr, ⟨hf, hh, hb, ht, hc⟩, hk, hi, hx⟩ h0 h1 ⟨_, mem⟩ ⟨_, slot⟩
  dsimp only at hpc hm hf hh hb ht hc hk hi hx
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym => kstep 2; tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = false by grind, Bool.false_eq_true, ite_false]
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hb,hx]; exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i c _
  simp only [show (c == BitVec.zero 64) = true by rfl, Bool.not_true, Bool.false_eq_true, ite_false]
  sym => kstep 2; tactic =>
  rename_i count
  have shift : count = 24 := rfl
  simp only [shift, show 24 < 64 by decide, show (24 == (0 : Nat)) = false by decide,
    show (24 == (1 : Nat)) = false by decide, Bool.false_eq_true, ite_true, ite_false]
  intro af oflag
  sym =>
  kstep 2
  case h_mem => tactic => simp (config := { zetaDelta := true }) [hb,hx]; exact mem
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [ht, hb, hx, hk, hi]
    rw [normalized_step]
    exact slot
  case h_len => exact Int.toBytes_length _ _
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, ?_, fr, ⟨hf, hh, hb, ?_, ?_⟩, hk, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [V.push, hx, hb, ht, hc, hk, hi, BitVec.add_comm]
  rw [normalized_step]

theorem blocks : Blocks (driver provider orig) where
  init := init provider orig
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

/-- For every initial list and budget, return the exact packed FIFO answer.
The caller's disjoint memory and the ABI's saved registers survive the call. -/
@[expose] def Checks (keys : List W) (rows : Rows) : Prop :=
  ∀ (roots : List W), roots ⊆ keys → roots.length < 2^24 →
    ∀ (fuel head base ptr : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec (prog provider) "lace" ra
      (Inputs keys roots fuel head base ptr R ra)
      (fun t u => ∃ (h : W) (n : Nat) (q : List W),
        let out := logged rows fuel.toNat roots
        SysV.Ret 0 (arena base h n keys out.marks q (wordsAt ptr roots ⋆ R)) ra t u ∧
        RetU64 u (BitVec.ofNat 64 out.code) ∧ u.regs.rdx.toBitVec = out.bad) (by exact .head _)

/-- The provider owns a disjoint region described by the same invariant
before and after the call. It may depend on the entry stack pointer. -/
@[expose] def ChecksWithPrivate (keys : List W) (rows : Rows) (I : MachineData → Mem 64 → Prop) : Prop :=
  ∀ (roots : List W), roots ⊆ keys → roots.length < 2^24 →
    ∀ (fuel head base ptr : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec (prog provider) "lace" ra
      (fun t => Inputs keys roots fuel head base ptr (I t ⋆ R) ra t)
      (fun t u => ∃ (h : W) (n : Nat) (q : List W),
        let out := logged rows fuel.toNat roots
        SysV.Ret 0 (arena base h n keys out.marks q (wordsAt ptr roots ⋆ (I t ⋆ R))) ra t u ∧
        RetU64 u (BitVec.ofNat 64 out.code) ∧ u.regs.rdx.toBitVec = out.bad) (by exact .head _)

theorem checks_of_runs_with_private {keys : List W} {rows : Rows}
    {I : MachineData → Mem 64 → Prop}
    (run : ∀ t, RunsWithPrivate (driver provider t) keys rows (I t)) :
    ChecksWithPrivate provider keys rows I := by
  intro roots hk small fuel head base ptr R ra
  erw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hf, hh, hb, hp, hn⟩
  simp only [Owned.zero, emp_sep] at hmem
  rw [sep_comm, ← InputsMem.frame, sep_assoc (I t)] at hmem
  have hframe : frame t t := by simp [frame, SavedRegs]
  refine eventually_trans _ _ _ _ (run t roots hk small fuel head base ptr _ t.dmem
    ⟨t, (prog provider).toExecutable.addrOf 0⟩ ⟨rfl, rfl, hframe, hf, hh, hb, hp, hn⟩ hmem) ?_
  rintro ⟨u, pc⟩ ⟨m, h, n, q, ⟨hpc, hm, ⟨hsp, hdir, hregs⟩, hv, bad⟩, ha⟩
  dsimp only at hpc hm hsp hdir hregs hv bad
  subst pc m
  rw [← sep_assoc (I t), ← sep_assoc (wordsAt ptr roots), arena.frame, sep_comm, ← hsp] at ha
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨?_, h, n, q, ⟨?_, hdir.trans hdf, hregs, ?_⟩, hv, bad⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hsp]
  · simp only [Owned.zero, emp_sep, ← hsp]
    exact Owned.intro ha (Int.toBytes_length _ _)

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

end GenericLace.Native.X64

#print axioms GenericLace.Native.X64.blocks
#print axioms GenericLace.Native.X64.checks
