module

public import Stack
public import PassImage
import Kraken.AArch64.Sep
import Kraken.Tactics
import all Kraken.Separation

public section

namespace GenericLasso.Interned.Arm64

open GenericLace.Native Lasso GenericLasso.Interned.Stack Kraken.AArch64 Kraken.AArch64.AAPCS64
open Kraken.AArch64.Stack Std.ExtHashMap PassImage

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Push an unknown vertex onto both stacks, setting its retained edge
pointer and count to zero. The storage in the two free slots may be stale. -/
theorem linked_push {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]
    (l : Layout σ) (domain : List σ) (aux : StreettAuxF σ) (q : σ) (marks : Std.HashSet Nat)
    (v : Spare) (nd : domain.Nodup) (hq : q ∈ domain)
    (fresh : liveStatusOfP aux.liveIndex aux.dead q = .unknown)
    (hs : aux.liveSuccs.size = aux.live.size) (ho : aux.liveOpts.size = aux.live.size)
    (small : aux.live.size + 1 < 2 ^ 63) (R : Mem 64 → Prop) (ra : Int64) :
    letI := layout
    let out := streettPushF aux q marks
    let p := endAt l.live aux.live.size 24
    let d := endAt l.dfs aux.dstack.size 80
    GenericLasso.Interned.Arm64.encoding code = some bytes ∧
    out.2 + 1 < 2 ^ 63 ∧ liveStatusOfP out.1.liveIndex out.1.dead q = .live out.2 ∧
    out.1.liveSuccs.size = out.1.live.size ∧ out.1.liveOpts.size = out.1.live.size ∧
    CallSpec code "lasso_push" ra
      (fun a => AAPCS64.Call 0 ((v.atSlots p d ⋆ stackAt l domain aux) ⋆ R) ra a ∧
        ArgU64 a p ∧ a.regs.X1.toBitVec = d ∧ a.regs.X2.toBitVec = l.ptr q ∧
        a.regs.X3.toBitVec = BitVec.ofNat 64 aux.live.size)
      (fun a b => AAPCS64.Ret 0 (stackAt l domain out.1 ⋆ R) ra a b ∧
        RetU64 b (BitVec.ofNat 64 out.2))
      (by decide) := by
  letI := layout
  obtain ⟨live, sizeSuccs, sizeOpts⟩ := pushed q marks hs ho
  refine ⟨encoded, small, live, sizeSuccs, sizeOpts, ?_⟩
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro a ⟨⟨-, hlr, hmem⟩, hp, hd, hr, hn⟩
  simp only [Owned.zero, emp_sep] at hmem
  have effects := access marks nd hq fresh hs ho hmem
  simp only [Writes] at effects
  obtain ⟨⟨_, s₁⟩, ⟨_, s₂⟩, ⟨_, s₃⟩, ⟨_, s₄⟩, ⟨_, s₅⟩, ⟨_, s₆⟩, post⟩ := effects
  sym only =>
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hp]
    exact s₁
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hp, hr]
    exact s₂
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hp, hr]
    exact s₃
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hp, hr, hd]
    exact s₄
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hp, hr, hd, hn]
    exact s₅
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hp, hr, hd, hn]
    exact s₆
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  refine .done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self]
    rw [hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) [Owned.zero, emp_sep, hp, hr, hd, hn]
    simp [streettPushF] at post
    exact post
  · simp (config := { zetaDelta := true }) [hn, streettPushF]

end GenericLasso.Interned.Arm64
