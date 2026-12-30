module

public import SccStream
public import SccRank

/-! Soundness of a successful stream validation. The edge enumeration
may include extra edges and need not be injective. For a positive answer
it must cover every model edge and may only omit marks actually missing. -/

@[expose] public section

namespace GenericLasso.SCC.Stream
open GenericLasso.Fast GenericLace.Native

variable {α : Type} {g : Graph α} {code : α → Nat} {next : Next}

def Covers (g : Graph α) (code : α → Nat) (next : Next) : Prop :=
  ∀ x, ∀ y ∈ g.succ x, ∃ e, Emits next (code x) e ∧ (target e).toNat = code y ∧
    ∀ i, i < 4 → e.toBitVec.getLsbD (27+i) = true → i < g.required ∧ i ∉ g.marks x y

theorem verify_ranking (spec : Covers g code next) {read : Read} {capacity budget : Nat}
    (ok : verify read next capacity budget (g.roots.map code) = true) :
    NativeRanking g (fun x => active read capacity (code x) = true)
      (fun x => (rank (read (code x).toUInt64)).toBitVec)
      (fun x => (missing (read (code x).toUInt64)).toBitVec) where
  roots x hx := by
    simp only [verify, Bool.and_eq_true] at ok
    exact List.all_eq_true.mp ok.1 _ (List.mem_map.mpr ⟨_, hx, rfl⟩)
  edge x hx y hy := by
    obtain ⟨e, emits, targetEq, lacks⟩ := spec x y hy
    obtain ⟨valid, progress⟩ := edge_checked ok hx emits
    rw [← targetEq, show (target e).toNat.toUInt64 = (target e) from UInt64.ofNat_toNat]
    refine ⟨valid, ?_⟩
    rcases progress with lt | ⟨eq, same, nz, subset⟩
    · exact .inl lt
    refine .inr ⟨congrArg UInt64.toBitVec eq, congrArg UInt64.toBitVec same,
      fun z => nz (UInt64.toBitVec_inj.mp z), ?_, ?_⟩
    · simp [missing, UInt64.toBitVec_and, BitVec.and_assoc]
    · intro i bound bit
      apply lacks i bound
      have sub := congrArg UInt64.toBitVec subset
      rw [UInt64.toBitVec_and] at sub
      rw [← sub, BitVec.getLsbD_and] at bit
      simp only [Bool.and_eq_true] at bit
      exact bit.2

theorem verify_no_cycle (spec : Covers g code next) {read : Read} {capacity budget : Nat}
    (ok : verify read next capacity budget (g.roots.map code) = true) :
    ¬ g.hasCycle :=
  (verify_ranking spec ok).ranking.no_cycle

end GenericLasso.SCC.Stream
