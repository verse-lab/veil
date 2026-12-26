module

public import Drain
public import PassCandidate
public import PassDelivery
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPrune

@[expose] public section

namespace GenericLasso.Interned.Recheck
open GenericLace.Native Lasso Lasso.InternNat Loop

variable {σ : Type u} {L : Type w} {μ : Type x}
  [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

def restricted (cs : CompiledSpec σ L) (regionExpand : Prune.ExpansionFn σ L μ)
    (cand : Candidate σ) (m : μ) (q : σ) : Expansion σ × μ :=
  let (e, m') := regionExpand m (cand.region cs) q
  (⟨filterExpand e cand.states.contains, filterExpand_aligned _ _⟩, m')

omit [Inhabited σ] [LawfulHashable σ] in
theorem filteredLegal {base sub : Space σ} {cs : CompiledSpec σ L}
    {cand : Candidate σ} {e : Row σ} (ok : Legal base cs e)
    (keys : sub.keys = cand.states.toList) (size : base.degree ≤ sub.degree) :
    Legal sub (cs.atBits cand.regions) (filterExpand e cand.states.contains) := by
  unfold filterExpand
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨⟨q,m⟩,h,rfl⟩ := Array.mem_map.mp hq
    rw [keys, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains]
    exact (Array.mem_filter.mp h).2
  · rw [Array.size_map]
    refine Nat.le_trans Array.size_filter_le ?_
    rw [Array.size_zip]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans ok.size size)
  · intro m hm
    obtain ⟨⟨q,m⟩,h,rfl⟩ := Array.mem_map.mp hm
    exact ok.marks _ (Array.of_mem_zip (Array.mem_filter.mp h).1).2
  · intro b hb
    split at hb
    · simp at hb
    obtain ⟨⟨q,b⟩,h,rfl⟩ := Array.mem_map.mp hb
    exact ok.options _ (Array.of_mem_zip (Array.mem_filter.mp h).1).2

theorem candidate_eq (cs : CompiledSpec σ L) (regionExpand : Prune.ExpansionFn σ L μ)
    (cand : Candidate σ) (m : μ) :
    candidateRunM cs regionExpand cand m =
    streettRunM (cs.atBits cand.regions) cand.regions (restricted cs regionExpand cand)
      cand.states.toList m := by
  rw [candidateRunM]
  rfl
end GenericLasso.Interned.Recheck
