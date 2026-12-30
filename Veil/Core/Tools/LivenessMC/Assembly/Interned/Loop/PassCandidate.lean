module

public import PassReuse
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPrune

/-! A recursive candidate search owns status words only for its
members. The physical arena sizes and the compiled property storage
are shared with the main pass. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Stack Std.ExtHashMap

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)

private theorem options_same (bits : Nat) (i : Nat) :
    Select.options (c.cs.atBits bits) i = Select.options c.cs i := by
  conv => lhs; rw [Select.options]
  conv => rhs; rw [Select.options]
  by_cases lt : i < c.cs.numOptions
  · have eq : i < (c.cs.atBits bits).numOptions := lt
    rw [ite_eq_left eq,ite_eq_left lt,options_same bits (i+1)]
    rfl
  · have eq : ¬ i < (c.cs.atBits bits).numOptions := lt
    rw [ite_eq_right eq,ite_eq_right lt]
termination_by c.cs.numOptions-i

private theorem groups_same (bits : Nat) (i : Nat) :
    Select.groups (c.cs.atBits bits) i = Select.groups c.cs i := by
  conv => lhs; rw [Select.groups]
  conv => rhs; rw [Select.groups]
  by_cases lt : i < c.cs.conjunctStart.size-1
  · have eq : i < (c.cs.atBits bits).conjunctStart.size-1 := lt
    rw [ite_eq_left eq,ite_eq_left lt,groups_same bits (i+1)]
    rfl
  · have eq : ¬ i < (c.cs.atBits bits).conjunctStart.size-1 := lt
    rw [ite_eq_right eq,ite_eq_right lt]
termination_by c.cs.conjunctStart.size-1-i

variable [LawfulBEq σ] [LawfulHashable σ] (batch : Candidate σ) (prior : Nat)
    (room : batch.states.toList.length ≤ c.d.limit)
    (counter : prior + batch.states.toList.length < 2 ^ 64)

def candidate : Arena σ L :=
  { c with
    d := {c.d with
      keys := batch.states.toList
      unique := batch.states.distinct_toList.imp (fun h => by simpa using h)
      room}
    cs := c.cs.atBits batch.regions
    committed := batch.regions
    prior
    counter
    wf := c.wf.atBits batch.regions }

theorem pool_candidate (old : W) :
    (c.candidate batch prior room counter).pool old = c.pool old := by
  simp only [pool,candidate,c.options_same,c.groups_same]
  rfl

omit [LawfulBEq σ] [LawfulHashable σ] in
include room in
theorem short_candidate : batch.states.toList.length < 2 ^ 61 := by
  have := c.d.vertices
  omega

variable [Inhabited σ]

theorem candidate_initial (base old : W) (R : Region) :
    let d := c.candidate batch prior room counter
    let xs := batch.states.toList
    d.loop streettInitAuxF [] [] old (d.unread base xs ⋆ R) =
      wordAt (c.pass+8) base ⋆ (wordAt (c.pass+16) (endAt base xs.length 8) ⋆
       (wordAt (c.pass+136) (.ofNat 64 batch.regions) ⋆
       (statusAt c.ptr (fun _ => 0) xs ⋆ (wordAt (c.pass+152) (.ofNat 64 prior) ⋆
       (c.pool old ⋆ (c.rootArray base xs ⋆ R)))))) := by
  intro d xs
  rw [d.initial,idle,c.pool_candidate]
  simp only [sep_assoc]
  rfl

end GenericLasso.Interned.Loop.Arena
