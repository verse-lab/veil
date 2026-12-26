module

public import PassCandidate
public import PruneStart
public import CaptureMemory
public import Schedule
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Recheck
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u} [BEq σ] [LawfulBEq σ] {keys members : List σ}

def outside (keys members : List σ) := keys.filter fun q => !(members.contains q)

/-- Member order is chosen by the hash set. Only the complement keeps
the order of the original domain. -/
theorem partition_perm (nd : keys.Nodup) (unique : members.Nodup) (covered : members ⊆ keys) :
    keys.Perm (members ++ outside keys members) := by
  apply List.perm_iff_count.mpr
  intro q
  rw [List.count_append]
  by_cases inside : q ∈ members
  · have no : q ∉ outside keys members := by simp [outside,inside]
    rw [List.count_eq_zero_of_not_mem no,List.nodup_iff_count_of_mem.mp nd q (covered inside),
      List.nodup_iff_count_of_mem.mp unique q inside]
  · rw [List.count_eq_zero_of_not_mem inside,Nat.zero_add]
    exact (List.count_filter (p := fun v => !(members.contains v)) (by simp [inside])).symm

variable (ptr : σ → W) (old tag : σ → W)

omit [BEq σ] [LawfulBEq σ] in
theorem status_perm {xs ys : List σ} (h : xs.Perm ys) : statusAt ptr old xs = statusAt ptr old ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [statusAt,statusAt,ih]
  | swap x y xs => simp only [statusAt,sep_comm_l]
  | trans _ _ ih hj => exact ih.trans hj

omit [BEq σ] [LawfulBEq σ] in
theorem status_append (xs ys : List σ) :
    statusAt ptr old (xs ++ ys) = statusAt ptr old xs ⋆ statusAt ptr old ys := by
  induction xs with
  | nil => simp [statusAt,emp_sep]
  | cons x xs ih => rw [List.cons_append,statusAt,statusAt,ih,sep_assoc]

theorem split_status (nd : keys.Nodup) (unique : members.Nodup) (covered : members ⊆ keys) :
    statusAt ptr old keys = statusAt ptr old members ⋆ statusAt ptr old (outside keys members) :=
  (status_perm ptr old (partition_perm nd unique covered)).trans (status_append ptr old _ _)

theorem split_tags (nd : keys.Nodup) (unique : members.Nodup) (covered : members ⊆ keys) :
    Keep.tags ptr tag keys =
      Keep.tags ptr tag members ⋆ Keep.tags ptr tag (outside keys members) :=
  split_status (fun q => ptr q + 8) tag nd unique covered

def mergeStatus (members : List σ) (active old : σ → W) (q : σ) :=
  if members.contains q then active q else old q

omit [BEq σ] [LawfulBEq σ] in
theorem status_congr {f g : σ → W} {xs : List σ} (h : ∀ q ∈ xs, f q = g q) :
    statusAt ptr f xs = statusAt ptr g xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [statusAt,statusAt,h q List.mem_cons_self,ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

/-- At the next handoff the current DFS has only changed member statuses. -/
theorem join_status (nd : keys.Nodup) (unique : members.Nodup) (covered : members ⊆ keys)
    (active : σ → W) :
    statusAt ptr active members ⋆ statusAt ptr old (outside keys members) =
      statusAt ptr (mergeStatus members active old) keys := by
  rw [split_status ptr _ nd unique covered]
  congr 1
  · apply status_congr; intro q h; simp [mergeStatus,h]
  · apply status_congr
    intro q h
    have no : q ∉ members := by simpa using (List.mem_filter.mp h).2
    simp [mergeStatus,no]

theorem join_tags (nd : keys.Nodup) (unique : members.Nodup) (covered : members ⊆ keys)
    (active : σ → W) :
    Keep.tags ptr active members ⋆ Keep.tags ptr tag (outside keys members) =
      Keep.tags ptr (mergeStatus members active tag) keys :=
  join_status (fun q => ptr q + 8) tag nd unique covered active

theorem batch_fields (ctx batch base stop root last committed : W) :
    Capture.area batch base stop ⋆
      (wordAt (ctx+8) root ⋆ (wordAt (ctx+16) last ⋆ wordAt (ctx+136) committed)) =
    fields ctx batch base stop root last committed := by
  rw [Capture.area,fields,sep_assoc]

end GenericLasso.Interned.Recheck

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Stack Std.ExtHashMap Recheck

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)

/-- Whole-table view at the end of either the original pass or a nested
recheck. The previous restriction mask is overwritten on every restart. -/
def completed (cursor stop old prev : W) (total : Nat) (status : σ → W) :=
  wordAt (c.pass+8) cursor ⋆ (wordAt (c.pass+16) stop ⋆
    (wordAt (c.pass+136) prev ⋆ (statusAt c.ptr status c.d.keys ⋆
    (wordAt (c.pass+152) (.ofNat 64 total) ⋆ c.pool old))))

theorem completed_first (cursor stop old : W) (total : Nat) (status : σ → W) :
    c.idle cursor stop old total status =
      c.completed cursor stop old (.ofNat 64 c.committed) total status := rfl

variable [LawfulBEq σ] [LawfulHashable σ]

theorem completed_candidate (batch : Candidate σ) (prior : Nat)
    (room : batch.states.toList.length ≤ c.d.limit)
    (counter : prior + batch.states.toList.length < 2 ^ 64)
    (inside : batch.states.toList ⊆ c.d.keys)
    (cursor stop old : W) (total : Nat) (active status : σ → W) :
    let d := c.candidate batch prior room counter
    let xs := batch.states.toList
    d.idle cursor stop old total active ⋆ statusAt c.ptr status (outside c.d.keys xs) =
      c.completed cursor stop old (.ofNat 64 batch.regions) total (mergeStatus xs active status) := by
  intro d xs
  have unique : xs.Nodup := d.d.unique
  rw [idle,completed,show d.pool old = c.pool old from c.pool_candidate batch prior room counter old,
    ← join_status c.ptr status c.d.unique unique inside active]
  dsimp only [d,candidate,xs]
  ac_rfl

end GenericLasso.Interned.Loop.Arena
