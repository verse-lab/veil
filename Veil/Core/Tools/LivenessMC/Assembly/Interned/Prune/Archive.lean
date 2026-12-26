module

public import Storage
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Prune.Storage
open GenericLace.Native Lasso Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ] (s : Storage σ)

theorem split_prefix (pass : W) (ptr : σ → W) (keys : List σ) (xs bs : List Batch) :
    s.heap pass ptr keys (xs ++ bs) = s.archive ptr xs ⋆ s.heap pass ptr keys bs := by
  rw [heap,heap,archive_append]
  ac_rfl

/-- An active recheck owns the roots of its batch while a new prefix
is being built. At the end of the recheck we put the roots back after
the new prefix, or release them along with the completed batch. -/
theorem restore_prefix (pass : W) (ptr : σ → W) (keys : List σ) (b : Batch) (xs bs : List Batch) :
    released b bs ⋆ (s.archived ptr b ⋆ s.heap pass ptr keys (xs ++ bs)) =
      (s.dequeue ptr b bs).heap pass ptr keys (xs ++ tail b bs) := by
  rw [split_prefix,split_prefix,←restore]
  have same : (s.dequeue ptr b bs).archive ptr xs = s.archive ptr xs :=
    s.archive_eq ptr xs (fun _ _ => ⟨rfl,rfl⟩)
  rw [same]
  ac_rfl

theorem schedule_eq {t : Storage σ} {bs : List Batch} (old : s.Earlier bs)
    (stable : ∀ a : W, a.toNat < s.fresh.toNat → t.base a = s.base a ∧ t.states a = s.states a) :
    schedule t.states bs = schedule s.states bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [schedule,List.flatMap_cons,schedule,List.flatMap_cons,(stable _ (old b List.mem_cons_self)).2]
    exact congrArg (_ ++ ·) (ih (fun x hx => old _ (List.mem_cons_of_mem _ hx)))

variable {s : Storage σ} {keys : List σ} {xs bs : List Batch} {b : Batch}

theorem Valid.restore_prefix (h : s.Valid keys (xs ++ tail b bs ++ [b])) (ptr : σ → W) :
    (s.dequeue ptr b bs).Valid keys (xs ++ tail b bs) := by
  have v := h.restrict (List.subset_append_left _ _)
  exact ⟨v.bound,v.small,v.fit,v.nonzero,v.headers,v.slots,v.short,v.earlier,v.subset,v.live⟩

theorem Valid.member_bound [LawfulBEq σ] [LawfulHashable σ] (h : s.Valid keys (b :: bs)) :
    0 < (s.states b.addr).toList.length := by
  have nonempty := h.live b List.mem_cons_self
  rw [←Std.HashSet.isEmpty_toList] at nonempty
  generalize (s.states b.addr).toList = l at nonempty ⊢
  cases l <;> simp_all

end GenericLasso.Interned.Prune.Storage
