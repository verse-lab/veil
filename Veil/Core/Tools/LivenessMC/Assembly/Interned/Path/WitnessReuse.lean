module

public import WitnessSearch
import all Kraken.Separation

/-! A successful or exhausted BFS returns the whole queue arena. A fresh
stamp suffices for the next search without clearing the visited array. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ]

theorem seen_after (domain : Std.HashSet σ) (par stamp : W) (seen : σ → W)
    (xs : List σ) (v : σ) :
    let r := enqueue domain par stamp seen xs
    r.1 v = seen v ∨ r.1 v = stamp := by
  induction xs generalizing seen with
  | nil => exact .inl rfl
  | cons q qs ih =>
    rw [enqueue]
    split
    · rcases ih (mark stamp q seen) with h | h
      · dsimp only
        rw [h,mark]
        split <;> simp
      · exact .inr h
    · exact ih seen

structure Arena (σ : Type u) where
  base : W
  initial : Buffer σ

namespace Arena

variable (b : Arena σ) (q : Query σ)

/-- The allocated and spare slots partition the original arena. -/
def Reusable (tail : W) (a : Buffer σ) :=
  (∀ v, a.seen v = b.initial.seen v ∨ a.seen v = q.stamp) ∧
  ∃ log : List (W × W), a.pool = b.initial.pool ⋆ queue b.base log ∧
    tail = endAt b.base log.length 16 ∧ log.length + a.slots.length = b.initial.slots.length

theorem initial_ok : b.Reusable q b.base b.initial :=
  ⟨fun _ => .inl rfl,[],by simp [queue,sep_emp],by simp [endAt],by simp⟩

variable {b q}

theorem Reusable.append {d : W} {a : Buffer σ} (h : b.Reusable q d a)
    (xs : List σ) (parent : W) :
    let r := enqueue q.domain parent q.stamp a.seen xs
    r.2.length ≤ a.slots.length →
    b.Reusable q (endAt d r.2.length 16) (q.update a d parent r) := by
  intro r room
  obtain ⟨seen,log,eq,tail,size⟩ := h
  refine ⟨?_,log ++ pushes q.ptr parent r.2,?_,?_,?_⟩
  · intro v
    rcases seen_after q.domain parent q.stamp a.seen xs v with same | hit
    · dsimp only [Query.update]
      rw [show r.1 v = _ from same]
      exact seen v
    · exact .inr hit
  · dsimp only [Query.update]
    rw [eq,queue_append,tail,sep_assoc]
  · rw [List.length_append,end_add,pushes,List.length_map,tail]
  · simp only [Query.update,List.length_append,pushes,List.length_map,List.length_drop]
    omega

theorem Reusable.recover {d : W} {a : Buffer σ} (h : b.Reusable q d a) :
    ∃ slots, slots.length = b.initial.slots.length ∧
      a.pool ⋆ queue d a.slots = b.initial.pool ⋆ queue b.base slots := by
  obtain ⟨_,log,pool,tail,size⟩ := h
  exact ⟨log ++ a.slots,by rw [List.length_append,size],by rw [pool,tail,queue_append,sep_assoc]⟩

theorem Reusable.fresh {d : W} {a : Buffer σ} (h : b.Reusable q d a)
    {next : W} (ne : q.stamp ≠ next) (clear : ∀ v, b.initial.seen v ≠ next) :
    ∀ v, a.seen v ≠ next := by
  intro v
  rcases h.1 v with old | new
  · exact old.symm ▸ clear v
  · exact new.symm ▸ ne

end Arena

theorem Cursor.after_tail (x : Cursor) (par d : W) : (x.after par d).1.tail = d := by
  unfold Cursor.after Cursor.start
  dsimp only
  repeat' first | rfl | split

theorem Cursor.answer_tail (x : Cursor) (yes : Bool) : (x.answer yes).1.tail = x.tail := by
  unfold Cursor.answer
  repeat' first | rfl | split

end GenericLasso.Interned.Path
