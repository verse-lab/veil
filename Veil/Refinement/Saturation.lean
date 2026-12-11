module

public import Veil.Refinement.WeakSimulation
public import Veil.Refinement.Stuttering

/-! Compute the outgoing edges of an observed, τ-saturated LTS on demand. -/

public section
namespace Veil.Refinement

open CSLib

variable {ρ σ l ε obs : Type} {th : ρ} (a : Executable ρ σ l ε th)
  (observe : l → obs) [HasTau obs] [DecidableEq obs]

/-- A search node records the observation so far. Before a visible event we
may take any edge. After one, only silent edges can extend the path. -/
private def extend (p : obs × σ) : List (obs × σ) :=
  ((a.tr th p.2).successes.filter fun e => p.1 == HasTau.τ || observe e.1 == HasTau.τ).map
    fun e => (if p.1 == HasTau.τ then observe e.1 else p.1, e.2)

private abbrev observed := a.toRelational.toObservedLTS th observe

private theorem extend_sound {s : σ} {p q : obs × σ}
    (hp : (observed a observe).STr s p.1 p.2) (hq : q ∈ extend a observe p) :
    (observed a observe).STr s q.1 q.2 := by
  obtain ⟨⟨label,t⟩, h, rfl⟩ := List.mem_map.mp hq
  obtain ⟨ht, he⟩ := List.mem_filter.mp h
  simp only [Bool.or_eq_true, beq_iff_eq] at he ⊢
  by_cases h : p.1 = HasTau.τ
  · rw [ite_eq_left h]
    rw [h] at hp
    exact .tr ((LTS.sTr_τSTr_iff _).mp hp) ⟨label, rfl, ht⟩ .refl
  · rw [ite_eq_right h]
    have step : (observed a observe).Tr p.2 HasTau.τ t := ⟨label, he.resolve_left h, ht⟩
    generalize p.1 = event at hp h ⊢
    cases hp with
    | refl => exact (h rfl).elim
    | tr before middle after => exact .tr before middle (.tail after step)

private theorem saturated_of_closed (s : σ) (seen : List (obs × σ))
    (start : (HasTau.τ, s) ∈ seen)
    (closed : ∀ p ∈ seen, ∀ q ∈ extend a observe p, q ∈ seen)
    {event : obs} {t : σ} (h : (observed a observe).STr s event t) :
    (event,t) ∈ seen := by
  have silent {x y : σ} {e : obs} (hx : (e,x) ∈ seen)
      (path : (observed a observe).τSTr x y) : (e,y) ∈ seen := by
    induction path with
    | refl => exact hx
    | tail _ step ih =>
      obtain ⟨label, he, ht⟩ := step
      apply closed _ ih
      exact List.mem_map.mpr ⟨(label,_), List.mem_filter.mpr ⟨ht, by simp [he]⟩,
        by simp [he]; exact Eq.symm⟩
  cases h with
  | refl => exact start
  | tr before middle after =>
    obtain ⟨label, he, ht⟩ := middle
    apply silent _ after
    apply closed _ (silent start before)
    exact List.mem_map.mpr ⟨(label,_), List.mem_filter.mpr ⟨ht, by simp⟩, by simp [he]⟩

variable [DecidableEq σ]

/-- Each discovered pair is either waiting to be expanded or already closed.
The worklist drains on finite graphs, including those with silent cycles. -/
private def saturateLoop (s : σ) (cancel : IO.CancelToken) (seen todo : List (obs × σ))
    (start : (HasTau.τ, s) ∈ seen)
    (pending : ∀ p ∈ todo, p ∈ seen)
    (sound : ∀ p ∈ seen, (observed a observe).STr s p.1 p.2)
    (closed : ∀ p ∈ seen, p ∈ todo ∨ ∀ q ∈ extend a observe p, q ∈ seen) :
    IO (Option {out : List (obs × σ) // ∀ e t, (e,t) ∈ out ↔ (observed a observe).STr s e t}) := do
  if ← cancel.isSet then return none
  match htodo : todo with
  | [] => return some ⟨seen, fun e t => ⟨sound (e,t), saturated_of_closed a observe s seen start
      (fun p hp => (closed p hp).resolve_left (by simp [htodo]))⟩⟩
  | p :: rest =>
    let fresh := ((extend a observe p).filter fun q => q ∉ seen).eraseDups
    have mem (q) : q ∈ fresh ↔ q ∈ extend a observe p ∧ q ∉ seen := by
      simp [fresh, List.mem_eraseDups]
    saturateLoop s cancel (fresh ++ seen) (fresh ++ rest)
      (List.mem_append_right _ start)
      (by
        intro q h
        exact List.mem_append.mpr ((List.mem_append.mp h).imp_right fun hr =>
          pending q (htodo ▸ List.mem_cons_of_mem _ hr)))
      (by
        intro q h
        rcases List.mem_append.mp h with h | h
        · exact extend_sound a observe (sound p (pending p (by simp [htodo]))) ((mem q).mp h).1
        · exact sound q h)
      (by
        intro q h
        rcases List.mem_append.mp h with h | h
        · exact .inl (List.mem_append_left _ h)
        rcases closed q h with hq | hq
        · rw [htodo] at hq
          rcases List.mem_cons.mp hq with rfl | hr
          · right
            intro r hr
            simp only [List.mem_append, mem]
            exact if h : r ∈ seen then .inr h else .inl ⟨hr, h⟩
          · exact .inl (List.mem_append_right _ hr)
        · exact .inr fun r hr => List.mem_append_right _ (hq r hr))
partial_fixpoint

def saturatedSuccessors (s : σ) (cancel : IO.CancelToken) :
    IO (Option {out : List (obs × σ) // ∀ e t, (e,t) ∈ out ↔
      (a.toRelational.toObservedLTS th observe).STr s e t}) :=
  saturateLoop a observe s cancel [(HasTau.τ,s)] [(HasTau.τ,s)] (by simp)
    (fun _ h => h) (by rintro p hp; obtain rfl := List.mem_singleton.mp hp; exact .refl)
    (fun _ h => .inl h)

end Veil.Refinement
