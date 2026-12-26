module

public import WitnessRun

/-! A complete report starts at phase zero. Every nonterminal invocation
requests precisely one pair from a physical vector and continues on the
response for that edge. The final phase is 0 for failure or 4 for success. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate.Job
open GenericLace.Native Lasso Std.ExtHashMap

variable {σ : Type u} {L : Type w} [BEq σ] [Inhabited σ] (j : Job σ L)

def closing (phase : W) := if phase = 1 then none else j.loop.head?

/-- All edge requests come from the physical path being validated.
Only the loop includes an edge from the last slot to the first. -/
def edges (phase : W) :=
  if phase = 1 then pairs none j.stem else pairs j.loop.head? j.loop

inductive Plan (verdict : Bool) : W → Walker → Answer → Prop
  | done {phase x a out} (step : j.Invoke phase x a out)
      (code : out.code = if verdict then 4 else 0) : Plan verdict phase x a
  | ask {phase x a next y src dst} (step : j.Invoke phase x a ⟨next,next,y⟩)
      (which : next = 1 ∨ next = 2) (edge : (src,dst) ∈ j.edges next)
      (source : ∃ T, j.walkAt next = wordAt (y.cur.head-8) (j.ptr src) ⋆ T)
      (target : y.cur.probe = j.ptr dst)
      (more : Plan verdict next y (answer j.s (j.closing next) (src,dst))) :
      Plan verdict phase x a

def satisfied : Option Summary → Bool
  | none => false
  | some x => j.validSummary x

def accepted : Bool :=
  j.eligible && (walk j.s none j.stem).isSome && j.satisfied (walk j.s j.loop.head? j.loop)

theorem accepted_iff : j.accepted ↔ valid j.s j.stem j.loop := by
  rw [accepted,valid,Bool.and_eq_true,Bool.and_eq_true,and_assoc]
  cases walk j.s j.loop.head? j.loop with
  | none => simp [satisfied]
  | some x => simp [satisfied,eligible,validSummary_iff]

variable {j} {phase : W} {x : Walker} {a : Answer} {out : Walker × Status}

private theorem loop_plan {result : Option Summary}
    (plan : Pending j.s j.ptr j.loop.head? (j.walkAt 2) (j.edges 2) result out)
    (step : j.Invoke phase x a (j.finish out)) :
    j.Plan (j.satisfied result) phase x a := by
  induction plan generalizing phase x a with
  | done eq =>
    subst result
    exact .done step rfl
  | invalid eq =>
    subst result
    exact .done step rfl
  | @ask y u v dst edge source target next _ ih =>
    refine .ask step (.inr rfl) edge source target ?_
    exact ih (.loop (answer j.s j.loop.head? (u,v)) next)

private theorem launch (j : Job σ L) (v : j.Valid) (ne : j.loop ≠ []) (z : Walker)
    (step : ∀ final, j.Stem (z,.done) final → j.Invoke phase x a final) :
    j.Plan (j.satisfied (walk j.s j.loop.head? j.loop)) phase x a := by
  have nz : ∀ q ∈ j.loop.head?, j.ptr q ≠ 0 := by
    intro q h
    exact v.nonzero q (List.mem_of_mem_head? h)
  let y := beginWalk j.s j.ptr j.dst j.loop.head? j.loop
  obtain ⟨dst,next,cert⟩ := plan (x := y) j.s j.loop v.loop nz rfl rfl
    (pool := wordsAt j.dst (j.loop.map j.ptr)) ⟨emp,(sep_emp _).symm⟩ .init (List.Subset.refl _)
  have skip : y.tally.add Answer.init.edge = Summary.start j.s :=
    congrArg Walker.tally (Walker.merge_init y)
  rw [ite_eq_left (by rfl),skip] at cert
  apply loop_plan (j := j) (out := y.step .init dst) cert
  exact step _ (.done z ne next)

private theorem stem_plan (v : j.Valid) (ne : j.loop ≠ []) {result : Option Summary}
    (plan : Pending j.s j.ptr none (j.walkAt 1) (j.edges 1) result out)
    (step : ∀ final, j.Stem out final → j.Invoke phase x a final) :
    j.Plan (result.isSome && j.satisfied (walk j.s j.loop.head? j.loop)) phase x a := by
  induction plan generalizing phase x a with
  | @done z eq =>
    subst result
    exact launch j v ne z step
  | @invalid z eq =>
    subst result
    exact .done (step _ (.invalid z)) rfl
  | @ask y u v dst edge source target next _ ih =>
    refine .ask (step _ (.ask y)) (.inl rfl) edge source target ?_
    exact ih (fun _ post => .stem (answer j.s none (u,v)) next post)

theorem ready (j : Job σ L) (v : j.Valid) (x : Walker) (a : Answer) :
    j.Plan j.accepted 0 x a := by
  rw [accepted]
  cases h : j.eligible
  · exact .done (.reject x a h) rfl
  have ne : j.loop ≠ [] := by
    intro eq
    unfold eligible at h
    rw [eq] at h
    cases j.stem <;> simp [shape] at h
  let y := beginWalk j.s j.ptr j.src none j.stem
  obtain ⟨dst,next,cert⟩ := plan (x := y) j.s j.stem v.stem (closing := none)
    (by simp) rfl rfl (pool := wordsAt j.src (j.stem.map j.ptr)) ⟨emp,(sep_emp _).symm⟩ .init (List.Subset.refl _)
  have skip : y.tally.add Answer.init.edge = Summary.start j.s :=
    congrArg Walker.tally (Walker.merge_init y)
  rw [ite_eq_left (by rfl),skip] at cert
  rw [Bool.true_and]
  exact stem_plan (j := j) (out := y.step .init dst) v ne cert (fun _ post => .begin x a h next post)

end GenericLasso.Interned.Path.Validate.Job
