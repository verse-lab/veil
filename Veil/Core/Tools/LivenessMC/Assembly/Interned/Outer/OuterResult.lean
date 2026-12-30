module

public import OuterHit
import all Lasso.InternNat.Check
import all Lasso.InternNat.Table
import all Lasso.InternNat.Correct
import all Lasso.InternNat.Lockstep

/-! No retry is needed for a completed run of the interned prune route.
The result is the actual witness decoder applied to the returned table.
The separate syntactic routing decision for crossing is unchanged. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open Lasso Lasso.InternNat

variable {σ : Type v} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]
    {sys : LSys.StepFn Nat σ} {a : TGBA Nat} {ds : Fair} {roots : List Nat}
    {st final : St (IdTable σ)} {kept : Formula Nat} {r : Result Vertex (St (IdTable σ))}

theorem Executes.validated (run : Executes (internSys sys) a ds roots st r)
    (translated : ltl3ba (kept.toNNF false) = some a)
    (indexed : st.table.Indexed) (init : ∀ i ∈ roots, i < st.table.states.size) :
    Validated (fun v => v.1 < r.state.table.states.size) r.explored
      (r.request (internSys sys) a ds (TGBAProduct.initialStates a roots)) := by
  let cs := compile a ds
  let starts := TGBAProduct.initialStates a roots
  have good : ∀ v ∈ starts, v.1 < st.table.states.size := by
    intro q hq
    obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp rest
    exact init i hi
  have shape (t : IdTable σ) : SameShape cs (restore a ds (snap sys t)) :=
    sameShape_of _ _ rfl rfl
  cases run with
  | empty => exact True.intro
  | @direct anchor stem aux final first =>
    obtain ⟨idx,ext,valid,pass⟩ := streettRunM_lockstep sys cs 0 (expand_ok sys a cs)
      starts st _ first indexed good
    have same := shape final.table
    apply Witness.snapshot sys final.table ds roots translated idx
      (fun i hi => Nat.lt_of_lt_of_le (init i hi) ext.size_le) rfl
    · rw [← same.streettRunP, ← same.expandWithOptsOfStep]
      exact pass final.table idx (IdTable.Extends.refl _)
    · exact valid
    · intros
      contradiction
  | @candidate aux mid anchor wit ws opts C n final first later =>
    obtain ⟨idx,ext,valid,pass⟩ := streettRunM_lockstep sys cs 0 (expand_ok sys a cs)
      starts st _ first indexed good
    obtain ⟨idx',ext',prune⟩ := pruneLoopM_lockstep sys a cs _ _ mid _ later idx
      (fun c h v hv => valid.pending c (Array.mem_toList_iff.mp h) v hv)
    have same := shape final.table
    apply Witness.snapshot sys final.table ds roots translated idx'
      (fun i hi => Nat.lt_of_lt_of_le (init i hi) (ext.trans ext').size_le) rfl
    · rw [← same.streettRunP, ← same.expandWithOptsOfStep]
      exact pass final.table idx' ext'
    · exact valid.mono fun _ h => IdTable.Expanded.extend idx idx' ext' h
    · intro _ _ _ _ _ _ _ _ _ eq
      cases eq
      rw [← same.keptExpandWithOptsOfStep]
      exact pruneLoopP_sameShape same _ _ _ _ (prune final.table idx' (IdTable.Extends.refl _))

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem decodes (t : IdTable σ) (xs : List Vertex)
    (good : ∀ v ∈ xs, v.1 < t.states.size) :
    ∃ ys, xs.mapM t.decode? = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,eq⟩ := ih (fun v h => good v (List.mem_cons_of_mem _ h))
    have head : t.decode? x = some (t.states[x.1]'(good _ List.mem_cons_self),x.2) := by
      rw [IdTable.decode?, dite_eq_left (good _ List.mem_cons_self)]
    rw [List.mapM_cons, head, eq]
    exact ⟨_, rfl⟩

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem Finish.decodes {t : IdTable σ} {n : Nat} {req : Option Request} {o : Outcome}
    (finished : Finish n req o)
    (valid : Validated (fun v => v.1 < t.states.size) n req) :
    ∃ result, decode t o = some result := by
  cases finished with
  | exhausted => exact ⟨_,rfl⟩
  | @rebuilt q out hit =>
    rw [Validated, hit] at valid
    cases out with
    | empty => exact False.elim valid
    | nonEmpty stem loop =>
      obtain ⟨s,hs⟩ := Outer.decodes t stem valid.1
      obtain ⟨l,hl⟩ := Outer.decodes t loop valid.2
      exact ⟨.nonEmpty s l, by simp [report, decode, hs, hl]⟩

namespace Backend
variable {ρ : Type x} {b : Backend (internSys sys) ρ} {x z : ρ} {o : Outcome}

theorem Split.decodes (run : b.Split kept ds roots st x o final z)
    (indexed : st.table.Indexed) (init : ∀ i ∈ roots, i < st.table.states.size) :
    ∃ result, decode final.table o = some result := by
  cases run with
  | absent => exact ⟨_,rfl⟩
  | checked translated search done =>
    exact done.exact.decodes ((b.searched search).validated translated indexed init)

theorem Branches.decodes {bs : List Branch} {n : Nat}
    (run : b.Branches ds roots bs n st x o final z)
    (indexed : st.table.Indexed) (init : ∀ i ∈ roots, i < st.table.states.size) :
    ∃ result, decode final.table o = some result := by
  induction run with
  | done => exact ⟨_,rfl⟩
  | next one _ ih =>
    obtain ⟨next,grows,_⟩ := checkSplit_empty sys _ _ roots _ indexed init one.exact
    exact ih next (fun i hi => Nat.lt_of_lt_of_le (init i hi) grows.size_le)
  | found one | fallback one => exact one.decodes indexed init

variable {φ : Formula Nat} {initial : List σ} {edge : Nat → Bool}

theorem Check.decodes
    (run : b.Check φ (seed initial).1.toList (seed initial).2 x o final z) :
    ∃ result, decode final.table o = some result := by
  obtain ⟨index,_,_,valid,_⟩ := foldl_internInit initial #[] IdTable.empty IdTable.indexed_empty (by simp)
  exact Branches.decodes run index (fun i hi => valid i (Array.mem_toList_iff.mp hi))

variable [Inhabited σ]

/-- Every completed native branch execution at the real initial table
returns a decoded answer on the prune route. This also rules out both
fallback cases in the source checker. -/
theorem Check.no_retry (route : pruneApplicableNat edge φ = true)
    (run : b.Check φ (seed initial).1.toList (seed initial).2 x o final z) :
    decode final.table o = some (checkFair φ initial sys edge) := by
  obtain ⟨answer,ok⟩ := run.decodes
  rw [run.public_result route, ok]
  rfl

theorem FairRun.pruning {result : EmptinessResult (σ × Nat)}
    (run : b.FairRun φ initial edge x result z)
    (route : pruneApplicableNat edge φ = true) :
    ∃ o final, b.Check φ (seed initial).1.toList (seed initial).2 x o final z ∧
      decode final.table o = some result := by
  cases run with
  | cross other => rw [route] at other; contradiction
  | checked _ check done => exact ⟨_,_,check,done⟩
  | retry _ check miss =>
    rw [check.no_retry route] at miss
    contradiction

end Backend
end GenericLasso.Interned.Outer
