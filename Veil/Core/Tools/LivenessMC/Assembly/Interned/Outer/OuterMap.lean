module

public import OuterSearch
import all Lasso.InternNat.Check

/-! A provider may represent its state with a stronger type than
Lasso does, for example a table with a proven size bound. Forgetting
the invariant commutes with the driver if it commutes with each row
operation. This does not require the projection to be injective. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open Lasso Lasso.InternNat

namespace Projection
variable {σ : Type u} {L : Type w} {μ : Type x} {ν : Type y}
    [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]
    (decode : μ → ν) (cs : CompiledSpec σ L)
    (next : μ → σ → Expansion σ × μ) (out : ν → σ → Expansion σ × ν)
    (rows : ∀ m q, Prod.map id decode (next m q) = out (decode m) q)

def project {α : Type a} {β : Type b} (r : α × β × μ) : α × β × ν :=
  (r.1, r.2.1, decode r.2.2)

variable (cr : Nat) (succs : σ → Array σ) (marks : σ → σ → Std.HashSet Nat)

include rows in
private theorem dfs :
    ∀ (m : μ) (aux : StreettAuxF σ) (stk : List (Frame σ Nat)) (r : Prune.PassResult σ μ),
      dfsGoM (streettOpsP cs cr) succs marks next m aux stk = some r →
      dfsGoM (streettOpsP cs cr) succs marks out (decode m) aux stk = some (project decode r) := by
  refine dfsGoM.partial_correctness (streettOpsP cs cr) succs marks next
    (fun m aux stk r => dfsGoM (streettOpsP cs cr) succs marks out (decode m) aux stk =
      some (project decode r)) ?_
  intro go ih m aux stk r hr
  rw [dfsGoM.eq_def]
  cases stk with
  | nil =>
    simp only [Option.some.injEq] at hr
    subst r
    rfl
  | cons fr rest =>
    obtain ⟨step, hs⟩ := fr
    by_cases edge : step.idx < step.succ.size
    · simp only [edge, dite_true] at hr ⊢
      cases status : (streettOpsP cs cr).getStatus aux step.succ[step.idx] with
      | dead =>
        simp only [status] at hr
        exact ih _ _ _ _ hr
      | live p =>
        rcases hu : (streettOpsP cs cr).update aux (step.succMarks[step.idx]'(by omega)) p with
          ⟨aux',found⟩
        cases found with
        | true =>
          simp only [status, hu, ite_true, Option.some.injEq] at hr
          subst r
          simp only [hu, ite_true]
          rfl
        | false =>
          simp only [status, hu, Bool.false_eq_true, ite_false] at hr
          simp only [hu, Bool.false_eq_true, ite_false]
          exact ih _ _ _ _ hr
      | unknown =>
        simp only [status] at hr
        simp only [← rows, Prod.map, id]
        exact ih _ _ _ _ hr
    · rcases hp : (streettOpsP cs cr).pop succs marks aux step with ⟨aux',found⟩
      simp only [edge, dite_false, hp] at hr ⊢
      cases found with
      | true =>
        simp only [Option.some.injEq] at hr
        subst r
        rfl
      | false => exact ih _ _ _ _ hr

include rows in
private theorem roots (qs : List σ) (m : μ) (aux : StreettAuxF σ) (r : Prune.PassResult σ μ)
    (hr : genericDFSGoM (streettOpsP cs cr) succs marks next qs m aux = some r) :
    genericDFSGoM (streettOpsP cs cr) succs marks out qs (decode m) aux = some (project decode r) := by
  induction qs generalizing m aux with
  | nil =>
    rw [genericDFSGoM] at hr ⊢
    simp only [Option.some.injEq] at hr
    subst r
    rfl
  | cons q qs ih =>
    rw [genericDFSGoM] at hr ⊢
    cases status : (streettOpsP cs cr).getStatus aux q with
    | dead | live =>
      simp only [status] at hr
      exact ih _ _ hr
    | unknown =>
      simp only [status] at hr
      cases call : dfsFromRootM (streettOpsP cs cr) succs marks next m aux q with
      | none => simp [call] at hr
      | some d =>
        obtain ⟨found, aux', m'⟩ := d
        have h : dfsFromRootM (streettOpsP cs cr) succs marks out (decode m) aux q =
            some (found, aux', decode m') := by
          unfold dfsFromRootM at call ⊢
          simp only [← rows, Prod.map, id]
          exact dfs decode cs next out rows cr succs marks _ _ _ _ call
        rw [h]
        cases found with
        | none =>
          simp only [call] at hr
          exact ih _ _ hr
        | some a =>
          simp only [call, Option.some.injEq] at hr
          subst r
          rfl

include rows in
theorem streett {qs : List σ} {m : μ} {r : Prune.PassResult σ μ}
    (hr : streettRunM cs cr next qs m = some r) :
    streettRunM cs cr out qs (decode m) = some (project decode r) :=
  roots decode cs next out rows cr _ _ qs m _ r hr

variable (filtered : Prune.ExpansionFn σ L μ) (output : Prune.ExpansionFn σ L ν)
    (keep : ∀ m k q, Prod.map id decode (filtered m k q) = output (decode m) k q)

include keep in
private theorem candidate {c : Candidate σ} {m : μ} {r : Prune.PassResult σ μ}
    (hr : candidateRunM cs filtered c m = some r) :
    candidateRunM cs output c (decode m) = some (project decode r) := by
  unfold candidateRunM at hr ⊢
  refine streett decode _ _ _ ?_ _ hr
  intro t q
  simp only [← keep, Prod.map, id]

include keep in
theorem prune :
    ∀ (n : Nat) (cs' : List (Candidate σ)) (m : μ) (r : Prune.Result σ μ),
      pruneLoopM cs filtered n cs' m = some r →
      pruneLoopM cs output n cs' (decode m) = some (project decode r) := by
  refine pruneLoopM.partial_correctness cs filtered
    (fun n qs m r => pruneLoopM cs output n qs (decode m) = some (project decode r)) ?_
  intro go ih n qs m r hr
  rw [pruneLoopM.eq_def]
  cases qs with
  | nil =>
    simp only [Option.some.injEq] at hr
    subst r
    rfl
  | cons c qs =>
    simp only at hr ⊢
    cases run : candidateRunM cs filtered c m with
    | none => simp [run] at hr
    | some d =>
      obtain ⟨hit, aux, mid⟩ := d
      have h := candidate decode cs filtered output keep run
      rw [h]
      simp only [run] at hr
      cases hit with
      | none => exact ih _ _ _ _ hr
      | some found =>
        obtain ⟨a, stem⟩ := found
        simp only [Option.some.injEq] at hr
        subst r
        rfl

end Projection

theorem Search.executes {τ : Type v} {μ : Type x} (sys : IdSys Nat τ)
    (a : TGBA Nat) (ds : Fair) (roots : List Nat) (decode : μ → St τ)
    {expand : μ → Vertex → Expansion Vertex × μ} {kept : Prune.ExpansionFn Vertex (Std.HashSet Nat) μ}
    (first : ∀ m q, Prod.map id decode (expand m q) = InternNat.expand sys a (compile a ds) (decode m) q)
    (rest : ∀ m keep q, Prod.map id decode (kept m keep q) = keptExpand sys a (compile a ds) (decode m) keep q)
    {m : μ} {r : Result Vertex μ}
    (run : Search (compile a ds) expand kept (TGBAProduct.initialStates a roots) m r) :
    Executes sys a ds roots (decode m) (r.map decode) := by
  cases run with
  | direct pass => exact .direct (Projection.streett decode _ _ _ first _ pass)
  | empty pass later =>
    exact .empty (Projection.streett decode _ _ _ first _ pass)
      (Projection.prune decode _ _ _ rest _ _ _ _ later)
  | candidate pass later =>
    exact .candidate (Projection.streett decode _ _ _ first _ pass)
      (Projection.prune decode _ _ _ rest _ _ _ _ later)

end GenericLasso.Interned.Outer
