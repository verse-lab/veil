module

public import OuterSearch
public import Counts
public import WitnessResult
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPrune

/-! Reconstruction uses the system snapshot after the last expansion,
even if several restrictions have run since the first pass. The first
pass supplies either a stem directly or the domain of the stem BFS.
A failed validation is a request to fall back, never an empty verdict. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open Lasso Lasso.InternNat Path.Stitch

abbrev Fair := List (List (NNF.FairDisjunct Nat))
abbrev Spec := CompiledSpec Vertex (Std.HashSet Nat)
abbrev Image := Snapshot Vertex (Std.HashSet Nat)

def compile (a : TGBA Nat) (dss : Fair) : Spec :=
  CompiledSpec.of (streettRSpecOfStep a (fun _ : Nat => (#[], ∅)) dss)

def restore (a : TGBA Nat) (dss : Fair) (snap : LSys.StepFn Nat Nat) : Spec :=
  CompiledSpec.of (streettRSpecOfStep a snap dss)

structure Request where
  snapshot : Image
  stem : List Vertex

variable {τ : Type v}

def Result.request (sys : IdSys Nat τ) (a : TGBA Nat) (dss : Fair)
    (init : List Vertex) : Result Vertex (St τ) → Option Request
  | .empty .. => none
  | .direct anchor stem aux final =>
    let snap := final.snapshot sys
    let cs := restore a dss snap
    let succs := TGBAProduct.getSuccessorsOfStep a snap
    some ⟨⟨cs, memoGraph (witnessMemo aux.witness aux.witnessSuccs) succs,
      succs, cs.spec.regionMarks cs.restrict, init, aux.witness, aux.witnessOpts, anchor⟩, stem⟩
  | .candidate aux _ anchor wit ws wopts c _ final =>
    let snap := final.snapshot sys
    let cs := restore a dss snap
    let succs := TGBAProduct.getSuccessorsOfStep a snap
    some ⟨⟨cs.atBits c.regions, memoGraph (witnessMemo wit ws) (c.graph cs cs.spec),
      succs, cs.spec.regionMarks (c.region cs), init, wit, wopts, anchor⟩,
      (bfsFindPath aux.dead succs init (· == anchor)).getD [anchor]⟩

def Request.build (q : Request) (n : Nat) : EmptinessResult Vertex :=
  let s := q.snapshot
  buildResult s.cs s.cycGraph s.succs s.edgeMarks s.starts s.wit s.options s.anchor q.stem n

def report : EmptinessResult Vertex → Outcome
  | .nonEmpty stem loop => .found stem loop
  | .empty _ => .fallback

inductive Finish (n : Nat) : Option Request → Outcome → Prop where
  | exhausted : Finish n none (.empty n)
  | rebuilt {q : Request} {out} (hit : q.build n = out) : Finish n (some q) (report out)

/-- The report ABI returns one bit. A positive verdict prepends the
anchor to the stitched loop, as in the actual `buildResult`. -/
theorem Finish.of_verdict {n : Nat} {q : Request} {loop : List Vertex} {verdict : Bool}
    (hit : q.build n =
      if verdict then .nonEmpty q.stem (q.snapshot.anchor :: loop) else .empty n) :
    Finish n (some q)
      (if verdict then .found q.stem (q.snapshot.anchor :: loop) else .fallback) := by
  cases verdict <;> exact .rebuilt hit

def finish (n : Nat) : Option Request → Outcome
  | none => .empty n
  | some q => report (q.build n)

theorem Finish.eq {n : Nat} {req : Option Request} {o : Outcome} (run : Finish n req o) :
    finish n req = o := by
  cases run with
  | exhausted => rfl
  | rebuilt hit => rw [finish, hit]

abbrev Executes (sys : IdSys Nat τ) (a : TGBA Nat) (dss : Fair) (roots : List Nat)
    (st : St τ) (r : Result Vertex (St τ)) :=
  let cs := compile a dss
  Search cs (expand sys a cs) (keptExpand sys a cs) (TGBAProduct.initialStates a roots) st r

variable {sys : IdSys Nat τ} {a : TGBA Nat} {dss : Fair} {roots : List Nat} {st : St τ}
    {r : Result Vertex (St τ)} {kept : Formula Nat}

theorem checkSplit_of_search (translated : ltl3ba (kept.toNNF false) = some a)
    (run : Executes sys a dss roots st r) {o : Outcome}
    (done : Finish r.explored (r.request sys a dss (TGBAProduct.initialStates a roots)) o) :
    checkSplit sys kept dss roots st = (o, r.state) := by
  rw [← done.eq]
  unfold checkSplit
  rw [translated]
  dsimp only
  cases run with
  | direct first =>
    unfold compile at first
    rw [first]
    dsimp only [Result.request, finish, Result.state, Result.explored, Request.build, restore]
    split <;> rename_i eq <;> rw [eq] <;> rfl
  | empty first prune =>
    unfold compile at first prune
    rw [first]
    dsimp only
    rw [prune]
    rfl
  | candidate first prune =>
    unfold compile at first prune
    rw [first]
    dsimp only
    rw [prune]
    dsimp only [Result.request, finish, Result.state, Result.explored, Request.build, restore]
    split <;> rename_i eq <;> rw [eq] <;> rfl

theorem Executes.calls (run : Executes sys a dss roots st r) :
    r.state.calls = st.calls + r.explored := by
  cases run with
  | direct first =>
    simpa [Result.state, Result.explored, Nat.add_assoc] using
      Counts.streettRunM_calls sys a _ _ _ _ _ first
  | empty first prune | candidate first prune =>
    have early := Counts.streettRunM_calls sys a _ _ _ _ _ first
    have later := Counts.pruneLoopM_calls sys a _ _ _ _ _ prune
    simp only [Result.state, Result.explored] at *
    omega

end GenericLasso.Interned.Outer
