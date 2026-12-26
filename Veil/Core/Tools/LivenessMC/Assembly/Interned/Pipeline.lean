module

public import Veil.Core.Tools.LivenessMC.LassoInput
import all Lasso.InternNat.Check
import all Lasso.Fairness.StreettOptsProduct
import all Veil.Core.Tools.LivenessMC.LivenessMC

/-!
Adapted from Lasso/InternNat/Check.lean (Apache-2.0). Specialize the
interned Streett search to Nat atoms and parameterize the inner DFS.
Both the initial run and every pruned candidate use the same driver.
The equality proof checks this specialization against Lasso itself.
-/

@[expose] public section

namespace GenericLasso.Interned
open Lasso Lasso.InternNat

abbrev Driver (τ : Type) :=
  (cs : CompiledSpec Vertex (Std.HashSet Nat)) → (regions : Nat) →
  (expand : St τ → Vertex → Expansion Vertex × St τ) →
  St τ → StreettAuxF Vertex → List (Frame Vertex Nat) →
  Option (Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ)

def reference {τ : Type} : Driver τ := fun cs regions expand =>
  dfsGoM (streettOpsP cs regions) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0) expand

section Search

variable {τ : Type} (driver : Driver τ)

abbrev Spec := CompiledSpec Vertex (Std.HashSet Nat)
abbrev Expand (τ : Type) := St τ → Vertex → Expansion Vertex × St τ
abbrev RegionExpand (τ : Type) := St τ → (Std.HashSet Nat → Bool) → Vertex →
  (Array Vertex × Array (Std.HashSet Nat) × Array Nat) × St τ
abbrev SearchResult (τ : Type) :=
  Option (Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ)

def dfsFromRootM (cs : Spec) (regions : Nat) (expand : Expand τ)
    (m : St τ) (aux : StreettAuxF Vertex) (q0 : Vertex) : SearchResult τ :=
  let (aux', pos') := (streettOpsP cs regions).push aux q0 (Std.HashSet.emptyWithCapacity 0)
  let (⟨e, he⟩, m) := expand m q0
  let step : Frame Vertex Nat :=
    ⟨{ state := q0, pos := pos', acc := 0, succ := e.1,
       succMarks := e.2.1, succOpts := e.2.2, idx := 0 }, he⟩
  driver cs regions expand m aux' [step]

def genericDFSGoM (cs : Spec) (regions : Nat) (expand : Expand τ) :
    List Vertex → St τ → StreettAuxF Vertex → SearchResult τ
  | [], m, aux => some (none, aux, m)
  | q :: rest, m, aux =>
    match (streettOpsP cs regions).getStatus aux q with
    | .unknown =>
      match dfsFromRootM driver cs regions expand m aux q with
      | some (none, aux', m) => genericDFSGoM cs regions expand rest m aux'
      | r => r
    | .dead | .live _ => genericDFSGoM cs regions expand rest m aux

def streettRunM (cs : Spec) (regions : Nat) (expand : Expand τ)
    (initial : List Vertex) (m : St τ) : SearchResult τ :=
  genericDFSGoM driver cs regions expand initial m (streettOpsP cs regions).initAux

def candidateRunM (cs : Spec) (regionExpand : RegionExpand τ)
    (c : Candidate Vertex) (m : St τ) : SearchResult τ :=
  streettRunM driver (cs.atBits c.regions) c.regions
    (fun m s =>
      let (e, m) := regionExpand m (c.region cs) s
      (⟨filterExpand e c.states.contains, filterExpand_aligned _ _⟩, m))
    c.states.toList m

def pruneLoopM (cs : Spec) (regionExpand : RegionExpand τ) :
    Nat → List (Candidate Vertex) → St τ →
      Option (Option (Vertex × Array Vertex × Array (Array Vertex) × Array Nat × Candidate Vertex)
        × Nat × St τ)
  | explored, [], m => some (none, explored, m)
  | explored, c :: rest, m =>
    match candidateRunM driver cs regionExpand c m with
    | none => none
    | some (found?, aux, m) =>
      let explored' := explored + aux.live.size + aux.dead.size
      match found? with
      | some (anchor, _) =>
        some (some (anchor, aux.witness, aux.witnessSuccs, aux.witnessOpts, c), explored', m)
      | none => pruneLoopM cs regionExpand explored' (aux.pending.toList ++ rest) m
partial_fixpoint

def checkSplit (sys : IdSys Nat τ) (kept : Formula Nat) (dss : List (List (NNF.FairDisjunct Nat)))
    (initial : List Nat) (st : St τ) : Outcome × St τ :=
  match ltl3ba (kept.toNNF false) with
  | none => (.empty 0, st)
  | some tgba =>
    let cs := CompiledSpec.of (streettRSpecOfStep tgba (fun _ : Nat => (#[], ∅)) dss)
    let init := TGBAProduct.initialStates tgba initial
    match streettRunM driver cs 0 (expand sys tgba cs) init st with
    | none => (.fallback, st)
    | some (some (anchor, stem), aux, st) =>
      let snap := st.snapshot sys
      let csR := CompiledSpec.of (streettRSpecOfStep tgba snap dss)
      let succs := TGBAProduct.getSuccessorsOfStep tgba snap
      match buildResult csR (memoGraph (witnessMemo aux.witness aux.witnessSuccs) succs) succs
          (csR.spec.regionMarks csR.restrict) init aux.witness aux.witnessOpts anchor stem
          (aux.live.size + aux.dead.size) with
      | .nonEmpty stem loop => (.found stem loop, st)
      | .empty _ => (.fallback, st)
    | some (none, aux, st) =>
      match pruneLoopM driver cs (fun st keep p => keptExpand sys tgba cs st keep p)
          (aux.live.size + aux.dead.size) aux.pending.toList st with
      | none => (.fallback, st)
      | some (none, n, st) => (.empty n, st)
      | some (some (anchor, wit, ws, wopts, C), n, st) =>
        let snap := st.snapshot sys
        let csR := CompiledSpec.of (streettRSpecOfStep tgba snap dss)
        let succs := TGBAProduct.getSuccessorsOfStep tgba snap
        match buildResult (csR.atBits C.regions) (memoGraph (witnessMemo wit ws) (C.graph csR csR.spec))
            succs (csR.spec.regionMarks (C.region csR)) init wit wopts anchor
            ((bfsFindPath aux.dead succs init (· == anchor)).getD [anchor]) n with
        | .nonEmpty stem loop => (.found stem loop, st)
        | .empty _ => (.fallback, st)

def checkBranches (sys : IdSys Nat τ) (dss : List (List (NNF.FairDisjunct Nat))) (initial : List Nat) :
    List (List (List (NNF.FairDisjunct Nat)) × List (NNF Nat)) → Nat → St τ → Outcome × St τ
  | [], explored, st => (.empty explored, st)
  | b :: bs, explored, st =>
    match checkSplit driver sys (keptProperty b.2) (dss ++ b.1) initial st with
    | (.empty n, st) => checkBranches sys dss initial bs (explored + n) st
    | r => r

def check (sys : IdSys Nat τ) (φ : Formula Nat) (initial : List Nat) (table : τ) : Outcome × τ × Nat :=
  let split := hoistFairness (φ.toNNF false).splitConj
  let rehoisted := rehoist split.2
  let (o, st) := checkBranches driver sys (split.1 ++ rehoisted.1) initial (branches rehoisted.2) 0
    ⟨table, 0⟩
  (o, st.table, st.calls)

/-- The interned search returns the same verdict, final table and callback
count. Unfolding the two recursive drivers exposes identical fixed points. -/
theorem check_eq {driver : Driver τ} (eq : driver = reference)
    (sys : IdSys Nat τ) (φ : Formula Nat) (initial : List Nat) (table : τ) :
    check driver sys φ initial table = Lasso.InternNat.check sys φ initial table := by
  subst driver
  rfl'

end Search

section Fairness

variable {σ : Type} [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ]

def checkFair (driver : Driver (IdTable σ))
    (φ : Formula Nat) (initial : List σ) (sysStep : LSys.StepFn Nat σ) (edgeAtom : Nat → Bool) :
    EmptinessResult (σ × Nat) :=
  if pruneApplicableNat edgeAtom φ then
    let (ids, t) := initial.foldl (init := (#[], IdTable.empty)) fun (acc, t) s =>
      let (i, t) := t.intern s
      (acc.push i, t)
    match check driver (internSys sysStep) φ ids.toList t with
    | (.empty n, _, _) => .empty n
    | (.found stem loop, t, _) =>
      match stem.mapM t.decode?, loop.mapM t.decode? with
      | some stem, some loop => .nonEmpty stem loop
      | _, _ => shippedRouted φ initial sysStep edgeAtom
    | (.fallback, _, _) => shippedRouted φ initial sysStep edgeAtom
  else shippedCross φ initial sysStep

/-- Both fallbacks and the projection of the witness through the final
table agree with the shipped checker. -/
theorem checkFair_eq {driver : Driver (IdTable σ)} (eq : driver = reference)
    (φ : Formula Nat) (initial : List σ) (sysStep : LSys.StepFn Nat σ) (edgeAtom : Nat → Bool) :
    checkFair driver φ initial sysStep edgeAtom = Lasso.InternNat.checkFair φ initial sysStep edgeAtom := by
  subst driver
  rfl'

end Fairness

open Veil Veil.LivenessMC

variable {ρ σ κ : Type}

section Route

variable [BEq σ] [Hashable σ] [LawfulBEq σ] [Inhabited σ] [BEq κ] [Hashable κ] {th : ρ}

def route (driver : Driver (IdTable σ))
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (p : LivenessProperty ρ σ κ) : EmptinessResult σ :=
  (GenericLasso.Interned.checkFair driver p.φ sys.initStates (sysStepOf sys p th) p.isEdgeAtom).map
    Prod.fst

theorem route_eq {driver : Driver (IdTable σ)} (eq : driver = reference)
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (p : LivenessProperty ρ σ κ) : route driver sys p = checkRoute .interned sys p := by
  rw [checkRoute_interned, route, checkFair_eq eq]
  rfl

end Route

abbrev Table (m : LassoSpec.Model ρ σ κ) := @IdTable σ m.stateBEq m.stateHash

/-- Use the supplied driver for each property, preserving the model's
instances, assumption checks, property order and stopping rule. -/
def checkWith (m : LassoSpec.Model ρ σ κ) (driver : Driver (Table m))
    (actions : σ → List (κ × σ)) : m.Result :=
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  letI := m.labelBEq
  letI := m.labelHash
  match m.params.violatedAssumptions m.theoryValue with
  | [] => .ok (LassoSpec.Model.checkProperties
      (route (th := m.theoryValue) driver { m.restricted with tr := fun _ s => ⟨actions s, []⟩ })
      m.properties)
  | names => .error names

theorem checkWith_eq (m : LassoSpec.Model ρ σ κ) {driver : Driver (Table m)}
    (eq : driver = reference) (actions : σ → List (κ × σ)) :
    checkWith m driver actions = m.checkWith actions := by
  subst driver
  rfl'

end GenericLasso.Interned
