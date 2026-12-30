module

public import Instance
public import Veil.Core.Tools.LivenessMC.Assembly.Rows
import all Veil.Core.Tools.LivenessMC.Interface
import all Veil.Core.Tools.LivenessMC.LivenessMC
import all Veil.Core.Tools.ModelChecker.Interface
import all Veil.Core.Tools.LivenessMC.Assembly.Expansion
import all Lasso.InternNat.Check
import all Lasso.Fairness.FairPipeline
import all Lasso.Fairness.FairRouter
import all Lasso.Fairness.DisjunctiveHoist
import all Lasso.LTL.Syntax
import all Lasso.LTLtoTGBA.Preprocess.Implication
import all Lasso.LTLtoTGBA.Pipeline
import all Lasso.AbstractSpec.StreettSCC
import all Lasso.LTLtoTGBA.Preprocess.Simplify

/-!
The standalone benchmark checks □ TypeOK using one Streett branch. The
two-state automaton below reads the source label and remembers the first
failure. `paxos_violation` proves its language directly on Veil executions.
`same_language` compares it with Lasso's LTL translator without relying
on any choice of state numbers by that translator.

`paxos_row` relates the kernel outputs to Lasso's exact product expansion
for this automaton, including the updated system ID table. `row_fields`
identifies the per-edge values used by Standalone.c. Memory management,
the C calls and their concrete record layout are outside this theorem.
-/

open Lasso Veil.LivenessMC.Assembly.Rows
namespace PaxosNative.TypeOKMonitor

@[expose] public section

def property : Formula Nat := .always (.atom 0)

def wait : TGBA.Transition Nat := ⟨0, {0}, ∅, ∅⟩
def fail : TGBA.Transition Nat := ⟨1, ∅, {0}, ∅⟩
def seen : TGBA.Transition Nat := ⟨1, ∅, ∅, {0}⟩

def monitor : TGBA Nat where
  states := {0, 1}
  initialStates := {0}
  successors := (∅ : Std.HashMap Nat (Array (TGBA.Transition Nat))).insert 0 #[wait, fail] |>.insert 1 #[seen]
  numAcceptSets := 1

def spec : Spec := CompiledSpec.of (streettRSpecOfStep monitor (fun _ : Nat => (#[], ∅)) [])

/-- The two passes of fairness hoisting leave one ordinary LTL branch. -/
theorem plan : fairPruneSplits property = [([property.toNNF false], [])] := by
  have simple : simplify (property.toNNF false) = property.toNNF false := by
    change simplifyUntil .tt (.nprop (0 : Nat)) = _
    rw [simplifyUntil, synImpl.eq_def]
    rfl
  have h : fairHoist property = ([], [property.toNNF false]) := by
    change rehoist [property.toNNF false] = _
    simp only [rehoist, List.flatMap_cons, List.flatMap_nil, List.append_nil, simple]
    rfl
  rw [fairPruneSplits, h]
  rfl

theorem prune : InternNat.pruneApplicableNat (fun _ => false) property = true := by
  rw [InternNat.pruneApplicableNat, pruneApplicable, plan]
  rfl

theorem kept : (keptProperty [property.toNNF false]).toNNF false = property.toNNF false := by rfl

/-- One acceptance mark, no fairness options and no groups. -/
theorem shape : spec.numMarks = 1 ∧ spec.numOptions = 0 ∧ spec.conjunctStart = #[0] := by
  have h : @flattenOpts (Std.HashSet Nat) #[] = (#[], #[0]) := by
    rw [flattenOpts, flattenAux.eq_def]
    simp
  simp [spec, CompiledSpec.of, CompiledSpec.ofAt, streettRSpecOfStep,
    TGBAProduct.streettRSpecOfStep, hoistedOptions, monitor, h]

theorem initial : TGBAProduct.initialStates monitor [0] = [(0, 0)] := by
  have h : (({0} : Std.HashSet Nat).toList).Perm [0] := by
    simpa using (Std.HashSet.toList_insert_perm (m := (∅ : Std.HashSet Nat)) (k := 0))
  simp only [TGBAProduct.initialStates, monitor, List.perm_singleton.mp h]
  rfl

theorem succ_zero : monitor.getSuccessors 0 = #[wait, fail] := by
  simp only [monitor, TGBA.getSuccessors, Std.HashMap.getElem?_insert]
  rfl

theorem succ_one : monitor.getSuccessors 1 = #[seen] := by
  simp [monitor, TGBA.getSuccessors]

/-- Every accepting run must enter state 1. Conversely, move to state 1
at the first bad source and mark every following edge. -/
theorem language (ξ : OmegaWord Nat) : monitor.toSpec.accepts ξ ↔ ¬ property.satisfies ξ := by
  rw [← Formula.directSatisfies_eq_satisfies]
  simp only [property, Formula.directSatisfies, Lentil.exec.drop, Nat.zero_add]
  constructor
  · rintro ⟨σ, ⟨init, valid⟩, labels, accept⟩ always
    simp only [TGBA.toSpec, TOASpec.runCompatible, TOASpec.isAcceptingRun] at *
    have zero_step (n : Nat) (h : (σ n).1 = 0) : (σ n).2 = wait := by
      have hv := (valid n).1
      rw [h, succ_zero] at hv
      simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hw | hf
      · exact hw
      · exact absurd (always n) ((labels n).2 0 (by simp [hf, fail]))
    have zero (n : Nat) : (σ n).1 = 0 := by
      induction n with
      | zero => exact Eq.symm (by simpa [TGBA.isInitial, monitor] using init)
      | succ n ih => rw [← (valid n).2, zero_step n ih]; rfl
    obtain ⟨n, hn⟩ := accept ⟨0, by decide⟩ 0
    simp [zero_step _ (zero _), wait] at hn
  · intro h
    obtain ⟨n, hn⟩ := Classical.not_forall.mp h
    obtain ⟨k, _, bad, before⟩ := LentilLib.Nat.find_min (p := fun j => ¬ ξ j 0) n hn
    let σ : Lentil.exec (TGBA.Edge Nat) :=
      fun i => if i < k then ⟨0,wait⟩ else if i = k then ⟨0,fail⟩ else ⟨1,seen⟩
    refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [TGBA.toSpec, TGBA.isInitial, monitor, σ]
      split <;> simp_all
    · intro i
      unfold σ
      simp only [TGBA.toSpec]
      split_ifs <;> first | omega | simp [succ_zero, succ_one, wait, fail, seen]
    · intro i
      simp only [TGBA.toSpec, σ]
      split_ifs with hlt heq
      · have : ξ i 0 := Classical.byContradiction (before i hlt)
        simp [wait, this]
      · simp [fail, heq, bad]
      · simp [seen]
    · intro m i
      have hz : m.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ m.isLt)
      refine ⟨k+1, ?_⟩
      simp [TGBA.toSpec, σ, seen, hz, show ¬ i+(k+1) < k by omega, show i+(k+1) ≠ k by omega]

theorem same_language {tgba : TGBA Nat} (h : ltl3ba (property.toNNF false) = some tgba)
    (ξ : OmegaWord Nat) : monitor.toSpec.accepts ξ ↔ tgba.toSpec.accepts ξ :=
  (language ξ).trans (ltl3baFormula_accepts property h ξ).symm

def labels (ok : Bool) : Std.HashSet Nat := if ok then {0} else ∅

def transition (q : Nat) (ok : Bool) : TGBA.Transition Nat :=
  if q = 1 then seen else if ok then wait else fail

theorem compatible (q : Nat) (ok : Bool) (hq : q ≤ 1) :
    (monitor.getSuccessors q).filter (TGBAProduct.transCompatible · (labels ok)) =
      #[transition q ok] := by
  have test (t : TGBA.Transition Nat) :
      TGBAProduct.transCompatible t (labels ok) = true ↔
      (∀ a ∈ t.positiveProps, a ∈ labels ok) ∧ (∀ a ∈ t.negativeProps, a ∉ labels ok) := by
    simp [TGBAProduct.transCompatible, Std.HashSet.all_eq_true_iff_forall_mem,
      ← Bool.not_eq_true, Std.HashSet.any_eq_true_iff_exists_mem]
  apply Array.toList_inj.mp
  rw [Array.toList_filter]
  rcases Nat.eq_zero_or_pos q with h|h
  · subst q
    rw [succ_zero]
    change [wait, fail].filter _ = [transition 0 ok]
    have hw : TGBAProduct.transCompatible wait (labels ok) = ok := by
      rw [Bool.eq_iff_iff, test]; cases ok <;> simp [wait, labels]
    have hf : TGBAProduct.transCompatible fail (labels ok) = !ok := by
      rw [Bool.eq_iff_iff, test]; cases ok <;> simp [fail, labels]
    simp only [List.filter_cons, hw, hf]
    cases ok <;> rfl
  · have : q = 1 := by omega
    subst q
    rw [succ_one]
    simp [transition, test, seen]

def marks (q : Nat) : Std.HashSet Nat :=
  (Std.HashSet.emptyWithCapacity 0).union (if q = 1 then {0} else ∅)

theorem bits (q : Nat) (hq : q ≤ 1) : marksToBitmask (marks q) = q := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_marksToBitmask, Std.HashSet.mem_iff_contains, marks, Std.HashSet.union_eq,
    Std.HashSet.contains_union, Std.HashSet.contains_emptyWithCapacity]
  rcases Nat.eq_zero_or_pos q with h|h
  · subst q; simp
  · have : q = 1 := by omega
    subst q
    rw [show (1 : Nat) = 2^0 from rfl, Nat.testBit_two_pow]
    simp

def unlabelled (ids : Array Nat) : Array (LStep Nat Nat) := ids.map (∅, ·)

def total (ids : Array Nat) (source : Nat) := if ids.isEmpty then #[source] else ids

/-- State 1 is absorbing. The mark belongs to the source property state,
so the transition from state 0 to state 1 still has an empty mark set. -/
def row (source q : Nat) (ok : Bool) (ids : Array Nat) :
    Veil.LivenessMC.Assembly.Rows.Row InternNat.Vertex :=
  let targets := total ids source
  (targets.map (·, (q == 1 || !ok).toNat), Array.replicate targets.size (marks q), #[])

theorem row_fields (source q : Nat) (ok : Bool) (hq : q ≤ 1) (ids : Array Nat)
    (i : Nat) (hi : i < (total ids source).size) :
    let r := row source q ok ids
    r.1[i]? = some ((total ids source)[i], (q == 1 || !ok).toNat) ∧
    r.2.2.getD i 0 = 0 ∧ marksToBitmask (r.2.1.getD i ∅) = q := by
  simp [row, Array.getD_eq_getD_getElem?, hi, bits q hq]

private theorem pure_product (q : Nat) (ok : Bool) (hq : q ≤ 1) (ids : Array Nat) :
    productRow monitor spec q (labels ok) (unlabelled ids) =
      (ids.map (·, (q == 1 || !ok).toNat), Array.replicate ids.size (marks q), #[]) := by
  have empty : (unlabelled ids).all (·.1.isEmpty) = true := by
    simp [unlabelled, Array.all_eq_true]
  simp only [productRow, empty, ite_true, compatible q ok hq, shape.2.1, stateLabelled]
  have target : (transition q ok).target = (q == 1 || !ok).toNat := by
    by_cases h : q = 1
    · simp [transition, h, seen]
    · cases ok <;> simp [transition, h, wait, fail, beq_eq_false_iff_ne.mpr h]
  have mask : (Std.HashSet.emptyWithCapacity 0) ∪ (transition q ok).acceptMarks = marks q := by
    by_cases h : q = 1 <;> cases ok <;> simp [transition, h, marks, wait, seen, fail]
  simp [unlabelled, Array.map_map, Function.comp_def, target, mask]

theorem row_eq {τ : Type} (system : InternNat.IdSys Nat τ) (st st' : InternNat.St τ)
    (source q : Nat) (ok : Bool) (hq : q ≤ 1) (ids : Array Nat)
    (step : st.load system source = ((unlabelled ids, labels ok), st')) :
    pruningRow system monitor spec st (source, q) 0 = (row source q ok ids, st') := by
  have totalized : LSys.totalizeAt (unlabelled ids) source = unlabelled (total ids source) := by
    simp [LSys.totalizeAt, unlabelled, total, Array.isEmpty]
    split <;> simp_all
  rw [pruningRow_eq, pruningRowFast]
  simp [step, totalized, pure_product q ok hq, row]

section Model
variable {σ : Type} [BEq σ] [Hashable σ]

def modelStep (run : σ → Bool × Array σ) : LSys.StepFn Nat σ := fun s =>
  let (ok, children) := run s
  (children.map (∅, ·), labels ok)

def internChildren (t : InternNat.IdTable σ) (children : Array σ) :=
  children.foldl (init := (#[], t)) fun (ids, t) s =>
    let (id, t) := t.intern s
    (ids.push id, t)

/-- Intern all model successors in order, then attach the monitor.
The resulting row and table agree with the fused Lean implementation. -/
theorem interned_row (run : σ → Bool × Array σ) (t : InternNat.IdTable σ) (calls source q : Nat)
    (src : source < t.states.size) (hq : q ≤ 1) :
    let (ok, children) := run t.states[source]
    let (ids, t') := internChildren t children
    pruningRow (InternNat.internSys (modelStep run)) monitor spec ⟨t, calls⟩ (source, q) 0 =
      (row source q ok ids, ⟨t', calls+1⟩) := by
  dsimp only
  apply row_eq _ _ _ _ _ _ hq
  simp only [InternNat.St.load, InternNat.internSys, src, dite_true, modelStep,
    Array.foldl_map' (w := rfl), Array.size_map, internChildren]
  have map := Array.foldl_hom
    (f := fun z : Array Nat × InternNat.IdTable σ => (unlabelled z.1, z.2))
    (g₁ := fun z s => (z.1.push (z.2.intern s).1, (z.2.intern s).2))
    (g₂ := fun z s => (z.1.push (∅, (z.2.intern s).1), (z.2.intern s).2))
    (xs := (run t.states[source]).2) (init := (#[], t)) (by simp [unlabelled])
  simp only [unlabelled, Array.map_empty] at map
  simp only [Array.emptyWithCapacity_eq, map]
  rfl

end Model

open Veil Paxos

variable {a v n : Nat} [NeZero a] [NeZero v]
local notation "S" => PaxosNative.Runtime.State a v n

/-- All four Paxos actions contribute successors. The only proposition
read by the temporal property is the source state's TypeOK. -/
def execute (s : S) : Bool × Array S :=
  (decide (Paxos.TypeOK ({} : PaxosNative.Runtime.Theory a v n) s),
    (((PaxosNative.Runtime.model a v n).tr {} s).successes.map Prod.snd).toArray)

open Veil.LivenessMC

def temporalProperty (a v n : Nat) [NeZero a] [NeZero v] :
    LivenessProperty (PaxosNative.Runtime.Theory a v n) (PaxosNative.Runtime.State a v n)
      (PaxosNative.Runtime.Label a v n) where
  name := `alwaysTypeOK
  atoms := [.state { name := `TypeOK, property := fun th s => Paxos.TypeOK th s }]
  φ := property

theorem step_eq :
    sysStepOf (PaxosNative.Runtime.model a v n) (temporalProperty a v n) {} =
      modelStep execute := by
  funext s
  change (((((PaxosNative.Runtime.model a v n).tr {} s).successes.map
      (fun p => ((∅ : Std.HashSet Nat),p.2))).toArray), labels (execute s).1) = _
  simp [modelStep, execute, Function.comp_def]

theorem paxos_violation (path : Nat → S) :
    monitor.toSpec.accepts (fun i j =>
      j ∈ (sysStepOf (PaxosNative.Runtime.model a v n) (temporalProperty a v n) {} (path i)).2) ↔
      ∃ i, ¬ Paxos.TypeOK ({} : PaxosNative.Runtime.Theory a v n) (path i) := by
  rw [step_eq]
  erw [language, ← Formula.directSatisfies_eq_satisfies]
  have holds (s : S) : 0 ∈ (modelStep execute s).2 ↔
      Paxos.TypeOK ({} : PaxosNative.Runtime.Theory a v n) s := by
    have test (b : Bool) : 0 ∈ labels b ↔ b = true := by cases b <;> simp [labels]
    rw [modelStep, execute]
    exact (test _).trans decide_eq_true_iff
  simp [property, Formula.directSatisfies, Lentil.exec.drop, holds]

/-- The property and effects returned by the standalone ABI determine exactly
the row Lasso requests on the original Veil model, for any current table. -/
def Matches (k : Codec (Fin a) (Fin v)) (s : S) (ok : BitVec 64)
    (changes : List PaxosNative.Row) : Prop :=
  ∀ (t : InternNat.IdTable S) (calls source q : Nat) (src : source < t.states.size),
    t.states[source] = s → q ≤ 1 →
    let children := (changes.map (successor k s)).toArray
    let (ids, next) := internChildren t children
    pruningRow (InternNat.internSys (sysStepOf (PaxosNative.Runtime.model a v n)
      (temporalProperty a v n) {})) monitor spec ⟨t, calls⟩ (source, q) 0 =
      (row source q (ok != 0) ids, ⟨next, calls+1⟩)

theorem paxos_row (k : Codec (Fin a) (Fin v)) (s : S) (ok : BitVec 64)
    (changes : List PaxosNative.Row)
    (hOK : ok ≠ 0 ↔ Paxos.TypeOK ({} : PaxosNative.Runtime.Theory a v n) s)
    (hrow : (PaxosNative.Runtime.model a v n).tr {} s = ⟨decoded k s changes, []⟩) :
    Matches k s ok changes := by
  intro t calls source q src hstate hq
  have eq := interned_row execute t calls source q src hq
  rw [hstate] at eq
  have bit : decide (Paxos.TypeOK ({} : PaxosNative.Runtime.Theory a v n) s) = (ok != 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne, hOK]
  simp only [execute, bit, hrow, decoded, List.map_map, Function.comp_def] at eq
  rw [step_eq]
  exact eq

end
end PaxosNative.TypeOKMonitor
