module

public import TypeOKMonitor
import all Veil.Core.Tools.LivenessMC.LivenessMC

@[expose] public section
namespace PaxosNative.Runtime
open Veil Paxos Veil.LivenessMC Lasso

variable (a v n : Nat) [NeZero a] [NeZero v]
local notation "sys" => PaxosNative.Runtime.model a v n
local notation "P" => LivenessProperty (PaxosNative.Runtime.Theory a v n)
    (PaxosNative.Runtime.State a v n) (PaxosNative.Runtime.Label a v n)

/-- Veil's finite state instances supply a proof witness only. The native
checker discovers states during search and never evaluates allValues. -/
theorem finiteReach (p : P) :
    FiniteReach (sys).initStates (LSys.targets (sysStepsLabelled sys (edgeLabelling p))) :=
  FiniteReach.of_forall_mem Enumeration.allValues Enumeration.complete

local notation "S" => PaxosNative.Runtime.State a v n
local notation "prop" => TypeOKMonitor.temporalProperty a v n
local notation "th" => ({} : PaxosNative.Runtime.Theory a v n)

private theorem unlabelled :
    sysStepsLabelled sys (edgeLabelling prop) = LSys.unlabelled (sysSucc sys) := by
  funext s
  have h := congrArg Prod.fst (congrFun (TypeOKMonitor.step_eq (a := a) (v := v) (n := n)) s)
  rw [sysStepOf_eq] at h
  exact h

private theorem path_iff (path : Nat → S) :
    Formula.directSatisfies (fun i j => j ∈ sysLabelOf sys prop th (path i)) (prop).φ ↔
      ∀ i, Paxos.TypeOK th (path i) := by
  have h := TypeOKMonitor.paxos_violation path
  rw [sysStepOf_eq] at h
  erw [TypeOKMonitor.language, ← Formula.directSatisfies_eq_satisfies, ← Classical.not_forall] at h
  exact ⟨fun h₁ => Classical.byContradiction fun hn => h.mpr hn h₁,
    fun h₂ => Classical.byContradiction fun hn => h.mp hn h₂⟩

/-- On success every state along every run satisfies the original Veil invariant. -/
theorem typeOK_of_empty {count : Nat} (h : checkFairInterned sys prop = .empty count) :
    ∀ path : Nat → S, Sys.IsRun (sysSucc sys) (sys).initStates path →
      ∀ i, Paxos.TypeOK th (path i) := by
  intro path run
  have valid := checkFairInterned_empty_unsat sys prop (finiteReach a v n prop) h (LSys.ofRun path)
  rw [unlabelled, LSys.valuation_ofRun] at valid
  exact (path_iff a v n path).mp (valid (LSys.toSpec_isRun_ofRun run))

/-- A returned stem and loop identify an actual run with some bad state. -/
theorem violation_of_nonempty {stem loop : List (S × Nat)}
    (h : checkFairInterned sys prop = .nonEmpty stem loop) :
    ∃ path : Nat → S, Sys.IsRun (sysSucc sys) (sys).initStates path ∧
      (∃ i, ¬ Paxos.TypeOK th (path i)) ∧
      ∀ i, lassoAt (stem.map Prod.fst) (loop.tail.map Prod.fst) i = some (path i) := by
  obtain ⟨run, valid, bad, witness⟩ :=
    checkFairInterned_nonEmpty_sat sys prop (finiteReach a v n prop) h
  rw [unlabelled] at valid
  rw [LSys.valuation_unlabelled valid] at bad
  exact ⟨fun i => (run i).1, LSys.isRun_of_toSpec_unlabelled valid,
    Classical.not_forall.mp (mt (path_iff a v n _).mpr bad), witness⟩

end PaxosNative.Runtime
