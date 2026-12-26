module

public import Lasso.InternNat.Check
import all Lasso.Product
import all Lasso.InternNat.Check

/-!
The pruning search asks for the product of system steps and property
transitions. When no step carries edge atoms, every step reads the same
state label. Filter the property transitions once for that label. A single
match needs neither a table of target marks nor a singleton array per step.

The compiler rewrite below applies only to the assembly adapter. The
specification remains Lasso's original expansion, including rechecks.
-/

public section

namespace Veil.LivenessMC.Assembly.Rows
open Lasso
open Lasso.InternNat (Vertex)

abbrev Row (V : Type) := Array V × Array (Std.HashSet Nat) × Array Nat
abbrev Spec := CompiledSpec Vertex (Std.HashSet Nat)

open TGBAProduct

private abbrev Steps := Array (LStep Nat Nat)
private abbrev Transitions := Array (TGBA.Transition Nat)

/-- Compatible transitions may share a target. Preserve all destinations in
order and attach the union of the marks for each target to every occurrence. -/
private def groupByTarget (ts : Transitions) (ss : Steps) :
    Array Vertex × Array (Std.HashSet Nat) :=
  let targets := ss.flatMap fun s => ts.map fun t => (s.2, t.target)
  let marks := ts.foldl (init := (∅ : Std.HashMap Nat (Std.HashSet Nat))) fun m t =>
    m.insert t.target ((m.getD t.target (Std.HashSet.emptyWithCapacity 0)).union t.acceptMarks)
  (targets, targets.map fun dst => marks.getD dst.2 (Std.HashSet.emptyWithCapacity 0))

private def stateLabelled (ts : Transitions) (ss : Steps) :
    Array Vertex × Array (Std.HashSet Nat) :=
  if h : ts.size = 1 then
    let t := ts[0]
    (ss.map fun s => (s.2, t.target),
      Array.replicate ss.size ((Std.HashSet.emptyWithCapacity 0).union t.acceptMarks))
  else if ts.isEmpty then (#[], #[])
  else groupByTarget ts ss

private theorem stateLabelled_eq (ts : Transitions) (ss : Steps) :
    stateLabelled ts ss = groupByTarget ts ss := by
  unfold stateLabelled
  split
  · rename_i h
    obtain ⟨t, rfl⟩ := Array.size_eq_one_iff.mp h
    have e : (ss.flatMap fun s => #[(s.2, t.target)]) = ss.map fun s => (s.2, t.target) := by
      apply Array.toList_inj.mp
      simp [List.map_eq_flatMap]
    simp [groupByTarget, e, Std.HashMap.getD_insert, Array.map_map, Function.comp_def]
    exact Array.map_const.symm
  split
  · rename_i h
    simp [Array.isEmpty_iff.mp h, groupByTarget]
  · rfl

private def productRow (tgba : TGBA Nat) (cs : Spec) (q : Nat) (base : Std.HashSet Nat)
    (ss : Steps) : Row Vertex :=
  if ss.all (·.1.isEmpty) then
    let ts := (tgba.getSuccessors q).filter fun t => transCompatible t base
    let (out, marks) := stateLabelled ts ss
    (out, marks, if cs.numOptions == 0 then #[] else Array.replicate out.size (cs.letterBits base))
  else fusedExpandWithOpts tgba cs q base ss

variable {τ : Type}

/-- The row requested by the assembly search. A nonzero restriction
selects the same fairness recheck as the interned Lean checker. -/
@[expose] def pruningRow (sys : InternNat.IdSys Nat τ) (tgba : TGBA Nat) (cs : Spec)
    (st : InternNat.St τ) (v : Vertex) (bits : Nat) : Row Vertex × InternNat.St τ :=
  if bits == 0 then
    let (e, next) := InternNat.expand sys tgba cs st v
    (e.val, next)
  else InternNat.keptExpand sys tgba cs st (cs.atBits bits).restrict v

/-- Load the system once, then use the shared label when possible.
Edge-labelled steps use Lasso's existing fused expansion. -/
def pruningRowFast (sys : InternNat.IdSys Nat τ) (tgba : TGBA Nat) (cs : Spec)
    (st : InternNat.St τ) (v : Vertex) (bits : Nat) : Row Vertex × InternNat.St τ :=
  let ((steps, base), st) := st.load sys v.1
  let ss := LSys.totalizeAt steps v.1
  let kept := if bits == 0 then ss else keptStepsFrom base ss (cs.atBits bits).restrict
  (productRow tgba cs v.2 base kept, st)

/-- Both the complete ordered row and the updated interning state agree. -/
@[csimp] theorem pruningRow_eq : @pruningRow = @pruningRowFast := by
  funext τ sys tgba cs st v bits
  unfold pruningRow pruningRowFast
  split <;>
    simp only [InternNat.expand, InternNat.keptExpand, expandWithOptsOfStep,
      keptExpandWithOptsOfStep, productRow, stateLabelled_eq, groupByTarget, genMarksFromShared,
      marksTableGen, succsFrom, optBitsFor, Array.foldl_filter, marksByTarget, *] <;>
    split <;> simp_all

end Veil.LivenessMC.Assembly.Rows
