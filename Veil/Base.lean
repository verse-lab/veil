module

public import Lean.Data.Options
import Lean.Util.Trace

public section
open Lean

/-! # Veil

Veil is a _foundational_ framework for (1) specifying, (2)
implementing, (3) testing, and (4) proving safety (and, in the future,
liveness) properties of state transition systems, with a focus on
distributed protocols.

Veil is embedded in the Lean 4 proof assistant and provides push-button
verification for transition systems and their properties expressed
decidable fragments of first-order logic, with the full power of a
modern higher-order proof assistant available when automation falls
short.

This file serves as the root of the `Veil` library. It provides
definitions, options, and attributes that are used throughout the
framework.
-/

/-! ## Trace classes -/

initialize
  registerTraceClass `veil (inherited := true)
  registerTraceClass `veil.info
  registerTraceClass `veil.warning
  registerTraceClass `veil.debug
  registerTraceClass `veil.desugar
  registerTraceClass `veil.wp
  registerTraceClass `veil.timing
  registerTraceClass `veil.extraction
  -- Performance trace classes (integrate with Lean's profiler)
  registerTraceClass `veil.perf (inherited := true)
  registerTraceClass `veil.perf.elaborator
  registerTraceClass `veil.perf.tactic
  registerTraceClass `veil.perf.extract
  registerTraceClass `veil.perf.smt
  registerTraceClass `veil.perf.definition
  registerTraceClass `veil.perf.discharger

/-! ## Options -/

namespace Veil
/-- Veil does some pretty crazy stuff, so we override some of Lean's defaults
when you open a `veil module`. -/
def veilDefaultOptions : List (Name × DataValue) := [
  -- Helpful when elaborating nested procedures.
  (`maxRecDepth, DataValue.ofNat 1024),
  -- Needed because the model checker produces the code for the transition
  -- system (partly) via typeclass inference.
  (`maxHeartbeats, DataValue.ofNat 500000),
  (`synthInstance.maxSize, DataValue.ofNat 4096),
]

register_option veil.printCounterexamples : Bool := {
  defValue := true
  descr := "Print counterexamples (models) when they are found in `#check_invariants`."
}

register_option veil.unfoldGhostRel : Bool := {
  defValue := true
  descr := "If true, `veil_fol` will unfold ghost relations during \
  simplification. This is the behaviour in Veil 1.0. Otherwise, it \
  will use small-scale axiomatization. This option must be set before `#gen_spec`."
}

register_option veil.desugarTactic : Bool := {
  defValue := false
  descr := "If true, Veil-specific tactics will be desugared and the \
  desugared version will be displayed as a suggestion. \
  Note that the formatting of the desugared version depends on **whether \
  the original tactic is placed in isolation** (i.e., whether the lines \
  it spans contain only whitespace characters other than the tactic itself)."
}


register_option veil.violationIsError : Bool := {
  defValue := true
  descr := "If true, violations found by verification or model checking are \
  logged as errors. If false, they are logged as info messages."
}

register_option veil.warnHybridFields : Bool := {
  defValue := true
  descr := "Warn during state generation when a hybrid field's canonical fallback uses default \
    `Hashable` or `BEq` instances. Disable this if the field is known to stay in the concrete case."
}

register_option veil.extract.shareValueLets : Bool := {
  defValue := true
  descr := "If true (the default), extraction keeps ordinary value `let`s shared \
  in the extracted term instead of zeta-reducing them. Sharing makes the extracted \
  term smaller but costs extraction time, and the compiler's `pullInstances` and \
  `cse` passes run before its first `simp` and recover the sharing anyway. Join \
  points are shared either way; inlining those is exponential in the number of \
  sequential branches and no later pass can undo it."
}

inductive VeilSolver : Type where
  | smt
  | grind
  | grindAndSMT
  | custom

instance : Inhabited VeilSolver := ⟨.smt⟩

instance : ToString VeilSolver where
  toString
    | .smt => "smt"
    | .grind => "grind"
    | .grindAndSMT => "grindAndSMT"
    | .custom => "custom"

instance : Lean.KVMap.Value VeilSolver where
  toDataValue s := toString s
  ofDataValue?
    | .ofString "smt" => some .smt
    | .ofString "grind" => some .grind
    | .ofString "grind+smt" => some .grindAndSMT
    | .ofString "custom" => some .custom
    | _ => none

register_option veil.solver : VeilSolver := {
  defValue := .smt
  descr := "Solver strategy used by `veil_solve`.
   - `smt` uses `veil_smt`
   - `grind` uses Lean's `grind`
   - `grind+smt` tries `grind` first, then falls back to `veil_smt`
   - `custom` uses a user-provided `veil_solve` tactic

  For `custom`, define a macro such as
  ```lean
  macro_rules
  | `(tactic| veil_solve) => `(tactic| <your tactic here>)
  ```"
}

register_option veil.smt.finiteModelFind : Bool := {
  defValue := true
  descr := "If true, the SMT solver will use finite model finding mode (finite-model-find). \
  If you work in a decidable fragment, this will tend to speed things up."
}

register_option veil.smt.trust : Bool := {
  defValue := true
  descr := "If true, `veil_smt` trusts unsat results from the SMT solver. \
  If false, `veil_smt` asks the SMT backend to reconstruct Lean proofs."
}

register_option veil.smt.timeout : Nat := {
  defValue := 60
  descr := "Timeout for the SMT solver in seconds. Default is 60 seconds."
}

register_option veil.smt.backend : String := {
  defValue := "smgmt"
  descr := "The SMT tactic with which `veil_smt` discharges verification conditions:
   - `smgmt` (the default): smgmt's `smgmt`, which always reconstructs a proof checked by the
     kernel (`veil.smt.trust` is ignored); counterexamples come from lean-smt
     (`veil.smt.smgmtCounterexamples`)
   - `lean-smt`: lean-smt's `smt` (trusted unless `veil.smt.trust` is false; reports
     counterexamples of failed VCs).
  Both get `veil.smt.timeout` and Veil's cvc5 options (`veil.smt.finiteModelFind`, …).
  Counterexample models, trace queries (`sat trace`/`unsat trace`) and the synthesizer use
  lean-smt with either backend."
}

register_option veil.smt.smgmtCounterexamples : Bool := {
  defValue := true
  descr := "With `veil.smt.backend \"smgmt\"`: if smgmt does not prove a VC (and its solver did not
  prove it either), ask lean-smt for a counterexample, which Veil then reports. lean-smt's answer
  is only used for the model, never as a proof."
}

/-- Whether `veil_smt` uses smgmt (`veil.smt.backend "smgmt"`). -/
def veilSmtUsesSmgmt (opts : Options) : Bool :=
  veil.smt.backend.get opts == "smgmt"

/-- Whether `veil_smt` trusts the solver: only lean-smt with `veil.smt.trust` (smgmt never
trusts it). -/
def veilSmtTrusted (opts : Options) : Bool :=
  veil.smt.trust.get opts && !veilSmtUsesSmgmt opts

register_option veil.experimental.wpCompact : Bool := {
  defValue := true
  descr := "Experimental. If true, compact generated `wp_local_eq.pred` definitions by sharing duplicated postcondition branches with `letEq` and exposing abstract-state conditionals field-wise."
}

register_option veil.temporal.moduleAtoms : Bool := {
  defValue := false
  descr := "Set by Veil while it elaborates a temporal formula of a module, not meant to be set by hand. \
  If true, the atoms of `[ltl| …]` and `[tlfml| …]` are read against the current module: `⌜ t ⌝` sees its \
  theory and state fields, as an assertion does, and `a` in `Enabled a`, `⟨ a ⟩`, `𝒲ℱ a` and `𝒮ℱ a` is one of \
  its actions, whose parameters left open (as `·`, or by leaving out the trailing arguments) stand for some value."
}

register_option veil.frame : Bool := {
  defValue := true
  descr := "Enable structural frame proofs for weakest-precondition invariant VCs."
}

register_option veil.deferVCGeneration : Bool := {
  defValue := false
  descr := "If true, procedures and actions declared while this option is set do not generate their verification definitions, \
  and `#gen_spec` run while it is set generates no verification conditions, so it also skips the assertion-failure (`doesNotThrow`) checks. \
  The first verification command (e.g. `#check_invariants`) generates the definitions and runs the checks. \
  If the option is turned off within a module, the next declaration or `#gen_spec` first generates the definitions deferred so far. \
  `#model_check`, `#simulate`, and `#temporal_check` need neither."
}

register_option veil.simulate.numTraces : Nat := {
  defValue := 10000
  descr := "Number of simulation traces to attempt, stopping early on a violation or cancellation. Default is 10000."
}

register_option veil.simulate.maxSteps : Nat := {
  defValue := 100
  descr := "Maximum number of action transitions per simulation trace, excluding the initial state. Default is 100."
}

register_option veil.modelChecker.maxStoredBuilds : Nat := {
  defValue := 1
  descr := "Maximum number of compiled builds of `#model_check`, `#simulate`, and `#temporal_check` stored in \
  `.lake/model_checker_builds`; 0 means no limit, so builds are never deleted. When a run ends, \
  cleanup keeps the most recently compiled builds up to this limit, allowing later runs to reuse \
  them. Builds that running checks use are never deleted, even beyond the limit. Cleanup is \
  skipped if another build holds the build lock. The default of 1 retains the latest build."
}

register_option veil.modelChecker.maxStoredCheckers : Nat := {
  defValue := 8
  descr := "Maximum number of model checker binaries built by `#mc_config` stored in \
  `.lake/model_checkers`; 0 means no limit. Each build deletes the least recently built ones \
  beyond this limit. Deleting a binary does not stop a process running it."
}

register_option veil.modelChecker.buildOnly : Bool := {
  defValue := false
  descr := "Build the binary of `#model_check`, `#simulate`, and `#temporal_check` inside a module without running it, \
  whatever mode the command names, and report it and the time of each phase of the build as an \
  info message whose last line is `VEIL_BUILD_ONLY` followed by a JSON object. As for \
  `#mc_config`, the binary is copied to `.lake/model_checkers` \
  (see `veil.modelChecker.maxStoredCheckers`), but the build runs synchronously. For scripts that \
  time the compiled checker outside the elaborator, such as `scripts/bench-model-check.py`; not \
  meant for the editor, where the synchronous build holds up the commands after it."
}

register_option veil.modelChecker.irOnly : Bool := {
  defValue := false
  descr := "Compile the entry point of `#model_check`, `#simulate`, and `#temporal_check` inside a module \
  as a compiled check does, whatever mode the command names, but neither emit C, build, nor run it. \
  Instead, write the compiler IR of the entry point and of the declarations of the current file \
  that it uses, the specializations made for it included, to \
  `.lake/model_checker_ir/<module>/<command>_<position>.ir`, and report it as an info message whose \
  last line is `VEIL_IR_ONLY` followed by a JSON object. Takes precedence over \
  `veil.modelChecker.buildOnly`."
}

end Veil
