module

public import Veil

-- `veil.smt.backend "smgmt"` (the default) discharges `veil_smt` goals with smgmt's `smgmt`, which
-- always reconstructs a kernel-checked proof: `veil.smt.trust` does not apply to it.
public theorem viaSmgmt (α : Type) (p : α → Prop) (a b : α) (h : p a) (hab : a = b) : p b := by
  set_option veil.smt.trust true in
  veil_smt

-- (no `sorryAx`, no `Smgmt.smtTrusted`)
/-- info: 'viaSmgmt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms viaSmgmt

-- A goal smgmt cannot prove fails with smgmt's error; Veil does not fall back to lean-smt.
/--
error: smt: solver returned `sat` (the goal may be false, or more lemmas are needed)
-/
#guard_msgs in
example (α : Type) (p : α → Prop) (a : α) : p a := by
  veil_smt

-- `veil.smt.backend "lean-smt"` uses lean-smt's `smt` (trusted by default).
example (α : Type) (p : α → Prop) (a b : α) (h : p a) (hab : a = b) : p b := by
  set_option veil.smt.backend "lean-smt" in
  set_option veil.smt.trust false in
  veil_smt

veil module SmtBackend

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true;
}

invariant ¬ flag

#gen_spec

-- Symbolic traces need lean-smt's models, so they use lean-smt with either backend.
/--
info: ✅ Satisfying trace found
  State 0 (via init):
    flag = false
-/
#guard_msgs in
sat trace { }

/-- error: No satisfying trace exists -/
#guard_msgs in
sat trace {
  assert False
}

end SmtBackend
