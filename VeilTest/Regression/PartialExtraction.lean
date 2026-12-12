module

public import Veil

/-!
Partial extraction (`#extract` without `!`), for a choice with no complete candidate list: its
`MultiExtractor.PartialCandidates` lists candidates that satisfy the choice predicate, not every
solution. `#gen_executable` extracts with complete lists only (`#extract!`), so a module with such a
choice runs the command it would run with `#extract` instead, and assembles the transition system as
`#gen_executable` does.

Every `VeilM` pick, `assume` and `require` must extract under partial lists too: a pick over a finite
type (its complete list is a partial one, `PartialCandidates.of_Candidates`) and a pick over `Nat`
with a partial list of its own.
-/

veil module PartialExtraction

individual chosen : Bool
individual stamp : Nat

#gen_state

after_init {
  chosen := false
  stamp := 0
}

action flip {
  let c :| c ≠ chosen
  chosen := c
}

action restamp {
  require chosen
  let t : Nat :| t = stamp + 1
  stamp := t
}

invariant true

#gen_spec

/-- `restamp`'s `t`: the one solution. -/
instance nextStamp (s : Nat) : MultiExtractor.PartialCandidates (fun (t : Nat) => t = s + 1) where
  find _ := [s + 1]
  find_then _ h := by simpa using h

-- `#gen_executable`, with `#extract` in place of `#extract!`.
set_option hygiene false in
run_cmd do
  let mod ← Veil.getCurrentModule
  let repConfigs ← Veil.resolveConcreteRepConfigs mod._concreteRepConfig
  let binders ← mod.assumeInstArgsWithConcreteRepConfig mod.mutableComponents repConfigs
    Veil.ConcreteRepConfig.domainLawfulFieldRepInstances
    Veil.ConcreteRepConfig.codomainLawfulFieldRepInstances
    #[``Repr, ``Veil.Display, ``Veil.Enumeration] #[``Inhabited, ``DecidableEq] false
  Veil.elabVeilCommand (← `(command|
    attribute [local dsimpFieldRepresentationGet, local dsimpFieldRepresentationSet]
      instEnumerationForIteratedProd in
    #extract (borrowArgs := true) log_entry_being Veil.Choice
      injection_begin $binders* [Veil.LogSwitch] injection_end))
  for cmd in ← Veil.Extract.Module.assembleEnumerableTransitionSystem mod do
    Veil.elabVeilCommand cmd

/-- For each result of `act` from `s`: its log, rendered, and the new `chosen` and `stamp`. -/
def run (act : VeilMultiExecM Choice Int Theory (State FieldConcreteType) PUnit)
    (s : State FieldConcreteType) : List (List String × Option (Bool × Nat)) :=
  (act {} s).map fun (log, r) => (log.map toString, match r with
    | .res (.ok _, s) => some (s.chosen, s.stamp)
    | _ => none)

def outcomes : List (List (List String × Option (Bool × Nat))) :=
  letI : LogSwitch := ⟨true⟩
  [run (flip.ext.extracted _ _) { chosen := false, stamp := 0 },
   run (restamp.ext.extracted _ _) { chosen := true, stamp := 4 },
   run (restamp.ext.extracted _ _) { chosen := false, stamp := 4 }]

#guard outcomes == [
  [(["c = true"], some (true, 0))],
  [(["t = 5"], some (true, 5))],
  []]

end PartialExtraction
