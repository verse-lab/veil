module

public import Lace
public meta import Lace

public meta section

/-! What a normal result guarantees. If the view is injective on the reachable states, no reachable
state has a violation, and the callback of the search can return the proof. If it is not, a
collision can hide a reachable violation. -/

open Lace

namespace ModelCheckNormalResult

/-- The sequential search, and the parallel one with several workers from the first round on. -/
def configs : List (Option ParallelConfig) :=
  [none, some { numSubTasks := 3, thresholdToParallel := 1 }]

/-! ### An injective view -/

namespace Exact

/-- The view is the state itself. -/
instance fingerprint : StateFingerprint Nat Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := s

/-- A counter modulo `n`. Only the state `7` has a violation, and it is reachable iff `7 < n`. -/
def counter (n : Nat) : System Nat Unit String where
  initStates := [0]
  expand s := ⟨[((), (s + 1) % n)], if s = 7 then ["seven"] else []⟩

/-- Search `sys`, and return what a normal result proves, or else the state with a violation. -/
def search (sys : System Nat Unit String) (cfg : Option ParallelConfig) :
    IO (Except (Option Nat) (PLift (∀ s, sys.reachable s → (sys.expand s).violations = []))) :=
  findReachableThen (σₕ := Nat) (ShardOf := fun V => Std.HashMap Nat V) (monitor := {}) sys cfg fun
    | .normal _, sound => pure (.ok ⟨sound fun _ _ _ _ h => h⟩)
    | .foundViolation _ _ t, _ => pure (.error (some t.lastState))
    | _, _ => pure (.error none)

#eval do
  for cfg in configs do
    unless (← search (counter 5) cfg) matches .ok _ do
      throw (IO.userError s!"{repr cfg}: no proof for the counter modulo 5")
    unless (← search (counter 9) cfg) matches .error (some 7) do
      throw (IO.userError s!"{repr cfg}: the counter modulo 9 has a violation at 7")

end Exact

/-! ### A collision that hides a violation -/

namespace Collision

inductive State where
  | initial | good | bad
deriving DecidableEq

/-- `good` and `bad` collide. -/
instance fingerprint : StateFingerprint State Bool where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view
    | .initial => false
    | _ => true

def sys : System State Unit String where
  initStates := [.initial]
  expand
    | .initial => ⟨[((), .good), ((), .bad)], []⟩
    | .good => ⟨[], []⟩
    | .bad => ⟨[], ["bad"]⟩

theorem good_reachable : sys.reachable .good :=
  .step (sys := sys) (l := ()) .initial .good (.init _ (by simp [sys])) (by simp [sys])

theorem bad_reachable : sys.reachable .bad :=
  .step (sys := sys) (l := ()) .initial .bad (.init _ (by simp [sys])) (by simp [sys])

-- So the premise of the guarantee fails, and so does its conclusion.
example : ¬ Lace.Function.InjectiveOn fingerprint.view sys.reachable :=
  fun h => absurd (h good_reachable bad_reachable rfl) (by decide)

example : ¬ ∀ s, sys.reachable s → (sys.expand s).violations = [] :=
  fun h => absurd (h _ bad_reachable) (by simp [sys])

-- The search drops `bad`, the second state with its fingerprint, and ends normally.
#eval do
  for cfg in configs do
    let result ← findReachableThen (m := IO) (σₕ := Bool) (ShardOf := fun V => Std.HashMap Bool V)
      (monitor := {}) sys cfg fun result _ => pure result
    unless result matches .normal 2 do
      throw (IO.userError s!"{repr cfg}: expected a normal result with 2 states")

end Collision

end ModelCheckNormalResult
