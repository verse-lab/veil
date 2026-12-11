module

public import Examples.Refinement.Ring.Refinement
meta import Examples.Refinement.Ring.Refinement

veil module RingConc

-- Check the concrete well-formedness clauses of RingRef.rel alongside single_leader.
/-- info: ✅ No violation (explored 64 states) -/
#guard_msgs in
#model_check interpreted {} { allNodes := [0, 1, 2] }

end RingConc

veil module RingAbs
#gen_executable
end RingAbs

namespace RingRef
open Veil
open scoped RingConc RingAbs

-- On [0, 1, 2], both the identifier and ring orders agree with those on Fin 3.
def concreteRing :=
  letI : LogSwitch := ⟨false⟩
  RingConc.enumerableTransitionSystem { allNodes := [0, 1, 2] }

def abstractRing := RingAbs.enumerableTransitionSystem (Fin 3) {}

/-- The leader and pending-message correspondences from RingRef.rel, evaluated
on the generated executable field representations. -/
def projectRing (s : RingConc.State RingConc.FieldConcreteType) :
    RingAbs.State (RingAbs.FieldConcreteType (Fin 3)) :=
  let leaders := (RingConc.instFieldRepresentation .leader).get s.leader
  let messages := (RingConc.instFieldRepresentation .messages).get s.messages
  let rep := RingAbs.instFieldRepresentation (Fin 3)
  { leader := (rep .leader).setSingle (none, ())
      (fun x => leaders.contains x.val) default
    pending := (rep .pending).setSingle (none, none, ())
      (fun x y => messages.any fun m => m.payload == x.val && m.dst == y.val) default }

/-- info: ✅ No violation (explored 64 states) -/
#guard_msgs in
#check_refinement compiled concreteRing refines abstractRing via {
  states := fun s => [projectRing s]
  actions := .weak observeConcrete observeAbstract
}

end RingRef
