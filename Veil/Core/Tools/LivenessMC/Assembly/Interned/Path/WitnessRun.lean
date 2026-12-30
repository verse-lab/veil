module

public import WitnessDriver

/-! A report invocation finishes at the next edge request or at a final
verdict. The transition from the end of the stem into the cycle, and
the selector call after the last edge, are both internal transitions. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Lasso Stack

structure Output where
  code : W
  phase : W
  x : Walker

namespace Job
variable {σ : Type u} {L : Type w} [BEq σ] [Inhabited σ] (j : Job σ L)

def finish : Walker × Status → Output
  | (x,.invalid) => ⟨0,2,x⟩
  | (x,.ask) => ⟨2,2,x⟩
  | (x,.done) => ⟨if j.validSummary x.tally then 4 else 0,2,x⟩

inductive Stem : Walker × Status → Output → Prop
  | invalid (x) : Stem (x,.invalid) ⟨0,1,x⟩
  | ask (x) : Stem (x,.ask) ⟨1,1,x⟩
  | done {dst} (x) (ne : j.loop ≠ [])
      (next : (j.start 2).Neighbor dst (j.walkAt 2)) :
      Stem (x,.done) (j.finish ((j.start 2).step .init dst))

inductive Invoke : W → Walker → Answer → Output → Prop
  | reject (x a) (bad : j.eligible = false) :
      Invoke 0 x a ⟨0,0,x⟩
  | begin {dst out} (x a) (ok : j.eligible)
      (next : (j.start 1).Neighbor dst (j.walkAt 1))
      (post : j.Stem ((j.start 1).step .init dst) out) :
      Invoke 0 x a out
  | stem {x dst out} (a : Answer) (next : x.Neighbor dst (j.walkAt 1))
      (post : j.Stem (x.step {Answer.init with present := a.present} dst) out) :
      Invoke 1 x a out
  | loop {x dst} (a : Answer) (next : x.Neighbor dst (j.walkAt 2)) :
      Invoke 2 x a (j.finish (x.step a dst))

end Job
end GenericLasso.Interned.Path.Validate
