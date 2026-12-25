module

public import Examples.LivenessMC.Trivial
public import Contract

/-! The owner picks the Veil instance and the external format before seeing any assembly. -/

@[expose] public section
open LaceSpec
namespace ExampleOwner

#lace_spec model := Live {} {}

/-- The single action has a single Nat-valued successor. Its value travels
in the result register. Input truncation is harmless only if the proof works
for every original Nat, including values larger than 2^64. -/
def format : WordFormat model where
  encode s := BitVec.ofNat 64 s.chosen
  decode result := some ⟨[(Live.Label.choose, { chosen := result.toNat })], []⟩

end ExampleOwner
