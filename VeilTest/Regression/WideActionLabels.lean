module

public import Veil

/-! Exercise `#gen_spec` with enough action labels to exceed proof search limits.
This covers both `Label.cases` and the `FinEncodableInjOnly` derivation. -/

veil module WideActionLabels

type node
relation r (n : node) : Bool

#gen_state

after_init { r N := false }

action a0 { r N := false }
action a1 (n : node) { r n := true }
action a2 (n : node) { r n := true }
action a3 (n : node) { r n := true }
action a4 (n : node) { r n := true }
action a5 (n : node) { r n := true }
action a6 (n : node) { r n := true }
action a7 (n : node) { r n := true }
action a8 (n : node) { r n := true }
action a9 (n : node) { r n := true }
action a10 (n : node) { r n := true }
action a11 (n : node) { r n := true }
action a12 (n : node) { r n := true }
action a13 (n : node) { r n := true }
action a14 (n : node) { r n := true }
action a15 (n : node) { r n := true }
action a16 (n : node) { r n := true }
action a17 (n : node) { r n := true }
action a18 (n : node) { r n := true }
action a19 (n : node) { r n := true }
action a20 (n : node) { r n := true }
action a21 (n : node) { r n := true }
action a22 (n : node) { r n := true }
action a23 (n : node) { r n := true }
action a24 (n : node) { r n := true }
action a25 (n : node) { r n := true }
action a26 (n : node) { r n := true }
action a27 (n : node) { r n := true }
action a28 (n : node) { r n := true }
action a29 (n : node) { r n := true }
action a30 (n : node) { r n := true }
action a31 (n : node) { r n := true }
action a32 (n : node) { r n := true }
action a33 (n : node) { r n := true }
action a34 (n : node) { r n := true }
action a35 (n : node) { r n := true }
action a36 (n : node) { r n := true }
action a37 (n : node) { r n := true }
action a38 (n : node) { r n := true }
action a39 (n : node) { r n := true }
action a40 (n : node) { r n := true }
action a41 (n : node) { r n := true }
action a42 (n : node) { r n := true }
action a43 (n : node) { r n := true }
action a44 (n : node) { r n := true }
action a45 (n : node) { r n := true }
action a46 (n : node) { r n := true }
action a47 (n : node) { r n := true }
action a48 (n : node) { r n := true }
action a49 (n : node) { r n := true }
action a50 (n : node) { r n := true }
action a51 (n : node) { r n := true }
action a52 (n : node) { r n := true }
action a53 (n : node) { r n := true }
action a54 (n : node) { r n := true }
action a55 (n : node) { r n := true }
action a56 (n : node) { r n := true }
action a57 (n : node) { r n := true }
action a58 (n : node) { r n := true }
action a59 (n : node) { r n := true }
action a60 (n : node) { r n := true }
action a61 (n : node) { r n := true }
action a62 (n : node) { r n := true }
action a63 (x : node) (y : node) { r x := false; r y := true }

invariant [trivial] True

#guard_msgs in
#gen_spec

-- Action tags preserve the declaration order even when constructors have different arities.
example : (Veil.Enumeration.allValues (α := ActionTag_IndT)).take 2 = [.a0, .a1] := rfl

-- Both directions construct witnesses and select disjuncts constructively.
/-- info: 'WideActionLabels.Label.cases' does not depend on any axioms -/
#guard_msgs in
#print axioms Label.cases

end WideActionLabels
