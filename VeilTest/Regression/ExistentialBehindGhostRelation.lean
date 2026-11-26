module

public import Veil

-- https://github.com/aman-goel/ivybench/blob/d2c9298fdd099001c71a34bc2e118db6f07d8404/multisig/ivy/multisig-majority.ivy


veil module MultiSigMajority

type validator
type destination
type value
type deadline
type signature
type quorum

relation holding : validator → Bool
relation collect : validator → destination → value → deadline → Bool

relation sig : validator → destination → value → deadline → signature → Bool
relation sig_auth : signature → Bool

relation proposed : validator → destination → value → deadline → Bool
relation paid : validator → destination → value → deadline → Bool
relation cancelled : validator → destination → value → deadline → Bool

relation expired : deadline → Bool

immutable relation member : signature → quorum → Bool

#gen_state
ghost relation chosenAt (Q:quorum) (N:validator) (K:destination) (V:value) (D:deadline) := ∀ S, member S Q -> sig N K V D S
ghost relation chosen (N:validator) (K:destination) (V:value) (D:deadline) := ∃ q, chosenAt q N K V D

assumption ∀ (q1 q2 : quorum), ∃ (s : signature), member s q1 ∧ member s q2

after_init {
  holding N := true;
  collect N K V D := false;

  proposed N K V D := false;
  paid N K V D := false;
  cancelled N K V D := false;

  sig N K V D S := false
}


action pay (n: validator) (k: destination) (v: value) (d: deadline) {
  require collect n k v d;
  require ¬ expired d;
  require chosen n k v d;

  paid n k v d := true;
  holding n := true;
  collect n k v d := false
}

safety [cancelled_after_deadline] cancelled N K V D → expired D
safety [paid_if_enough_sigs] paid N K V D → (∃ q, ∀ s, (member s q) → (sig N K V D s ∧ sig_auth s))
safety [paid_imp_proposed] paid N K V D → proposed N K V D

invariant [ic3po_global2] collect V1 D1 V2 D2 → proposed V1 D1 V2 D2
invariant [ic3po_global3] sig V1 D1 V2 D2 S1 → sig_auth S1

#gen_spec

#guard_msgs in
prove_veil_invariant_goal pay paid_imp_proposed using tr by
  -- Unveil expands the ghost relation. Put the existential behind a definition
  -- again so that `veil_destruct` has to reduce its type.
  let hasQuorum := ∃ q : quorum, ∀ s, th.member s q = true → st.sig n k v d s = true
  have hchosen : hasQuorum := htr.2.2.1
  veil_destruct only [Exists]
  -- The proof does not need the existential, so check that it was destructed.
  guard_hyp q : quorum
  grind

end MultiSigMajority
