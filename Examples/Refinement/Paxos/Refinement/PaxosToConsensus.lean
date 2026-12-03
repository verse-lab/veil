module

public import Examples.Refinement.Paxos.Refinement.PaxosToVoting
public import Examples.Refinement.Paxos.Refinement.VotingToConsensus

/-!
# Paxos refines Voting, and Voting refines Consensus

Lamport's specifications compare the whole sequence of states. At each index
the abstract state may stutter or take one enabled action. The public simulation
and execution theorems use the local port of CSLib. All types, including the
ballot type and quorum system, are parameters.
-/

@[expose] public section
namespace PaxosRefinement.Proof

open Veil CSLib RelationalTransitionSystem Classical

variable {A B V Q : Type} [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
  [Membership A Q] {num : B → Nat}

/-- Composition uses the intermediate Voting state as its witness. -/
theorem paxosRefinesConsensus (h : (paxosSystem A B V Q num).assumptions {}) :
    LTS.IsSimulation ((paxosSystem A B V Q num).stutteringLTS {}) ((consensusSystem V).stutteringLTS {})
      (CSLib.Relation.Comp (fun s t => PaxosInv s ∧ toVoting s = t)
        (fun s t => VotingInv s ∧ toConsensus s = t)) :=
  LTS.IsSimulation.comp _ _ (paxosRefinesVoting h) (votingRefinesConsensus h)

/-- Every initialized Paxos behavior yields an initialized Consensus behavior
by first projecting 2b messages to votes and then votes to quorum decisions. -/
theorem paxosBehaviorRefinesConsensus (h : (paxosSystem A B V Q num).assumptions {})
    (ss : ωSequence (Paxos A B V Q num)) (labels : ωSequence Unit) (hi : (paxosSystem A B V Q num).init {} (ss 0))
    (run : ((paxosSystem A B V Q num).stutteringLTS {}).OmegaExecution ss labels) :
    (consensusSystem V).init {} (toConsensus (toVoting (ss 0))) ∧ ((consensusSystem V).stutteringLTS {}).OmegaExecution
      ⟨fun i => toConsensus (toVoting (ss i))⟩ labels := by
  obtain ⟨hv, runV⟩ := map_stuttering_execution (fun _ => paxosInitial)
    (paxosRefinesVoting h) ss labels hi run
  exact map_stuttering_execution (fun _ => votingInitial h) (votingRefinesConsensus h) _ labels hv runV

end PaxosRefinement.Proof

-- Exercise the exported proof, including the obligations it uses transitively.
run_cmd do
  let axioms ← Lean.collectAxioms `PaxosRefinement.Proof.paxosBehaviorRefinesConsensus
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in PaxosRefinement.Proof.paxosBehaviorRefinesConsensus: {ax}"
