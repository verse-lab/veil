module

public import Examples.Refinement.Paxos.Consensus
public import Examples.Refinement.Paxos.Voting
public import Examples.Refinement.Paxos.Paxos
public import Examples.Refinement.Paxos.Proof.Paxos
public import Veil.Refinement.Stuttering

/-!
# Paxos refines Voting, and Voting refines Consensus

Lamport's specifications compare the whole sequence of states. At each index
the abstract state may stutter or take one enabled action. The public simulation
and execution theorems use the local port of CSLib. All types, including the
ballot type and quorum system, are parameters.
-/

veil module LectureConsensus

-- Veil's generated verification conditions establish agreement parametrically.
prove_veil_invariant_goal initializer Inv using wp by
  done

prove_veil_invariant_goal Choose Inv using wp by
  done

end LectureConsensus

@[expose] public section
namespace PaxosRefinement.Proof

open Veil CSLib RelationalTransitionSystem Classical

variable {A B V Q : Type} [Inhabited A] [Inhabited B] [Inhabited V] [Inhabited Q]
  [Membership A Q] {num : B → Nat}

theorem paxosInitial {s : Paxos A B V Q num} (h : (paxosSystem A B V Q num).init {} s) :
    PaxosInv s ∧ (votingSystem A B V Q num).init {} (toVoting s) := by
  obtain rfl := (paxosInit _).mp h
  refine ⟨?_, (votingInit _).mpr rfl⟩
  constructor <;> simp [ballotRank]

theorem votingInitial (assumptions : (votingSystem A B V Q num).assumptions {}) {s : Voting A B V Q num}
    (h : (votingSystem A B V Q num).init {} s) : VotingInv s ∧ (consensusSystem V).init {} (toConsensus s) := by
  obtain rfl := (votingInit _).mp h
  refine ⟨⟨by simp, by simp⟩, (consensusInit _).mpr ?_⟩
  apply congrArg LectureConsensus.State.mk
  funext v
  apply Eq.symm
  apply decide_eq_false
  rintro ⟨_, q, hq⟩
  obtain ⟨a, ha, _⟩ := assumptions.1 q q
  exact Bool.noConfusion (hq a ha)

theorem paxosRefinesVoting (h : (paxosSystem A B V Q num).assumptions {}) :
    LTS.IsSimulation ((paxosSystem A B V Q num).stutteringLTS {}) ((votingSystem A B V Q num).stutteringLTS {})
      (fun s t => PaxosInv s ∧ toVoting s = t) :=
  simulation_of_stuttering_steps fun _ inv _ _ step => paxosMatch inv h.2 step

theorem votingRefinesConsensus (h : (votingSystem A B V Q num).assumptions {}) :
    LTS.IsSimulation ((votingSystem A B V Q num).stutteringLTS {}) ((consensusSystem V).stutteringLTS {})
      (fun s t => VotingInv s ∧ toConsensus s = t) := by
  apply simulation_of_stuttering_steps
  intro s inv label t step
  obtain ⟨p, post⟩ := votingPreserves inv h.2 step
  exact ⟨post, votingMatch p post h.1 h.2⟩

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
