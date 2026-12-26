module

public import OuterSearch
import all Lasso.SCC.StreettPrune
import all Lasso.AbstractSpec.LassoCheck

/-! A real hit cannot fail validation. We also prove a stronger property
of the witness. If valid identifiers are closed under taking predecessors
and the anchor is valid, every vertex the decoder will read is valid. -/

@[expose] public section

namespace GenericLasso.Interned.Outer.Witness
open Lasso

variable {σ : Type u} {L : Type w} (valid : σ → Prop)
    (succs : σ → Array σ) (pull : ∀ s t, t ∈ succs s → valid t → valid s)

def Accepted : EmptinessResult σ → Prop
  | .empty _ => False
  | .nonEmpty stem loop => (∀ v ∈ stem, valid v) ∧ (∀ v ∈ loop, valid v)

variable [BEq σ] [LawfulBEq σ] [Inhabited σ]

include pull in
private theorem backward {path : List σ} (chain : chainOK succs path)
    (last : valid (path.getLast?.getD default)) : ∀ v ∈ path, valid v := by
  induction path with
  | nil => simp
  | cons v tail ih =>
    cases tail with
    | nil => simpa using last
    | cons w rest =>
      rw [chainOK, Bool.and_eq_true] at chain
      have all := ih chain.2 (by simpa using last)
      intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact pull _ _ (Array.contains_iff_mem.mp chain.1) (all _ List.mem_cons_self)
      · exact all s h

variable [Hashable σ] [LawfulHashable σ]

include pull in
private theorem accepted (cs : CompiledSpec σ L) (graph : σ → Array σ)
    (marks : σ → σ → Std.HashSet Nat) (starts : List σ) (wit : Array σ)
    (opts : Array Nat) (anchor : σ) (stem : List σ) (n : Nat)
    (good : valid anchor) (last : stem.getLast? = some anchor)
    (genuine : ∀ k, buildResult cs graph succs marks starts wit opts anchor stem n ≠ .empty k) :
    Accepted valid (buildResult cs graph succs marks starts wit opts anchor stem n) := by
  unfold buildResult at genuine ⊢
  cases h : witnessCycle cs graph marks wit opts anchor with
  | nil => exact False.elim (genuine n (by rw [h]))
  | cons v rest =>
    rw [h] at genuine
    simp only at genuine ⊢
    split
    · rename_i pass
      obtain ⟨_,_,_,same,wrap,first,second,_⟩ := validLasso_parts ((Bool.and_eq_true _ _).mp pass).1
      have eq := eq_of_beq same
      have head : valid ((v :: rest).head?.getD default) := by
        rw [← eq, last]
        exact good
      have back := pull _ _ (Array.contains_iff_mem.mp wrap) head
      refine ⟨backward valid succs pull first (by simpa [last] using good), ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | inCycle
      · exact good
      exact backward valid succs pull second back _ inCycle
    · rename_i miss
      exact False.elim (genuine n (by rw [ite_eq_right miss]))

variable (spec : RStreettSpec σ L) (marks : σ → σ → Std.HashSet Nat)
  (compat : spec.Compat succs marks)
  (expand : σ → Array σ × Array (Std.HashSet Nat) × Array Nat)
  (coherent : ExpandCoherent succs marks expand) (roots : List σ)
  (bound : ∀ s t, ∀ m ∈ marks s t, m < spec.numMarks)
  (finite : FiniteReach roots succs)

include pull compat coherent bound finite in
theorem direct {anchor : σ} {stem : List σ} {aux : StreettAux σ}
    (pass : streettRun (CompiledSpec.of spec) 0 succs marks expand roots =
      (some (anchor, stem), aux))
    (known : ∀ s ∈ aux.witness, valid s) (n : Nat) :
    Accepted valid (buildResult (CompiledSpec.of spec) succs succs (spec.regionMarks (fun _ => true))
      roots aux.witness aux.witnessOpts anchor stem n) := by
  have wf := CompiledSpec.of_wf spec
  have hit := congrArg Prod.fst pass
  obtain ⟨conn,accept,inside,start,options⟩ :=
    streettRun_found _ 0 wf succs marks expand coherent roots finite
      (anchor:=anchor) (stem:=stem) hit
  rw [pass] at conn accept inside options
  have safe : valid anchor := by
    apply known
    simpa [streettSccHint, ← Array.foldl_toList, mem_foldl_insert] using inside
  apply accepted valid succs pull _ _ _ _ _ _ _ _ n safe (by rw [List.getLast?_eq_some_getLast start.choose, start.choose_spec.2.2])
  intro k
  refine buildResult_ne_empty _ wf succs (fun _ _ h => h)
    (fun s t h => by
      change t ∈ spec.regionSuccs (fun _ => true) s
      rw [compat.succs_top s]
      exact h) _ roots
    (fun s t m hm => bound s t m ((compat.marks_top s t m).mp hm)) n conn
    (accept.mono_marks fun s t m hm => (compat.marks_top s t m).mpr hm) inside start options

include pull compat coherent bound finite in
theorem candidate {anchor : σ} {wit : Array σ} {opts : Array Nat} {C : Candidate σ}
    {aux : StreettAux σ}
    (pass : streettRun (CompiledSpec.of spec) 0 succs marks expand roots = (none, aux))
    (known : ∀ s ∈ aux.dead, valid s)
    {n : Nat} (later : pruneLoop (CompiledSpec.of spec) spec
      (aux.live.size + aux.dead.size) aux.pending.toList = some (some (anchor,wit,opts,C), n)) :
    let cs := CompiledSpec.of spec
    Accepted valid (buildResult (cs.atBits C.regions) (C.graph cs spec) succs
      (spec.regionMarks (C.region cs)) roots wit opts anchor
      ((bfsFindPath aux.dead succs roots (· == anchor)).getD [anchor]) n) := by
  intro cs
  have wf := CompiledSpec.of_wf spec
  have dead : ∀ s, Reachable roots succs s → s ∈ aux.dead := by
    have h := streettRun_none_dead _ wf succs marks expand coherent roots finite (by rw [pass])
    rwa [pass] at h
  have pending : ∀ p ∈ aux.pending, ∀ s ∈ p.states, Reachable roots succs s := by
    have h := streettRun_pending_reachable _ wf 0 succs marks expand coherent roots
    rwa [pass] at h
  obtain ⟨reaches,stem,found,witEq,optsEq⟩ :=
    pruneLoop_found cs wf (Reachable roots succs) _ _ _ later
      (fun p hp s hs => pending p (by simpa using hp) s hs) anchor wit opts C rfl
  simp only [candidateRun] at found witEq optsEq
  obtain ⟨conn,accept,inside,start,options⟩ :=
    streettRun_found (cs.atBits C.regions) C.regions (wf.atBits C.regions) (C.graph cs cs.spec)
      (cs.spec.regionMarks (C.region cs)) (C.expand cs cs.spec) (C.expand_coherent cs cs.spec)
      C.states.toList (finiteReach_sccSuccs _ C.states) found
  rw [streettSccHint, witEq] at conn accept inside
  rw [streettSccHint, witEq, optsEq] at options
  have member : anchor ∈ C.states := by
    obtain ⟨hne,head,chain,last⟩ := start
    have seed : stem.head hne ∈ C.states := by simpa using head
    rcases chain_reaches stem chain hne with eq | path
    · rw [← last, ← eq]
      exact seed
    rw [← last]
    exact path.closed (P := (· ∈ C.states)) seed
      fun _ _ _ h => Std.HashSet.mem_iff_contains.mpr (Array.mem_filter.mp h).2
  obtain ⟨path,eq,start⟩ := bfsFindPath_stem dead (reaches anchor member)
  rw [eq, Option.getD_some]
  apply accepted valid succs pull _ _ _ _ _ _ _ _ n (known _ (dead _ (reaches anchor member)))
    (by rw [List.getLast?_eq_some_getLast start.choose, start.choose_spec.2.2])
  intro k
  exact buildResult_ne_empty _ (wf.atBits C.regions) succs (Candidate.graph_sub compat C)
    (fun _ _ h => (Array.mem_filter.mp h).1) _ roots (regionMarks_lt compat bound _) n
    conn accept inside start options

end GenericLasso.Interned.Outer.Witness
