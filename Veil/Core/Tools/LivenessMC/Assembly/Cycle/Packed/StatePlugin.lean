module

public import Plugin
public import Solution

@[expose] public section

namespace GenericLasso.Packed.Plugin
open GenericLasso.Fast GenericLace.Native Veil.LivenessMC

variable {ρ σ κ : Type}

def vertices (m : LassoSpec.Model ρ σ κ) (code : Lean.Name → σ → Vertex) (x : Vertex) :=
  ∃ p ∈ m.properties, ∃ s, code p.name s = x

def initial (m : LassoSpec.Model ρ σ κ) (code : Lean.Name → σ → Vertex) (name : Lean.Name) :=
  m.restricted.initStates.map fun x => word (code name x) 0 0

variable {m : LassoSpec.Model ρ σ κ} {code : Lean.Name → σ → Vertex}
  {view : W → σ} {next : Adj} {edges : Edges} (h : Plugin m code view next edges)

include h

theorem domain : WellFormed (vertices m code) next where
  positive := by
    rintro _ ⟨p, hp, s, rfl⟩
    obtain ⟨_, _, _, spec⟩ := h.properties p hp
    exact (spec s).1
  small := by
    rintro _ ⟨p, hp, s, rfl⟩
    obtain ⟨_, _, _, spec⟩ := h.properties p hp
    exact (spec s).2.2.1
  targets := by
    rintro _ ⟨p, hp, s, rfl⟩ e he
    obtain ⟨_, _, _, spec⟩ := h.properties p hp
    rw [(spec s).2.2.2] at he
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
    exact ⟨_, 0, ⟨p, hp, t, rfl⟩, rfl⟩

private theorem property (p : LivenessProperty ρ σ κ) (hp : p ∈ m.properties) :
    Compiles m p (initial m code p.name) (rows next) ∧
    ∀ xs k, Path (rows next) (initial m code p.name) xs k → rows next k = none →
      ∃ stem loop, witness view p.name xs = some (stem, loop) ∧ m.Counterexample p stem loop := by
  obtain ⟨i, formula, state, spec⟩ := h.properties p hp
  let g : Graph σ := ⟨m.restricted.initStates, m.avoidingSucc p i, fun _ _ => ∅, 0⟩
  have inj : ∀ x y, code p.name x = code p.name y → x = y := by
    intro x y he
    exact (spec x).2.1.symm.trans ((congrArg (fun v => view (word v 0 0)) he).trans (spec y).2.1)
  have impl : Implements g (pack g (code p.name)) (initial m code p.name) (rows next) := by
    apply refinement g (code p.name) next (Nat.zero_le _) (fun x => (spec x).1) inj
    intro x
    simp only [g, missing_zero]
    exact (spec x).2.2.2
  refine ⟨⟨_, g, _, m.violatingRun_eventually_iff p h.finite i formula state, impl⟩, ?_⟩
  have reads : Reads g (pack g (code p.name)) id (view ∘ current) (fun k => saved k != 0) := by
    constructor
    · intro x _
      exact ⟨by rw [Function.comp_apply, pack, current_word]; exact (spec x).2.1,
        by rw [pack, bne_eq_false_iff_eq, saved_zero]; exact ⟨rfl, rfl⟩⟩
    · intro z x seen _
      exact ⟨by rw [Function.comp_apply, pack, current_word]; exact (spec x).2.1,
        by rw [pack, bne_iff_ne, ne_eq, saved_zero]; exact fun hz => (spec z).1 hz.1⟩
  intro xs k path fail
  exact recover_eventually m p i formula state impl rfl rfl reads path fail

theorem solution : Solution m (vertices m code) (initial m code) view next edges where
  task := {
    finite := h.finite
    assumptions := h.assumptions
    valid := h.domain.valid
    size := size _
    aligned := fun _ hk => ⟨(aligned hk).1,
      Nat.lt_of_lt_of_le (aligned hk).2 (storage (vertices m code)).1⟩
    member := by
      intro p hp k hk
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hk
      exact mem_keys.mpr ⟨_, 0, 0, ⟨p, hp, s, rfl⟩, rfl⟩
    small := by
      intro _ _
      rw [initial, List.length_map]
      exact h.small
    properties := fun p hp => (h.property p hp).1
  }
  decodes := fun p hp => (h.property p hp).2
  agrees := h.domain.provider h.indexed

end GenericLasso.Packed.Plugin
