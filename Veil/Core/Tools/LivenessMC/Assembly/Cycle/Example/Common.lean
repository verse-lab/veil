import LassoTarget
import Graph
import Eventually

/-!
Rotor uses one row routine for both eventualities. The gate bit records
whether a high phase would satisfy the current property. A saved state
needs only one additional bit because every tick preserves readiness.
-/

open LassoTarget Veil.LivenessMC GenericLasso.Fast GenericLace.Native

namespace Submission

def keys : List W := (List.range 16).map fun i => .ofNat 64 (8+16*i)

def rows : Rows := fun k =>
  if k &&& 128 ≠ 0 then none
  else if k &&& 48 = 48 then some []
  else if k &&& 64 = 0 then some [k ^^^ 16, (k ^^^ 16) + 64]
  else some [(k ^^^ 16) + 128]

/-- Byte limit for the runner's sparse marker arena. -/
def capacity : Nat := 256

private theorem bounds : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < capacity := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  have := List.mem_range.mp hi
  rw [BitVec.toNat_ofNat, capacity]
  omega

theorem storage : capacity ≤ 2^40 ∧ ∀ k ∈ keys, k.toNat < capacity :=
  ⟨by decide, fun k hk => (bounds k hk).2⟩

private theorem aligned : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40 :=
  fun k hk => ⟨(bounds k hk).1, Nat.lt_of_lt_of_le (storage.2 k hk) storage.1⟩

private theorem valid : Valid keys rows := by
  refine ⟨by decide, by decide, ?_, ?_, fun k hk => (aligned k hk).2⟩
  · intro k hk
    have legal : keys.all (fun k => decide (k ≠ 0 ∧ k ≠ 1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp legal k hk)
  · intro k hk xs h
    have closed : keys.all (fun k => let ys := (rows k).getD []
      decide (ys ⊆ keys ∧ ys.length < 2^24)) = true := by decide
    have ok := of_decide_eq_true (List.all_eq_true.mp closed k hk)
    simpa only [h, Option.getD_some] using ok

private def gate (name : Lean.Name) (ready : Bool) : Bool :=
  name == `high || ready

private def code (name : Lean.Name) (s : model.State) : W :=
  8 + (if s.phase then 16 else 0) + (if gate name s.ready then 32 else 0)

def pack (name : Lean.Name) : Phase model.State → W
  | .prefix x => code name x
  | .track z x _ => code name x + 64 + (if z.phase == x.phase then 128 else 0)

/-- Preserve both initial choices, even when their packed keys agree. -/
def roots (name : Lean.Name) : List W :=
  model.restricted.initStates.map fun x => pack name (.prefix x)

private def rotor (name : Lean.Name) : Graph model.State where
  roots := model.restricted.initStates
  succ s := if s.phase && gate name s.ready then #[] else #[⟨!s.phase, s.ready⟩]
  marks _ _ := ∅
  required := 0

private theorem finite : Finite model := by
  let bits := [false, true]
  refine ⟨bits.flatMap (fun x => bits.map fun y => ⟨x, y⟩), ?_⟩
  rintro ⟨x, y⟩ _
  cases x <;> cases y <;> simp [bits]

private abbrev Property := LivenessProperty Rotor.Theory model.State model.Label
private abbrev high := model.properties[0]!
private abbrev readyHigh := model.properties[1]!

private theorem property {p : Property} (hp : p ∈ model.properties) : p = high ∨ p = readyHigh := by
  change p ∈ [high, readyHigh] at hp
  simpa using hp

/-- Check each gate against the state atom elaborated by Veil. -/
private theorem atom {p : Property} (hp : p ∈ model.properties) (s : model.State) :
    (model.labels p s).contains 0 = (s.phase && gate p.name s.ready) := by
  rcases s with ⟨b, r⟩
  rcases property hp with rfl | rfl <;> cases b <;> cases r <;>
    first
    | change (∅ : Std.HashSet Nat).contains 0 = false; simp
    | change ((∅ : Std.HashSet Nat).insert 0).contains 0 = true; simp

private theorem cycle {p : Property} (hp : p ∈ model.properties) :
    model.ViolatingRun p ↔ (rotor p.name).hasCycle := by
  have formula : p.φ = .eventually (.atom 0) := by rcases property hp with rfl | rfl <;> rfl
  have state : p.isEdgeAtom 0 = false := by rcases property hp with rfl | rfl <;> rfl
  have succ : model.avoidingSucc p 0 = (rotor p.name).succ := by
    funext s
    rw [LassoSpec.Model.avoidingSucc, atom hp]
    rfl
  rw [model.violatingRun_eventually_iff p finite 0 formula state, succ]
  rfl

variable (name : Lean.Name)

private theorem tick {s t : model.State} (e : t ∈ (rotor name).succ s) :
    s.ready = t.ready := by
  simp only [rotor] at e
  split at e
  · simp at e
  · rw [Array.mem_singleton.mp e]

private def consistent : Phase model.State → Prop
  | .prefix _ => True
  | .track z x _ => z.ready = x.ready

/-- A phase match while tracking is a return to the whole saved state. -/
private theorem invariant {s : Phase model.State}
    (h : Visits (rotor name).roots (rotor name).succ (rotor name).marks s) :
    consistent s := by
  induction h with
  | root _ => trivial
  | step _ move ih =>
    cases move with
    | skip _ => trivial
    | save e => exact tick name e
    | advance e => exact Eq.trans ih (tick name e)

private theorem implements : Implements (rotor name) (pack name) (roots name) rows := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s _ h
    cases s with
    | «prefix» _ => contradiction
    | track z x _ =>
      have eq : z = x := h.1
      subst z
      rcases x with ⟨a, r⟩
      cases a <;> cases hg : gate name r <;> simp [pack, code, hg] <;> rfl
  · intro s visited notClosed
    have same := invariant name visited
    cases s with
    | «prefix» x =>
      rcases x with ⟨b, r⟩
      cases b <;> cases hg : gate name r <;>
        simp [Graph.children, rotor, pack, code, hg] <;> rfl
    | track z x seen =>
      have ne : z ≠ x := fun eq => notClosed ⟨eq, by intro m hm; simp [rotor] at hm⟩
      rcases z with ⟨a, q⟩
      rcases x with ⟨b, r⟩
      change q = r at same
      subst q
      cases a <;> cases b <;> try contradiction
      all_goals cases hg : gate name r <;>
        simp [Graph.children, rotor, pack, code, hg] <;> rfl

theorem task : GenericLasso.Fast.Task model keys roots rows where
  finite := finite
  assumptions := rfl
  valid := valid
  size := by decide
  aligned := aligned
  member := by
    intro p _ k hk
    obtain ⟨⟨b, r⟩, _, rfl⟩ := List.mem_map.mp hk
    cases b <;> cases hg : gate p.name r <;> simp [pack, code, hg] <;> decide
  small := by
    intro p _
    rw [roots, List.length_map]
    change 2 < 2^24
    decide
  properties := fun p hp => ⟨_, rotor p.name, pack p.name, cycle hp, implements p.name⟩

end Submission
