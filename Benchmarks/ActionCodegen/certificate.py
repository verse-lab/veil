"""Internal certificates for the optional mask compiler. See Contract.lean for arbitrary programs."""
from reference import _codec


def layout(backend):
    # The proof holds for every valid layout. Supply one abstract placement too
    # so a malformed candidate (e.g. duplicate labels) cannot pass vacuously.
    return f"""theorem layout{backend} (g v w b : W) :
    Nonempty (WellFormedLayout (ActionCodegen.{backend}.prog g v w b)) := by
  exact ⟨{{ start := 0, instrSize := fun _ => 4, instrSize_pos := fun _ => by decide,
            no_overflow := by simp [ActionCodegen.{backend}.prog, Kraken.Program.size, List.mapIdx,
              List.mapIdx.go, Kraken.Layout.size],
            unique_labels := by simp [ActionCodegen.{backend}.prog, Kraken.Program.labels] }}⟩
"""


def certificate(model, case, arch, *, prove=True, bodies=None, short_bodies=None):
    module, ns, system = case
    isa, abi = {"X64": ("X64", "SysV"), "Arm64": ("AArch64", "AAPCS64")}[arch]
    short = arch == "X64" and model["width"] <= 31
    code = [f"  (labels[{r['label']}]' (by decide), ⟨{r['g']}, {r['v']}, {r['w']}, {r['b']}⟩)"
            for r in model["rules"]]
    literals = ",\n".join(code)
    return f"""import {module}
import Search
import Bytes
import {arch}
{"import ShortX64" if short else ""}

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete
open ActionCodegen {ns}
open Kraken (WellFormedLayout)
open Kraken.{isa} Kraken.{isa}.{abi} Kraken.{isa}.Stack

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
namespace Generated
local instance : LogSwitch := ⟨false⟩

abbrev SystemOf (ρ σ κ : Type) (th : ρ) :=
  EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th
variable {{ρ σ κ : Type}} {{th : ρ}}
abbrev stateOf (_ : SystemOf ρ σ κ th) := σ
abbrev theoryOf (_ : SystemOf ρ σ κ th) := ρ
abbrev labelOf (_ : SystemOf ρ σ κ th) := κ
def veilTransitions (z : SystemOf ρ σ κ th) := z.tr th
def restrict (z : SystemOf ρ σ κ th) (params : SearchParameters ρ σ) :=
  restrictSystemByStateConstraints z params th
def trim (z : SystemOf ρ σ κ th) (params : SearchParameters ρ σ)
    (tr : σ → Transitions κ Int σ) :=
  veilTransitions (restrict (th := th) {{ z with tr := fun _ => tr }} params)
def labelsOf [Enumeration κ] (_ : SystemOf ρ σ κ th) : List κ := Enumeration.allValues

def sys := {system}
abbrev S := stateOf sys
abbrev L := labelOf sys
def labels := labelsOf sys
{_codec(model)}

abbrev W := BitVec 64
def input (s : S) : W := BitVec.ofNat 64 (pack s)

-- The optimizer cannot change the observations, order, or calling convention.
def krakenCallReturns (p : Program) (x y : W) : Prop :=
  Nonempty (WellFormedLayout p) ∧
  ∃ h : "action_step" ∈ Kraken.Program.labels p, ∀ [WellFormedLayout p] (R : Mem 64 → Prop) (ra : Int64),
    CallSpec p "action_step" ra
      (fun t => {abi}.Call 0 R ra t ∧ ArgU64 t x)
      (fun t u => {abi}.Ret 0 R ra t u ∧ RetU64 u y) h

/-- Each program gets the same packed input. Each must return the word at
its position in the output list and preserve the label and calling convention. -/
def krakenCallsReturn (x : W) : List (L × Program) → List (L × W) → Prop
  | [], [] => True
  | (a,p)::ps, (b,y)::ys => a = b ∧ krakenCallReturns p x y ∧ krakenCallsReturn x ps ys
  | _, _ => False

def decode (ys : List (L × W)) : Transitions L Int S :=
  ⟨ys.filterMap (fun (l,y) =>
    if y == 0xffffffffffffffff then none else some (l, unpack y.toNat)), []⟩

def canonical (ys : List (L × W)) : Bool :=
  ys.all fun (_, y) => y == 0xffffffffffffffff || input (unpack y.toNat) == y

def LeafActionGoal (candidate : List (L × Program)) : Prop :=
  ∃ outputs : S → List (L × W), ∀ s,
    krakenCallsReturn (input s) candidate (outputs s) ∧
    decode (outputs s) = veilTransitions sys s ∧ canonical (outputs s) = true

-- Internal replacement test for this compiler’s ordered scalar leaves.
abbrev Context := SequentialSearchContext S L Nat (LabelVector L)
abbrev Params := SearchParameters (theoryOf sys) S
def reference (params : Params) (fuel : Nat) : Context :=
  let z := restrict sys params
  Search.run z params (veilTransitions z) fuel

def LeafSearchGoal (candidate : List (L × Program)) : Prop :=
    ∃ outputs : S → List (L × W),
    (∀ s, krakenCallsReturn (input s) candidate (outputs s) ∧ canonical (outputs s) = true) ∧
    ∀ (params : Params) (fuel : Nat),
      Search.run (restrict sys params) params (trim sys params (fun s => decode (outputs s))) fuel =
        reference params fuel

theorem action_equivalence_preserves_lace_search {{candidate}} (h : LeafActionGoal candidate) :
    LeafSearchGoal candidate := by
  obtain ⟨outputs, h⟩ := h
  refine ⟨outputs, fun s => ⟨(h s).1, (h s).2.2⟩, fun params fuel => ?_⟩
  apply Search.run_eq
  intro s _
  have hs : (fun t => decode (outputs t)) = veilTransitions sys := funext fun t => (h t).2.1
  rw [hs]
  unfold trim veilTransitions restrict restrictSystemByStateConstraints
  split <;> rfl

-- The candidate starts here. The specification above is independent of it.
structure Masks where
  g : W
  v : W
  w : W
  b : W

def rules : List (L × Masks) := [
{literals}]

def emit (r : L × Masks) := (r.1, ActionCodegen.{arch}.prog r.2.g r.2.v r.2.w r.2.b)
def evalRule (x : W) (r : L × Masks) := (r.1, step r.2.g r.2.v r.2.w r.2.b x)
def candidate := rules.map emit
/-- Pure Lean evaluation of the ordered rules. Disabled rules return all ones. -/
def ruleOutputs (s : S) := rules.map (evalRule (input s))

{layout(arch)}
/-- The {arch} programs implement the guarded updates on every 64-bit input. -/
theorem {arch.lower()}_calls_return_rule_outputs (rs : List (L × Masks)) (x : W) :
    krakenCallsReturn x (rs.map emit) (rs.map (evalRule x)) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨rfl, ⟨layout{arch} _ _ _ _, by exact .head _, fun R ra =>
      ActionCodegen.{arch}.correct r.2.g r.2.v r.2.w r.2.b x R ra⟩, ih⟩

""" + (proof(model, arch) if prove else "") + (linked(arch, bodies, prove) if bodies else "") + (
        alternative(short_bodies, prove) if short else "") + "\nend Generated\n"


def alternative(bodies, prove):
    text = layout("ShortX64") + """
-- A second implementation of the same rules using sign-extended immediates.
abbrev fitsSignedImm32 (m : Masks) : Prop :=
  m.g.toNat < 2^31 ∧ m.v.toNat < 2^31 ∧ m.w.toNat < 2^31 ∧ m.b.toNat < 2^31

def emitImmediateX64 (r : L × Masks) := (r.1, ShortX64.prog r.2.g r.2.v r.2.w r.2.b)

/-- Machine code to rules. For any rule list whose constants fit, each x86-64
function using immediate operands returns the word computed by evalRule on the same input x.
This proof uses the Kraken SysV call specification and is independent of the model. -/
theorem immediate_x64_calls_return_rule_outputs (rs : List (L × Masks)) (x : W)
    (h : ∀ r ∈ rs, fitsSignedImm32 r.2) :
    krakenCallsReturn x (rs.map emitImmediateX64) (rs.map (evalRule x)) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨hg,hv,hw,hb⟩ := h r (.head _)
    exact ⟨rfl, ⟨layoutShortX64 _ _ _ _, by exact .head _, fun R ra =>
      ShortX64.correct r.2.g r.2.v r.2.w r.2.b hg hv hw hb x R ra⟩,
      ih (fun t ht => h t (.tail _ ht))⟩

theorem rule_masks_fit_signed_imm32 : ∀ r ∈ rules, fitsSignedImm32 r.2 := by
  have h : rules.all (fun r => decide (r.2.g.toNat < 2^31 ∧ r.2.v.toNat < 2^31 ∧
      r.2.w.toNat < 2^31 ∧ r.2.b.toNat < 2^31)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)
"""
    if prove:
        text += """
theorem immediate_x64_implements_veil_actions : LeafActionGoal (rules.map emitImmediateX64) := by
  refine ⟨ruleOutputs, ?_⟩
  intro s
  constructor
  · exact immediate_x64_calls_return_rule_outputs rules (input s) rule_masks_fit_signed_imm32
  · exact rule_outputs_match_veil_transitions s

theorem immediate_x64_preserves_lace_search : LeafSearchGoal (rules.map emitImmediateX64) :=
  action_equivalence_preserves_lace_search immediate_x64_implements_veil_actions
#print axioms immediate_x64_preserves_lace_search
"""
    if bodies:
        text += f"""
def shortBytes : List (List UInt8) := {bodies}
def encodeShort (r : L × Masks) := ActionCodegen.Bytes.short_x86_64 r.2.g r.2.v r.2.w r.2.b
theorem short_bytes_match : rules.map encodeShort = shortBytes := rfl
#print axioms short_bytes_match
"""
        if prove:
            text += """
theorem short_linked_search :
    ∃ rs : List (L × Masks), rs.map encodeShort = shortBytes ∧ LeafSearchGoal (rs.map emitImmediateX64) :=
  ⟨rules, short_bytes_match, immediate_x64_preserves_lace_search⟩
#print axioms short_linked_search
"""
    return text


def linked(arch, bodies, prove):
    encoding = "x86_64" if arch == "X64" else "aarch64"
    text = f"""
-- These literals come from executable ELF segments, in rule order.
def linkedBytes : List (List UInt8) := {bodies}
def encode (r : L × Masks) := ActionCodegen.Bytes.{encoding} r.2.g r.2.v r.2.w r.2.b
theorem bytes_match : rules.map encode = linkedBytes := rfl
#print axioms bytes_match
"""
    if prove:
        text += """
theorem linked_search :
    ∃ rs : List (L × Masks), rs.map encode = linkedBytes ∧ LeafSearchGoal (rs.map emit) :=
  ⟨rules, bytes_match, candidate_preserves_lace_search⟩
#print axioms linked_search
"""
    return text


def proof(model, arch):
    # Small scalar instances can discharge the final refinement by computation.
    if any(c["index"] is not None or not c["ctors"] for c in model["cells"]):
        raise ValueError("Automatic exhaustive theorem currently requires scalar enumerations")
    xs = [f"c{i}" for i in range(len(model["cells"]))]
    split = " <;> ".join(f"cases {x}" for x in xs)
    return f"""/-- Rules to Veil. For every state of this model, dropping disabled slots
and unpacking the other words gives Veil's exact transition list, including
labels, order and duplicates. Every enabled word is canonically packed.
The same model proof works for every backend implementing these rules. -/
theorem rule_outputs_match_veil_transitions (s : S) :
    decode (ruleOutputs s) = veilTransitions sys s ∧ canonical (ruleOutputs s) = true := by
  cases s with
  | mk {' '.join(xs)} => {split} <;> exact ⟨rfl, rfl⟩

theorem candidate_implements_veil_actions : LeafActionGoal candidate := by
  refine ⟨ruleOutputs, ?_⟩
  intro s
  constructor
  · exact {arch.lower()}_calls_return_rule_outputs rules (input s)
  · exact rule_outputs_match_veil_transitions s

theorem candidate_preserves_lace_search : LeafSearchGoal candidate :=
  action_equivalence_preserves_lace_search candidate_implements_veil_actions

#print axioms candidate_implements_veil_actions
#print axioms candidate_preserves_lace_search
"""
