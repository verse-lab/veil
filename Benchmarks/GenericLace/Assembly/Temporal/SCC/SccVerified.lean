module

public import SccSearch
public import SccStreamProof
public import SccWalkProof

/-! The wide edge interface has 24 bits for each vertex and four acceptance
marks. The two directions of edge correspondence are separated so that
the positive certificate only needs coverage, and a negative certificate
only needs soundness of the proposed walk. -/

@[expose] public section

namespace GenericLasso.SCC.Stream
open GenericLace.Native GenericLasso.Fast Veil.LivenessMC

def snapshot (words : Array W) (i : UInt64) : UInt64 :=
  let first := 8 * i.toNat
  UInt64.ofBitVec (words[first+7]?.getD 0) ||| missing (.ofBitVec (words[first+6]?.getD 0))

def keys (roots : List Nat) : List W := roots.map fun i => (i.toUInt64 <<< 3 : UInt64).toBitVec

def edges (next : Next) : Packed.Edges :=
  fun x j => (next (.ofBitVec x) (.ofBitVec j)).toBitVec

structure Walk where
  root : Nat
  stem : List UInt64
  loop : List UInt64

def validate (next : Next) (budget : Nat) (roots : List Nat) (out : Result) (walk : Walk) : Bool :=
  if out.v = 0 then verify (snapshot out.words) next (out.words.size / 8) budget roots
  else verifyWalk next budget roots walk.root walk.stem walk.loop

variable {α ρ σ κ : Type} {g : Graph α} {code : α → Nat} {next : Next}
    {returns : Calls} {m : LassoSpec.Model ρ σ κ} {p : LivenessProperty ρ σ κ}

/-- Accepted results are sound even if supplied by an untrusted search.
Neither termination nor any property of the producer is assumed here. -/
theorem validate_iff (cover : Covers g code next) (real : Realizes g code next)
    {budget : Nat} {out : Result} {walk : Walk}
    (checked : validate next budget (g.roots.map code) out walk = true) :
    out.v ≠ 0 ↔ g.hasCycle := by
  unfold validate at checked
  split at checked
  · rename_i eq
    exact ⟨fun ne => (ne eq).elim, fun h => (verify_no_cycle cover checked h).elim⟩
  · exact ⟨fun _ => verifyWalk_cycle real checked, fun _ => by assumption⟩

/-- Connect the returned machine words to the property, including every
initial vertex. The model chooses how to implement the edge function.
No equality to the order, count or witness of the reference DFS is required. -/
theorem verified_search (engine : Executes returns (edges next))
    (cover : Covers g code next) (real : Realizes g code next)
    (semantics : m.ViolatingRun p ↔ g.hasCycle)
    {capacity fuel budget : Nat} {out : Result} {walk : Walk}
    (completed : search (edges next) fuel (keys (g.roots.map code)) 1
      (Array.replicate (8 * capacity) 0) = some out)
    (checked : validate next budget (g.roots.map code) out walk = true) :
    Search returns (keys (g.roots.map code)) 1 (Array.replicate (8 * capacity) 0) out ∧
    out.words.size = 8 * capacity ∧
    (out.v ≠ 0 ↔ m.ViolatingRun p) :=
  ⟨search_correct engine completed, (search_size completed).trans Array.size_replicate,
   (validate_iff cover real checked).trans semantics.symm⟩

end GenericLasso.SCC.Stream
