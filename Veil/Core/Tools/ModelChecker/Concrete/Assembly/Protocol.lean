module

public import Driver
public import Seeds

/-!
A finite key space describes the storage available to the checker. A model
routine computes one output of an ordered row on demand. Zero ends a row,
one reports a violation and every other output is a byte offset for a key.
-/

@[expose] public section

namespace GenericLace.Native
open Std.ExtHashMap

structure Valid (keys : List W) (rows : Rows) : Prop where
  nodup : keys.Nodup
  size : keys.length < 2^60
  codes : ∀ k ∈ keys, k ≠ 0 ∧ k ≠ 1
  closed : ∀ k ∈ keys, ∀ xs, rows k = some xs → xs ⊆ keys ∧ xs.length < 2^24
  bounds : ∀ k ∈ keys, k.toNat < 2^40

def answer (rows : Rows) (k i : W) : W :=
  match rows k with
  | none => 1
  | some xs => xs[i.toNat]?.getD 0

variable {S : Type} (d : Driver S) (keys : List W) (rows : Rows)

/-- The only loop-specific model obligation. No constraint on instructions
or generation method. The routine preserves live registers and memory.
Only calls at keys in the supplied domain are required. -/
def Provider : Prop :=
  ∀ (k : W), k ∈ keys → ∀ (v : V) (i : W) (m : Mem 64) (s : S), d.ask v k i m s →
    Eventually d.step (d.accept v k i (answer rows k i) m) s

/-- A provider may mutate a disjoint region satisfying `I`, for example
a stack or a cache. It must restore the invariant after each request and
preserve every disjoint frame `F`, including the entire FIFO arena. -/
def ProviderWithPrivate (I : Mem 64 → Prop) : Prop :=
  ∀ k ∈ keys, ∀ v i m s, d.ask v k i m s → ∀ F, (F ⋆ I) m →
    Eventually d.step (fun u => ∃ m', d.accept v k i (answer rows k i) m' u ∧ (F ⋆ I) m') s

theorem Provider.withPrivate {d : Driver S} {keys : List W} {rows : Rows}
    (model : Provider d keys rows) (I : Mem 64 → Prop) : ProviderWithPrivate d keys rows I := by
  intro k hk v i m s ask F mem
  exact eventually_weaken _ _ _ _ (fun _ accept => ⟨m, accept, mem⟩) (model k hk v i m s ask)

def Returned (base : W) (frame : Mem 64 → Prop) (out : Output) (s : S) : Prop :=
  ∃ (m : Mem 64) (head : W) (n : Nat) (q : List W),
    d.exit (.ofNat 64 out.code) out.bad m s ∧ arena base head n keys out.marks q frame m

/-- All fuel words, all ordered initial lists in the domain, all disjoint frames.
The whole procedure, up to its final return instruction. -/
def Runs : Prop :=
  ∀ (roots : List W), roots ⊆ keys → roots.length < 2^24 →
    ∀ (fuel head base ptr : W) (frame : Mem 64 → Prop) (m : Mem 64) (s : S),
    d.entry fuel head base ptr (.ofNat 64 roots.length) m s →
    InputsMem base head ptr keys roots frame m →
    Eventually d.step (Returned d keys base (wordsAt ptr roots ⋆ frame)
      (logged rows fuel.toNat roots)) s

/-- The same call with an additional private region supplied by the
caller. Its contents can change, but its invariant survives the call. -/
def RunsWithPrivate (I : Mem 64 → Prop) : Prop :=
  ∀ (roots : List W), roots ⊆ keys → roots.length < 2^24 →
    ∀ (fuel head base ptr : W) (frame : Mem 64 → Prop) (m : Mem 64) (s : S),
    d.entry fuel head base ptr (.ofNat 64 roots.length) m s →
    InputsMem base head ptr keys roots (I ⋆ frame) m →
    Eventually d.step (Returned d keys base (wordsAt ptr roots ⋆ (I ⋆ frame))
      (logged rows fuel.toNat roots)) s

end GenericLace.Native
