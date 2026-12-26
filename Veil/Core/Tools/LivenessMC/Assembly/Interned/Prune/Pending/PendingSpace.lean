module

public import CaptureMemory
public import BucketSize
public import Schedule
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Prune
open GenericLace.Native Lasso Stack Std.ExtHashMap

/-- One available batch header and the entire unused tail of the saved
root buffer. The queue is split at the end of the current pass's prefix. -/
structure PendingSpace where
  batch : W
  batchEnd : W
  dst : W
  dstEnd : W
  bucket : W
  maxSlice : Nat
  oldNext : W
  oldC : W
  oldMask : W
  oldStart : W
  oldStop : W
  slots : List W
  nonzero : batch ≠ 0

namespace PendingSpace

variable {σ : Type u} [BEq σ] [Hashable σ] (b : PendingSpace)

def pointers (pass fresh saved tail : W) :=
  wordAt (pass+176) tail ⋆ (wordAt (pass+192) fresh ⋆
  (wordAt (pass+200) b.batchEnd ⋆ (wordAt (pass+208) saved ⋆
  (wordAt (pass+216) b.dstEnd ⋆ (wordAt (pass+224) b.bucket ⋆
  wordAt (pass+232) (.ofNat 64 b.maxSlice))))))

def buffers (ptr : σ → W) (keys : List σ) :=
  Capture.scratch ptr keys ⋆ Capture.buckets ptr b.bucket (List.replicate (3*b.maxSlice) [])

def before (pass : W) (ptr : σ → W) (keys : List σ) (xs ys : List Batch) :=
  b.pointers pass b.batch b.dst (cursor (pass+168) xs) ⋆
  (queue (pass+168) (xs ++ ys) ⋆ (header b.batch b.oldNext b.oldC b.oldMask ⋆
  (Capture.area b.batch b.oldStart b.oldStop ⋆ (wordsAt b.dst b.slots ⋆ b.buffers ptr keys))))

def front (xs : List Batch) (committed mask : W) :=
  xs ++ newBatch b.batch committed mask b.nonzero

def stop (n : Nat) := endAt b.dst n 8

def after (pass : W) (ptr : σ → W) (keys : List σ) (xs ys : List Batch)
    (committed mask : W) (n : Nat) (roots : List σ) :=
  b.pointers pass (b.batch+40) (b.stop n) (cursor (pass+168) (b.front xs committed mask)) ⋆
  (queue (pass+168) (b.front xs committed mask ++ ys) ⋆
  (spareAfter b.batch committed mask b.oldNext b.oldC b.oldMask ⋆
  (Capture.area b.batch b.dst (b.stop n) ⋆
  (wordsAt b.dst (roots.map ptr) ⋆ (wordsAt (b.stop n) (b.slots.drop n) ⋆ b.buffers ptr keys)))))

structure Room (n : Nat) : Prop where
  size : n ≤ b.maxSlice
  small : b.maxSlice < 2 ^ 58
  fit : Capture.width n < USize.size
  batch : b.batch ≠ b.batchEnd
  limit : b.dstEnd = b.stop b.slots.length
  count : n ≤ b.slots.length
  short : b.slots.length * 8 < 2 ^ 63

variable [LawfulBEq σ]

theorem root_count (a : Array σ) (lo : Nat) (nd : (a.extract lo a.size).toList.Nodup)
    (fit : Capture.width (a.size-lo) < USize.size) :
    (sccSetOf a lo).toList.length = a.size-lo := by
  obtain ⟨bins,scatter,order⟩ := Capture.rootOrder a lo nd fit
  obtain ⟨_,len,_⟩ := Capture.unchanged (fun _ => 0) scatter
  rw [← order,len]
  simp

end PendingSpace
end GenericLasso.Interned.Prune
