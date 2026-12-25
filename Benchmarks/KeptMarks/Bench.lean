module

import Veil.Core.Tools.ModelChecker.Concrete.MapReduce
meta import Veil.Frontend.DSL.Module.Util.ForModelChecker

open Veil.ModelChecker.Concrete

-- Feed the same runtime dependency list to the linker as a compiled checker.
run_meta do
  if let some path ← IO.getEnv "KEPT_MARKS_IMPORTS" then
    let imports ← Veil.ModelChecker.Compilation.executionImports (← Lean.getEnv)
    IO.FS.writeFile path (Lean.toJson imports).compress

abbrev Item := MapReduceQueueItem Nat Nat Nat
abbrev Marks (items : Array Item) := {m : ByteArray // m.size = items.size}

@[extern "marks_c"] opaque marksC (a : @& ByteArray) (i : USize) : UInt64
@[extern "marks_asm"] opaque marksAsm (a : @& ByteArray) (i : USize) : UInt64
@[extern "first_lane"] opaque firstLane (m : UInt64) : USize

-- Walk the set bits in increasing order and prepend the corresponding items.
-- Even if the foreign function returns a bad index, array access is checked.
def prepend (items : Array Item) (base : Nat) (m : UInt64) (acc : List Item)
    (fuel : Nat := 8) : List Item :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    if m == 0 then acc else
      let i := base + (firstLane m).toNat
      if h : i < items.size then
        prepend items base (m &&& (m - 1)) (items[i] :: acc) fuel
      else acc

@[inline] def packed (word : ByteArray → USize → UInt64) (items : Array Item)
    (marks : Marks items) (init : List Item) : List Item :=
  let chunks := items.size / 8
  let acc := Nat.fold chunks (init := init) fun k _ acc =>
    prepend items (8 * k) (word marks.val (8 * k).toUSize) acc
  Nat.fold (items.size % 8) (init := acc) fun k _ acc =>
    let i := 8 * chunks + k
    have hi : i < items.size := by unfold i chunks; omega
    if marks.val.get i (marks.property.symm ▸ hi) == 1 then items[i] :: acc else acc

abbrev Scan := (items : Array Item) → Marks items → List Item → List Item

def scans : Array (String × Scan) :=
  #[("Lace", keptInOrder), ("C", packed marksC), ("asm", packed marksAsm)]

def item (i : Nat) : Item := ⟨i, i, .init i⟩

def check (items : Array Item) (marks : Marks items) : IO Unit := do
  let tail := [item items.size]
  let ref := (keptInOrder items marks tail).map (·.state)
  for (name, scan) in scans do
    unless (scan items marks tail).map (·.state) == ref do
      throw <| IO.userError s!"{name} output differs at length {items.size}"

-- Avoid timing input construction, list comparison and traversal.
@[noinline] def timed (scan : Scan) (items : Array Item) (marks : Marks items) : IO Nat := do
  let start ← IO.monoNanosNow
  let out := scan items marks []
  let stop ← IO.monoNanosNow
  if out.length > items.size then throw <| IO.userError "bad count"
  return stop - start

def bench (items : Array Item) (marks : Marks items) (threshold : Nat) : IO Unit := do
  check items marks
  let mut times : Array (Array Nat) := Array.replicate scans.size #[]
  -- One warm-up, then rotate the starting implementation across 15 timed rounds.
  for r in [:16] do
    for j in [:scans.size] do
      let i := (r + j) % scans.size
      let (_, scan) := scans[i]'(Nat.mod_lt _ (by decide))
      let ns ← timed scan items marks
      if r > 0 then times := times.modify i (·.push ns)
  for ((name, _), samples) in scans.zip times do
    IO.println s!"{threshold}/256,{name},{(samples.qsort (· < ·))[7]!}"

public def main : IO Unit := do
  for n in [:41] do
    let items := Array.ofFn (n := n) fun i => item i.val
    for seed in [:256] do
      let marks := ByteArray.ofFn (n := items.size) fun i =>
        if seed.testBit (i.val % 8) then 1 else (seed + i.val).toUInt8
      check items ⟨marks, ByteArray.size_ofFn _⟩
  let items := Array.ofFn (n := 262147) fun i => item i.val
  IO.println "keep_probability,scan,median_ns"
  for threshold in [0, 1, 16, 128, 240, 256] do
    let marks := ByteArray.ofFn (n := items.size) fun i =>
      let x := i.val.toUInt64 * 0x9e3779b97f4a7c15
      let y := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
      if (y >>> 56).toNat < threshold then 1 else 0
    bench items ⟨marks, ByteArray.size_ofFn _⟩ threshold
