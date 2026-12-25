"""Compile a Veil action oracle from the same field layout used by the native emitters."""

import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def _codec(model):
    """Enumerate by mixed-radix rank, using fixed-width slots for wire values."""
    fields = {}
    packed, ranks = [], []
    count, used = 1, 0
    for cell in model["cells"]:
        name, index = cell["name"], cell["index"]
        size, bits, shift = cell["size"], cell["bits"], cell["shift"]
        ctors = cell["ctors"]
        if not (0 <= shift <= shift + bits <= model["width"] <= 64 and 0 < size <= 1 << bits):
            raise ValueError(f"Bad layout for {name}")
        mask = (1 << bits) - 1
        if used & (mask << shift):
            raise ValueError(f"Overlapping slots at {name}")
        used |= mask << shift
        source = f"s.«{name}»"
        if index is not None:
            source += f".1[{index}]!"
        digit = f"((code >>> {shift}) &&& {mask})"
        if ctors:
            if len(ctors) != size or len(set(ctors)) != size:
                raise ValueError(f"Invalid constructors for {name}")
            encode = " | ".join(f"{ctor} => {i}" for i, ctor in enumerate(ctors))
            decode = " | ".join(f"{i} => {ctor}" for i, ctor in enumerate(ctors[:-1]))
            encode = f"(match {source} with | {encode} : Nat)"
            decode = f"(match {digit} with | {decode} | _ => {ctors[-1]})" if decode else ctors[0]
        else:
            encode = f"{source}.val"
            decode = f"Fin.ofNat {size} {digit}"
        entries = fields.setdefault(name, {})
        if index in entries:
            raise ValueError(f"Duplicate cell {name}[{index}]")
        entries[index] = decode
        packed.append(f"({encode} <<< {shift})")
        ranks.append(f"((rank / {count} % {size}) <<< {shift})")
        count *= size
    if count >= 1 << 64:
        raise ValueError("Invalid state count for a 64-bit rank")
    assignments = []
    for name, entries in fields.items():
        if entries.keys() == {None}:
            rhs = entries[None]
        elif entries.keys() == set(range(len(entries))):
            values = ", ".join(entries[i] for i in range(len(entries)))
            rhs = f"⟨#[{values}], rfl⟩"
        else:
            raise ValueError(f"Non-contiguous indices for {name}")
        assignments.append(f"«{name}» := {rhs}")
    return f"""
private def count : Nat := {count}
private def packedAt (rank : Nat) : Nat := {" ||| ".join(ranks) or "0"}
private def pack (s : S) : Nat := {" ||| ".join(packed) or "0"}
private def unpack (code : Nat) : S := {{ {", ".join(assignments)} }}
"""


def _source(model, imports, system):
    return f"""module

meta import Veil.Frontend.DSL.Module.Util.ForModelChecker
{imports}
open Veil

run_meta do
  let some path ← IO.getEnv "ACTION_IMPORTS" | throwError "missing imports path"
  let deps ← Veil.ModelChecker.Compilation.executionImports (← Lean.getEnv)
  IO.FS.writeFile path (Lean.toJson deps).compress

private abbrev Sys (ρ σ ε L : Type) (th : ρ) :=
  EnumerableTransitionSystem ρ (List ρ) σ (List σ) ε L (Transitions L ε σ) th

variable {{ρ σ ε L : Type}} {{th : ρ}}
private abbrev stateOf (_ : Sys ρ σ ε L th) := σ
private def nextOf (sys : Sys ρ σ ε L th) := sys.tr th
private def labelsOf [Enumeration L] (_ : Sys ρ σ ε L th) : List L := Enumeration.allValues

-- Match the model checker's search mode for actions with nondeterministic picks.
local instance : LogSwitch := ⟨false⟩
private def sys := {system}
private abbrev S := stateOf sys
private def labels := labelsOf sys
private def expectedLabels := {len(model["labels"])}
{_codec(model)}
""" + DRIVER


DRIVER = r"""
private def put64 (buf : ByteArray) (n : Nat) : ByteArray :=
  Nat.fold 8 (init := buf) fun i _ acc => acc.push (n >>> (8 * i)).toUInt8

private def check (inputs : Array S) (output : Option IO.FS.Handle) : IO Unit := do
  unless labels.length == expectedLabels && labels.eraseDups.length == expectedLabels do
    throw <| IO.userError "inconsistent label table"
  for s in inputs, rank in [:count] do
    let x := pack s
    unless x == packedAt rank do
      throw <| IO.userError s!"bad input round trip at rank {rank}"
    let ts := nextOf sys s
    unless ts.failures.isEmpty do
      throw <| IO.userError s!"assertion failure from input {x}"
    let mut row := put64 (put64 ByteArray.empty x) ts.successes.length
    for (label, t) in ts.successes do
      let i := labels.idxOf label
      unless i < expectedLabels do
        throw <| IO.userError s!"unknown label from input {x}"
      let y := pack t
      unless unpack y == t do
        throw <| IO.userError s!"bad successor round trip from input {x}"
      row := put64 (put64 row i) y
    if let some file := output then file.write row

private def bench (inputs : Array S) (reps : Nat) : IO Unit := do
  check inputs none
  let mut edges := 0
  let start ← IO.monoNanosNow
  for _ in [:reps] do
    for s in inputs do
      let ts := nextOf sys s
      unless ts.failures.isEmpty do throw <| IO.userError "assertion failure"
      edges := edges + ts.successes.length
  let stop ← IO.monoNanosNow
  IO.println s!"{stop - start} {edges}"

public def main (args : List String) : IO Unit := do
  let inputs := Array.ofFn (n := count) fun i => unpack (packedAt i.val)
  match args with
  | ["--bench", n] =>
    let some (reps + 1) := n.toNat? | throw <| IO.userError "expected positive repetitions"
    bench inputs (reps + 1)
  | ["--bench"] => throw <| IO.userError "expected positive repetitions"
  | [path] => IO.FS.withFile path .write fun file => check inputs (some file)
  | _ => throw <| IO.userError "expected OUTPUT or --bench REPS"
"""


def reference(model: dict, imports: str, system: str, directory: Path) -> Path:
    """Build the oracle. Run with OUTPUT, or --bench REPS for elapsed_ns and edge count."""
    directory = directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    source = directory / "Reference.lean"
    source.write_text(_source(model, imports, system))
    subprocess.run(["lake", "env", "lean", "-R", directory, "-c", directory / "ModelCheckerMain.c", source],
                   cwd=ROOT, env=dict(os.environ, ACTION_IMPORTS=str(directory / "imports.json")),
                   check=True)
    subprocess.run(["lake", "script", "run", "veilModelCheckBuild", source, directory],
                   cwd=ROOT, check=True)
    return directory / "ModelCheckerMain"
