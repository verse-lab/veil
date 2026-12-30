"""Build the generic SCC proof and check concrete executions."""

import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def compile_generic(compile, out, isa):
    for path in [HERE / "SccMachine.lean", out / "SccProgram.lean", HERE / "SccRun.lean",
                 HERE / "SccCall.lean", out / f"Kernel{isa}.lean",
                 HERE / isa / f"SccCall{isa}.lean"]:
        compile(path)


def execute(runner, paths, prove_run, compile):
    env = {**os.environ, "LEAN_PATH": paths}
    inputs = subprocess.check_output(["lean", "--run", HERE.parent / "Cycle/Inputs.lean"],
                                     env=env, text=True)
    records = []
    for index, line in enumerate(inputs.splitlines()):
        name, (_, roots) = json.loads(line)
        raw = json.loads(subprocess.check_output([runner, *map(str, roots)], text=True))
        record = subprocess.check_output(["lean", "--run", HERE / "Validate.lean"],
                                         env=env, input=json.dumps([index, *raw]), text=True)
        print(record.strip(), flush=True)
        records.append((index, raw[0] == 0, raw[2]))
    if prove_run:
        target = runner.parent / "Completed.lean"
        target.write_text(completion(records, prove_run))
        compile(target)
        print(f"Checked termination and verdicts for {len(records)} properties in {target}")


def completion(records, capacity):
    header = """import Check
open LassoTarget GenericLasso.SCC

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

def positive {σ : Type} : Lasso.EmptinessResult σ → Bool
  | .empty _ => true
  | .nonEmpty _ _ => false
"""
    proof = ""
    for index, holds, walk in records:
        if not all(type(k) is int and 0 <= k < 2**31 for k in walk):
            raise ValueError("invalid witness words")
        proof += f"""
theorem completed{index} :
    let p := model.properties[{index}]'(by decide +kernel)
    ∃ answer, Proves nativeCalls model Submission.roots Submission.view Submission.next
      p {capacity} {walk} answer ∧ positive answer = {str(holds).lower()} := by
  let p := model.properties[{index}]'(by decide +kernel)
  have hp : p ∈ model.properties := List.getElem_mem _
  have ok : (check Submission.edges Submission.next Submission.view Submission.roots
       p.name {capacity} 1000000 {walk}).map positive = some {str(holds).lower()} := by
    decide +kernel
  obtain ⟨a, ha, verdict⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨a, (linked_correct.2.2.2 p hp).1 _ _ _ a ha, verdict⟩

open Lean in
run_meta do
  let used ← collectAxioms ``completed{index}
  unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms in completed{index}: {{used}}"
  IO.println s!"completed{index} uses {{used}}"
"""
    return header + proof
