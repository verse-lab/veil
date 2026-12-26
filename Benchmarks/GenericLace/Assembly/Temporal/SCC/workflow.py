"""SCC variant of cycle.py. Reuse the packed model interface unchanged."""

import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def instructions(brief):
    return (brief.replace("the FIFO, cycle detection, acceptance, discovery log and witness decoder.",
                         "the linear-space SCC traversal, acceptance tests and certificate checker.")
            .replace("containing `lace`.", "containing `lasso_scc`.")
            .replace("of marker words", "of ranks and paths")
            + """
## SCC proof boundaries

Your model obligations are identical to the packed edge plug-in. Keep the
generic Tarjan loop unchanged. The proof covers all linked machine calls
whose word execution completes. Successful searches return a component
rank and a missing-mark mask per vertex. A failure returns a component
from which the host proposes a walk. The Lean reader checks these
certificates against `next` before reporting a verdict. The rank check
enumerates outgoing edges again. No input graph is built in advance.

For small instances, append `--run --prove-run N` where N is the number
of vertices allocated, including reserved ID zero and unused holes. Lean
also proves termination and certificate acceptance for these exact inputs
by evaluating the word program in the kernel. Include this proof for the
worked examples. The generic simulation alone is conditional on completion.
""")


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
