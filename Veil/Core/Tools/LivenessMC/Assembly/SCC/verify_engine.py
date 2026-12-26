"""Prove the generic lasso_scc bytes in an ELF with an external edge provider."""

import argparse
import os
from pathlib import Path
import sys
import tempfile

import bind
import workflow
import lace
from library import CACHE, compile_module, prepare

sys.path.insert(0, str(workflow.HERE.parent / "Cycle"))
from cycle import shared_proofs


def check(isa, elf):
    CACHE.mkdir(exist_ok=True, parents=True)
    out = Path(tempfile.mkdtemp(prefix=f"scc-engine-{isa}-", dir=CACHE))
    print(f"Build directory: {out}", flush=True)
    bind.bind_engine(isa, out, elf)
    base = prepare(isa)
    shared_proofs(out, base)

    def build(path):
        compile_module(path, out, str(out) + os.pathsep + base)

    build(out / "LaceImage.lean")
    workflow.compile_generic(build, out, isa)
    for name in ("SccCertificate", "SccSearch", "SccRank", "SccStream", "SccStreamProof",
                 "SccWalk", "SccWalkProof", "SccVerified", "CheckCertificates"):
        build(workflow.HERE / f"{name}.lean")
    audit = out / "Audit.lean"
    arch = "AArch64" if isa == "Arm64" else "X64"
    audit.write_text(f"""import SccCall{isa}
import SccVerified

open Kraken.{arch} GenericLasso.Packed.{isa} GenericLasso.SCC
attribute [local instance] LaceImage.layout

/-- Byte-level engine contract for a model supplied separately. -/
theorem linked_engine (model : Program) [layout : Kraken.WellFormedLayout (LaceImage.code ++ model)]
    (same : (letI := layout.take LaceImage.code; LaceImage.code.toExecutable) =
      LaceImage.code.toExecutable)
    (next : Stream.Next)
    (provider : Provides (step1 (LaceImage.code ++ model).toExecutable) (Stream.edges next)) :
    GenericLace.Native.{isa}.encoding LaceImage.code = some LaceImage.bytes ∧
    Executes (Returns (LaceImage.code ++ model) (by exact .head _)) (Stream.edges next) := by
  refine ⟨LaceImage.encoded, ?_⟩
  intro out fuel root count words ok
  exact verified_call_extension model same provider ok

/-- A stack or mutable cache can be described by a disjoint invariant. -/
theorem linked_engine_with_private (model : Program)
    [layout : Kraken.WellFormedLayout (LaceImage.code ++ model)]
    (same : (letI := layout.take LaceImage.code; LaceImage.code.toExecutable) =
      LaceImage.code.toExecutable)
    (next : Stream.Next) (I : MachineData → Mem 64 → Prop)
    (provider : ∀ t, ProvidesWithPrivate (step1 (LaceImage.code ++ model).toExecutable)
      (Stream.edges next) t (I t)) :
    GenericLace.Native.{isa}.encoding LaceImage.code = some LaceImage.bytes ∧
    Executes (ReturnsWithPrivate I (LaceImage.code ++ model) (by exact .head _)) (Stream.edges next) := by
  refine ⟨LaceImage.encoded, ?_⟩
  intro out fuel root count words ok
  exact verified_call_with_private I model same provider ok

open Lean in
run_meta do
  for decl in [``LaceImage.encoded, ``linked_engine, ``linked_engine_with_private,
      ``GenericLasso.SCC.Stream.verified_search] do
    let used ← collectAxioms decl
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms in {{decl}}: {{used}}"
    IO.println s!"{{decl}} uses {{used}}"
""")
    build(audit)
    print(f"Checked {isa} lasso_scc in {elf}. The external provider remains a hypothesis.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", choices=lace.ARCH, required=True)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    check(lace.ARCH[args.arch], args.elf)
