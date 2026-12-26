#!/usr/bin/env bash
# Invoked from verify-native.sh with the pinned Kraken build on LEAN_PATH.
set -euo pipefail
out=$1
shift
src=Benchmarks/ActionCodegen
proofs=Veil/Core/Tools/ModelChecker/Concrete/Assembly
compile() {
  local name=$1 root=${2:-$src}
  lake env lean -R "$root" -o "$out/$name.olean" "$root/$name.lean"
}

lake --log-level=error build +Veil.Frontend.DSL.Module.Elaborators.Core
for name in Search Result LaceSpec Contract; do compile "$name" "$proofs"; done
for name in LaceX64 LaceArm64; do compile "$name"; done

if (( $# == 3 )); then
  # This chooses the Lean imports only. Lean rechecks the target and layout.
  cp "$3" "$out/checker.elf"
  case $(od -An -tx1 -j18 -N2 "$out/checker.elf" | tr -d '[:space:]') in
    3e00) arch=X64 ;;
    b700) arch=Arm64 ;;
    *) echo "Expected a little-endian x86-64 or AArch64 ELF" >&2; exit 1 ;;
  esac
  mkdir -p "$out/Binary"
  for name in Elf Unique Equality "Decode$arch" "Legal$arch" "Load$arch"; do
    compile "Binary/$name"
  done
fi

if (( $# >= 2 )); then
  # The problem is compiled first. The proof cannot pick a different relation.
  cp "$1" "$out/LaceProblem.lean"
  cp "$2" "$out/Submission.lean"
  for name in LaceProblem Submission; do
    lake env lean -R "$out" -o "$out/$name.olean" "$out/$name.lean"
  done
  if (( $# == 3 )); then
    sed "s/@ISA@/$arch/g" "$src/Binary/Proof.lean.in" > "$out/Proof.lean"
    lake env lean "$out/Proof.lean"
    cmp "$3" "$out/checker.elf"
    exit
  fi
  lake env lean --stdin <<'LEAN'
import Lean
import LaceProblem
import Submission

theorem accepted : Problem.Goal Submission.program := Submission.correct
open Lean in
run_meta do
  for decl in [``Problem.Goal, ``Submission.program, ``accepted] do
    let used ← collectAxioms decl
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axiom in {decl}: {used}"
    IO.println s!"{decl} uses {used}"
#print accepted
LEAN
  exit
fi

lake --log-level=error build Examples.LivenessMC.Trivial Examples.LivenessMC.CAVA_BoolProgs.Simple \
  Examples.TLA.TwoPhaseCommit Examples.TLA.EWD840
mkdir -p "$out/Fixtures"
compile Fixtures/Owner
compile Fixtures/Verdict
lake env lean "$src/Fixtures/Models.lean"
for arch in X64 Arm64; do
  compile "Fixtures/Constant$arch"
  compile "Fixtures/Threshold$arch"
  lake env lean "$src/Fixtures/Check$arch.lean"
done
