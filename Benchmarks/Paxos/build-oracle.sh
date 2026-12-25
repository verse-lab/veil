#!/usr/bin/env bash
# Build the sequential and parallel Lace reference for the given MaxBallot.
set -euo pipefail
if [[ $# != 2 || ! $1 =~ ^[0-3]$ ]]; then
  echo 'usage: build-oracle.sh MAXBALLOT(0..3) OUTDIR' >&2
  exit 2
fi
mkdir -p "$2"
out=$(realpath "$2")
cd "$(dirname "$0")/../.."
src=Benchmarks/Paxos/Oracle.lean
lake --log-level=error build +Examples.TLA.Paxos
# The decoder is shared with the proof. Compile it into the same unit here
# because experimental modules are outside Veil's Lake graph.
{
  sed '/^import Decode$/,$d' "$src"
  sed -n '/^@\[expose\] public section/,$p' Benchmarks/Paxos/Decode.lean
  sed '1,/^import Decode$/d' "$src"
} > "$out/PaxosMain.lean"
PAXOS_MAX_BALLOT="$1" PAXOS_IMPORTS="$out/imports.json" \
  lake env lean -R "$out" -c "$out/ModelCheckerMain.c" "$out/PaxosMain.lean"
lake script run veilModelCheckBuild "$out/PaxosMain.lean" "$out"
