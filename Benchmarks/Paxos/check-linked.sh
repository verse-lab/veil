#!/usr/bin/env bash
# Called by Benchmarks/verify-native.sh with pinned Kraken on LEAN_PATH.
set -euo pipefail
out=$1
shift
if (( $# == 0 )); then
  echo 'usage: Benchmarks/verify-native.sh Paxos EXECUTABLE [EXECUTABLE ...]' >&2
  exit 2
fi
src=Benchmarks/Paxos
common=Benchmarks/ActionCodegen
lake --log-level=error build +Examples.TLA.Paxos +Veil.Frontend.DSL.Module.Elaborators.Core
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$paths"
mkdir -p "$out/Binary"
compile() {
  local dir=$1 name=$2
  lean -R "$dir" -o "$out/$name.olean" "$dir/$name.lean"
}

for name in Search Result LaceSpec Contract; do
  compile Veil/Core/Tools/ModelChecker/Concrete/Assembly "$name"
done
for name in Binary/Elf Binary/Unique Binary/Equality; do
  compile "$common" "$name"
done
for name in Consistency VoteSpec CheckedVotes; do
  compile "$src" "$name"
done
for binary in "$@"; do
  case $(od -An -tx1 -j18 -N2 "$binary" | tr -d '[:space:]') in
    3e00) isa=X64 ;;
    b700) isa=Arm64 ;;
    *) echo "Expected an x86-64 or AArch64 ELF" >&2; exit 1 ;;
  esac
  if [[ ! -e "$out/DecodeConsistency$isa.olean" ]]; then
    for name in Lace Binary/Decode Binary/Legal Binary/Load; do
      compile "$common" "$name$isa"
    done
    # The worker fragment refers to a separate, compiler-specific build.
    # Run check-block-{x64,arm64}.py against that binary to match the bytes.
    for name in Kernel Consistency DecodeConsistency; do
      compile "$src" "$name$isa"
    done
  fi
  echo "Checking paxos_consistency in $binary"
  python3 "$src/linked.py" "$isa" --proof "$binary" > "$out/Linked$isa.lean"
  lean -R "$out" "$out/Linked$isa.lean"
done
