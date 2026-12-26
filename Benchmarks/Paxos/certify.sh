#!/usr/bin/env bash
# Replay a compact certificate on a small instance, under the stock Veil model.
set -euo pipefail
if [[ $# != 2 || ! $1 =~ ^[0-3]$ ]]; then
    echo "usage: certify.sh MAXBALLOT FILE" >&2
    exit 2
fi
export PAXOS_MAX_BALLOT="$1" PAXOS_CERTIFICATE="$(realpath "$2")"
cd "$(dirname "$0")/../.."
src=Benchmarks/Paxos
common=Veil/Core/Tools/ModelChecker/Concrete/Assembly
lake --log-level=error build +Examples.TLA.Paxos +Veil.Frontend.DSL.Module.Elaborators.Core
out=$(mktemp -d "$PWD/.lake/paxos-proof.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
compile() {
    lake env lean -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
for mod in Search Result LaceSpec; do compile "$common" "$mod"; done
for mod in History Packing Closure OnePass Decode Unpack; do compile "$src" "$mod"; done
lake env lean --stdin <<'LEAN'
import Packing
#print axioms PaxosHistory.allow_three
#print axioms PaxosHistory.Snapshot.key_lt
#print axioms PaxosHistory.Snapshot.key_injective
#print axioms PaxosHistory.Snapshot.ownerIndex_lt
#print axioms PaxosHistory.Snapshot.ownerIndex_injective
LEAN
lake env lean "$src/Replay.lean"
