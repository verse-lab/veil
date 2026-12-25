#!/usr/bin/env bash
# Called by verify-native.sh with the pinned Kraken on LEAN_PATH.
set -euo pipefail
out=$1
shift
src=Benchmarks/GenericLace
actions=Benchmarks/ActionCodegen
lake --log-level=error build +Veil \
  Examples.LivenessMC.CAVA_BoolProgs.Simple Examples.LivenessMC.CAVA_BoolProgs.Philosophers Examples.TLA.Paxos
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH=$paths

compile() {
  lean -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
for mod in Search Result LaceSpec Contract; do compile "$actions" "$mod"; done
for mod in Engine Bitmap Compact Link Mark; do compile "$src" "$mod"; done
lean "$src/Instances.lean"
for mod in Specification Fifo Arena Seeds ArenaInit Driver Protocol Explore Refine Example; do
  compile "$src" "$mod"
done

lean --stdin <<'LEAN'
import Lean
import Link
import Mark
import Compact
import Example
import Explore
open Lean
open GenericLace.Native

-- The first violating representative must retain its two initial picks.
open GenericLace.Native.Example in
#guard match faultModel.check 1 with
  | some (.foundViolation k _ (some tr) picks) =>
    k == 152 && pack tr.initialState == 152 && tr.steps.isEmpty &&
      picks.initialState.map List.length == some 2
  | _ => false

run_meta do
  for decl in [``GenericLace.run_eq, ``GenericLace.check_eq, ``GenericLace.Bitmap.discover,
               ``GenericLace.Bitmap.duplicate, ``GenericLace.Bitmap.compact_eq, ``GenericLace.Bitmap.marksKey,
               ``GenericLace.replay_iff, ``GenericLace.Binary.link,
               ``matchesLace_of_checkedTag, ``Blocks.runs, ``search_bound, ``search_tag, ``restore_search_eq,
               ``replay_iff_violation, ``replay_sound, ``Example.queueOrder, ``Example.emptyCompletes,
               ``Example.completes, ``Example.detects, ``Example.counterexample] do
    let used ← collectAxioms decl
    IO.println s!"{decl} uses {used}"
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axiom in {decl}"
LEAN

# Kraken's two parsers must be loaded in separate Lean processes.
fifo_proofs() {
  local isa=$1 mod
  for mod in Code Legal Driver Call Example Encoding; do
    compile "$src" "$mod$isa"
  done
  lean --stdin <<LEAN
import Encoding$isa
import Legal$isa
open Lean GenericLace.Native.$isa
run_meta do
  for decl in [\`\`blocks, \`\`checks, \`\`exists_call, \`\`implements_lace, \`\`LaceCall.matchesLace,
               \`\`exampleCorrect, \`\`emptyCorrect, \`\`faultCorrect] do
    let used ← collectAxioms decl
    IO.println s!"{decl} uses {used}"
    unless used.all (#[\`\`propext, \`\`Classical.choice, \`\`Quot.sound].contains ·) do
      throwError "unexpected axiom in {decl}"
LEAN
}
fifo_proofs X64 > "$out/fifo-x64.log" 2>&1 &
x64=$!
fifo_proofs Arm64 > "$out/fifo-arm64.log" 2>&1 &
arm64=$!
failed=0
wait "$x64" || failed=1
wait "$arm64" || failed=1
if (( failed )); then
  cat "$out/fifo-x64.log" "$out/fifo-arm64.log"
  exit 1
fi
grep -hE 'uses #|warning:' "$out/fifo-x64.log" "$out/fifo-arm64.log"

while [[ ${1:-} == --fifo ]]; do
  dest=$(mktemp -d "$out/fifo.XXXXXXXX")
  python3 "$src/fifo-linked.py" "${2:?expected directory containing safe and fault}" "$dest/LinkedFifo.lean"
  lean "$dest/LinkedFifo.lean"
  shift 2
done

if (( $# )); then
  for mod in Spec Bytes; do compile "$actions" "$mod"; done
  jobs=()
  for exe in "$@"; do
    dest=$(mktemp -d "$out/linked.XXXXXXXX")
    isa=$(python3 "$src/linked.py" "$exe" "$dest")
    if [[ ! -e $out/$isa.olean ]]; then
      compile "$actions" "Lace$isa"
      compile "$src" "Mark$isa"
      compile "$actions" "$isa"
      if [[ $isa == X64 ]]; then compile "$actions" ShortX64; fi
    fi
    lean "$dest/LinkedMark.lean"
    for model in simple philosophers; do
      echo "Checking $model ($isa) in $exe"
      lean "$dest/$model/Check$isa.lean" &
      jobs+=("$!")
    done
  done
  result=0
  for pid in "${jobs[@]}"; do wait "$pid" || result=1; done
  exit "$result"
fi
