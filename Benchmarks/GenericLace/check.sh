#!/usr/bin/env bash
# Called by verify-native.sh with the pinned Kraken on LEAN_PATH.
set -euo pipefail
out=$1
shift
src=Benchmarks/GenericLace
actions=Benchmarks/ActionCodegen
proofs=Veil/Core/Tools/ModelChecker/Concrete/Assembly
lake --log-level=error build +Veil \
  Examples.LivenessMC.CAVA_BoolProgs.Simple Examples.LivenessMC.CAVA_BoolProgs.Philosophers Examples.TLA.Paxos
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH=$paths

compile() {
  lean -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
for mod in Search Result LaceSpec Contract Engine Link Fifo History Recovery Specification \
    Arena Seeds ArenaInit Driver Protocol Explore Refine Correspondence Decode; do
  compile "$proofs" "$mod"
done
for mod in Bitmap Compact Mark Example Deep; do compile "$src" "$mod"; done
lean "$src/Instances.lean"

lean --stdin <<'LEAN'
import Lean
import Link
import Mark
import Compact
import Deep
import Correspondence
import Decode
import Explore
open Lean
open GenericLace.Native

-- Recover a root and a nontrivial path from the assembly's output format.
-- The two equal roots in Deep have different picks. The first must survive.
open GenericLace.Native.Example in
#guard match decode faultModel roots.length (logged faultRows 1 (roots.map pack)) with
  | some (.foundViolation k (.safetyFailure names) (some tr) picks) =>
    k == 152 && names == [`noPair] && pack tr.initialState == 152 && tr.steps.isEmpty &&
    tr.failingStep.isNone && picks.steps.isEmpty && picks.failingStep.isNone &&
    (match picks.initialState with
     | some [a, b] => a.name == some "a" && a.value == .bool false &&
                      b.name == some "b" && b.value == .bool true
     | _ => false)
  | _ => false

open GenericLace.Native.Deep in
#guard (decode model roots.length (logged Example.faultRows 3 (roots.map pack))).isNone

open GenericLace.Native.Deep in
#guard expected (decode model roots.length (logged Example.faultRows 4 (roots.map pack)))

open GenericLace.Native.Example in
#guard (decode model roots.length (logged rows 16 (roots.map pack))).isNone

open GenericLace.Native.Example in
#guard match decode model roots.length (logged rows 17 (roots.map pack)) with
  | some (.noViolationFound 16 .exploredAllReachableStates) => true
  | _ => false

open GenericLace.Native.Example in
#guard match decode emptyModel 0 (logged rows 1 []) with
  | some (.noViolationFound 0 .exploredAllReachableStates) => true
  | _ => false

run_meta do
  for decl in [``GenericLace.run_eq, ``GenericLace.check_eq, ``GenericLace.Bitmap.discover,
               ``GenericLace.Bitmap.duplicate, ``GenericLace.Bitmap.compact_eq, ``GenericLace.Bitmap.marksKey,
               ``GenericLace.replay_iff, ``GenericLace.Binary.link,
               ``matchesLace_of_checkedTag, ``Blocks.runs, ``search_bound, ``search_tag,
               ``violation_iff, ``violation_sound, ``Example.queueOrder, ``Example.emptyCompletes,
               ``Example.completes, ``Example.detects, ``Example.counterexample,
               ``logged_code, ``logged_outside, ``Discovery.failure, ``recover_eq, ``decode_logged,
               ``Deep.implements, ``Deep.records] do
    let used ← collectAxioms decl
    IO.println s!"{decl} uses {used}"
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axiom in {decl}"
LEAN

# Kraken's two parsers must be loaded in separate Lean processes.
fifo_proofs() {
  local isa=$1 mod
  for mod in Code Legal Driver Call Encoding; do
    compile "$proofs" "$mod$isa"
  done
  for mod in Example ExampleLayout; do
    compile "$src" "$mod$isa"
  done
  lean --stdin <<LEAN
import ExampleLayout$isa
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
  if [[ -f $2/deep.words ]]; then
    lean --run "$src/ReadTrace.lean" "$2/deep.words"
  fi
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
