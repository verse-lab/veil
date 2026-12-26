#!/usr/bin/env bash
# Keep research dependencies out of Veil's Lake graph.
set -euo pipefail
cd "$(dirname "$0")/.."
project=${1:?expected Kraken, KeptMarks, CachedMapShard, ActionCodegen, LaceSpec, GenericLace or Paxos}
src=Benchmarks/$project
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

checkout() {
  local dir=$1 repo=$2 rev=$3
  if [[ ! -e $dir ]]; then
    git init -q "$dir"
    git -C "$dir" fetch --depth 1 "https://github.com/$repo.git" "$rev"
    git -C "$dir" checkout -q --detach FETCH_HEAD
  fi
  if [[ $(git -C "$dir" rev-parse HEAD) != "$rev" ]] || ! git -C "$dir" diff --quiet HEAD; then
    echo "Expected an unmodified $repo at $rev in $dir" >&2
    exit 1
  fi
}

kraken=${KRAKEN_DIR:-$PWD/.lake/kept-marks/kraken}
cc=${COMPCERT4LEAN_DIR:-$PWD/.lake/kept-marks/compcert4lean}
checkout "$kraken" AeneasVerif/kraken f793705713f9de849ee92249018e55a7fe6f189d
(cd "$kraken" && lake --log-level=error build +Kraken +KrakenAArch64 +Kraken.X64.SysV +Kraken.AArch64.AAPCS64)
if [[ $project == Kraken ]]; then exit 0; fi
if [[ $project == GenericLace ]]; then
  export LEAN_PATH="$out:$kraken/.lake/build/lib/lean"
  shift
  bash Benchmarks/GenericLace/check.sh "$out" "$@"
  exit
fi
if [[ $project == Paxos ]]; then
  export LEAN_PATH="$out:$kraken/.lake/build/lib/lean"
  shift
  bash Benchmarks/Paxos/check-linked.sh "$out" "$@"
  exit
fi
if [[ $project == LaceSpec ]]; then
  # Standalone specification and submissions need neither CompCert nor the experimental compiler.
  export LEAN_PATH="$out:$kraken/.lake/build/lib/lean"
  shift
  bash Benchmarks/ActionCodegen/check-contracts.sh "$out" "$@"
  exit
fi
checkout "$cc" fanlong/compcert4lean 6f29cd0db93a8e39076aba60a0e6603ddf2fc60b
(cd "$cc" && lake --log-level=error build +CompCert4Lean.Cfrontend.Clight)

audit() {
  local module=$1
  shift
  {
    printf 'import Lean\nimport %s\nopen Lean\nrun_meta do\n' "$module"
    printf '  for decl in ['
    for theorem in "$@"; do
      printf '``%s.%s, ' "$project" "$theorem"
    done
    cat <<'LEAN'
] do
    let used ← collectAxioms decl
    IO.println s!"{decl} uses {used}"
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected axiom in {decl}"
LEAN
  } | lake env lean --stdin
}

export LEAN_PATH="$out:$kraken/.lake/build/lib/lean:$cc/.lake/build/lib/lean"
case $project in
  KeptMarks)
    lake build +Veil.Core.Tools.ModelChecker.Concrete.MapReduce
    lean -R "$src" -o "$out/Spec.olean" "$src/Spec.lean"
    lake env lean -R "$src" -o "$out/Lace.olean" "$src/Lace.lean"
    audit Lace mask_byte tag_candidates loadLE_packed selected_eq_keptInOrder ;;
  CachedMapShard)
    lake build +Veil.Util.CachedMapShard
    lean -R "$src" -o "$out/Spec.olean" "$src/Spec.lean"
    lake env lean -R "$src" -o "$out/Lace.olean" "$src/Lace.lean"
    audit Lace slot_lt index_eq index_lt contains_iff instMapShard ;;
  ActionCodegen)
    lake build +Veil.Core.Tools.ModelChecker.Concrete.Sequential
    lean -R "$src" -o "$out/Spec.olean" "$src/Spec.lean"
    lean -R "$src" -o "$out/Bytes.olean" "$src/Bytes.lean"
    lake env lean -R "$src" -o "$out/Search.olean" "$src/Search.lean"
    audit Search Search.run_eq Search.run_invs Search.mem_log_iff Search.native_eq
    lean -R "$src" -o "$out/ShortX64.olean" "$src/ShortX64.lean"
    audit ShortX64 ShortX64.correct ;;
  *) echo "Unknown project $project" >&2; exit 2 ;;
esac
# At this Kraken revision the two syntax modules have conflicting declarations.
for backend in X64 Arm64 Clight; do
  lean -R "$src" -o "$out/$backend.olean" "$src/$backend.lean"
  audit "$backend" "$backend.correct"
done

if [[ $project == ActionCodegen && $# -ge 2 ]]; then
  shopt -s nullglob
  cases=("$2"/*.json)
  if ((${#cases[@]} == 0)); then
    echo "Expected a generated run directory in $2" >&2
    exit 2
  fi
  for ir in "${cases[@]}"; do
    for file in "${ir%.json}"/Check{X64,Arm64}.lean; do
      echo "Checking $file"
      lake env lean "$file"
    done
  done
fi
