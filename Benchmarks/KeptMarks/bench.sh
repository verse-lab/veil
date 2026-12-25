#!/usr/bin/env bash
# Run from a Veil checkout with the normal modules built.
set -euo pipefail
cd "$(dirname "$0")/../.."
src=$PWD/Benchmarks/KeptMarks
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
case "$(uname -sm)" in
  'Linux x86_64') arch=X64 ;;
  'Linux aarch64'|'Darwin arm64') arch=Arm64 ;;
  *) echo 'Expected Linux on x86-64 or AArch64, or macOS on Apple Silicon.' >&2; exit 1 ;;
esac
KEPT_MARKS_IMPORTS="$build/imports.json" lake env lean -c "$build/ModelCheckerMain.c" "$src/Bench.lean"
# Include exactly the instructions between the Kraken delimiters.
{
  echo "#include \"$src/bridge.c\""
  printf '%s\n' '__asm__(".text\n.globl mark_mask_asm\n"'
  if [[ $(uname -s) == Darwin ]]; then
    printf '%s\n' '".globl _mark_mask_asm\n_mark_mask_asm:\n"'
  fi
  sed -n '/^mark_mask_asm:/,/ret⸩/ { s/⸩//; s/^/"/; s/$/\\n"/; p; }' "$src/$arch.lean"
  echo ');'
} >> "$build/ModelCheckerMain.c"
lake script run veilModelCheckBuild "$src/Bench.lean" "$build"
"$build/ModelCheckerMain"
