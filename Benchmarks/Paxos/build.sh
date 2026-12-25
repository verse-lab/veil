#!/usr/bin/env bash
# Build the executable from the emitted assembly. Pass cross-toolchain flags
# after the output filename, e.g. --target=aarch64-linux-gnu --sysroot=...
set -euo pipefail
out=${1:-.lake/paxos/paxos}
if (( $# )); then shift; fi
isa=
if [[ ${1:-} == --kraken ]]; then
  shift
  case $(clang "$@" -dumpmachine) in
    x86_64-*) isa=X64 ;;
    aarch64-*) isa=Arm64 ;;
    *) echo "Unsupported Kraken target" >&2; exit 2 ;;
  esac
  set -- -DKRAKEN_CONSISTENCY "$@"
fi
mkdir -p "$(dirname "$out")"
clang -pthread "$@" -std=c11 -O3 -Wall -Wextra -Werror -S "$(dirname "$0")/paxos.c" -o "$out.s"
if [[ -n $isa ]]; then
  python3 "$(dirname "$0")/linked.py" "$isa" --assembly >> "$out.s"
fi
clang -pthread "$@" -Wno-unused-command-line-argument -fuse-ld=lld "$out.s" -o "$out"
