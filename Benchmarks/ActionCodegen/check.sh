#!/usr/bin/env bash
# Check the examples or an owner's fixed statement and an independent submission.
set -euo pipefail
if (( $# == 3 )); then
  set -- "$(realpath "$1")" "$(realpath "$2")" "$(realpath "$3")"
elif (( $# == 2 )); then
  set -- "$(realpath "$1")" "$(realpath "$2")"
elif (( $# != 0 )); then
  echo "Usage: $0 [LaceProblem.lean Submission.lean [checker.elf]]" >&2
  exit 2
fi
exec "$(dirname "$0")/../verify-native.sh" LaceSpec "$@"
