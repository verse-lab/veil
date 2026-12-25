#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )); then
  echo "Usage: $0 [generated run directory]" >&2
  exit 2
fi
if (( $# )); then
  generated=$(cd "$1" && pwd)
  set -- "$generated"
fi
exec "$(dirname "$0")/../verify-native.sh" ActionCodegen "$@"
