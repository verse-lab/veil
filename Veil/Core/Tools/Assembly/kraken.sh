#!/usr/bin/env bash
# Keep the ISA semantics out of the downstream project's Lake graph.
set -euo pipefail

kraken=${KRAKEN_DIR:-$PWD/.lake/kept-marks/kraken}
rev=f793705713f9de849ee92249018e55a7fe6f189d
if [[ ! -e $kraken ]]; then
  git init -q "$kraken"
  git -C "$kraken" fetch --depth 1 https://github.com/AeneasVerif/kraken.git "$rev"
  git -C "$kraken" checkout -q --detach FETCH_HEAD
fi
if [[ $(git -C "$kraken" rev-parse HEAD) != "$rev" ]] || ! git -C "$kraken" diff --quiet HEAD; then
  echo "Expected an unmodified AeneasVerif/kraken at $rev in $kraken" >&2
  exit 1
fi
cd "$kraken"
lake --log-level=error build +Kraken +KrakenAArch64 +Kraken.X64.SysV +Kraken.AArch64.AAPCS64
