#!/usr/bin/env bash
# Build the engine once, then link it with independently compiled model code.
set -euo pipefail
out=${1:-.lake/generic-lace/lace}
if (( $# )); then shift; fi
src=$(cd "$(dirname "$0")" && pwd)
obj="$out.d"
models=(simple philosophers)
mkdir -p "$obj"
case $(clang "$@" -dumpmachine) in
  x86_64-*) isa=X64 ;;
  aarch64-*) isa=Arm64 ;;
  *) echo "Expected an x86-64 or AArch64 target" >&2; exit 2 ;;
esac

# Generate assembly directly from the Veil modules. Only the two adapters
# in models.c depend on this field layout. Verify it before compiling them.
python3 - "$src/../ActionCodegen" "$obj" "$isa" "${models[@]}" <<'PY'
import json
from pathlib import Path
import sys
sys.path.insert(0, sys.argv[1])
from cases import CASES
from emit import function, specialize, template
from run import lower

out = Path(sys.argv[2]).resolve()
body = template(sys.argv[3])
tags = sys.argv[4:]
layouts = {
    "simple": ["v0", "v1", "v2", "v3"],
    "philosophers": [f"{field}{i}" for field in ("free", "one", "eat") for i in range(3)],
}
lower({tag: CASES[tag] for tag in tags}, out)
header = []
index = 0
for tag in tags:
    fields = layouts[tag]
    model = json.loads((out / f"{tag}.json").read_text())
    cells = model["cells"]
    if (model["width"] != len(fields) or [c["name"] for c in cells] != fields or
            any(c["ctors"] != ["Bool.false", "Bool.true"] or c["shift"] != i or c["bits"] != 1
                for i, c in enumerate(cells))):
        raise ValueError(f"{tag}: update the adapter for this state layout")
    asm = [".text"]
    calls = [f"static void {tag}_actions(uint32_t state, Row *out) {{", "    uint64_t next;"]
    for rule in model["rules"]:
        symbol = f"rule_{index}"
        index += 1
        asm.append(function(symbol, specialize(body, rule)))
        header.append(f"uint64_t {symbol}(uint64_t);")
        calls.append(f"    next = {symbol}(state);")
        calls.append(f'    if (next != UINT64_MAX) lace_emit(out, {rule["label"]}, next, 1);')
    asm.append('.section .note.GNU-stack,"",%progbits')
    header.extend([*calls, "}"])
    (out / f"{tag}.s").write_text("\n".join(asm) + "\n")
(out / "actions.h").write_text("\n".join(header) + "\n")
PY

# Assemble the exact instruction quotation used in the Kraken proof.
{
  echo '.text'
  echo '.balign 4'
  echo '.globl lace_mark'
  echo '.hidden lace_mark'
  echo '.type lace_mark, %function'
  sed -n '/^lace_mark:/,/ret⸩/p' "$src/Mark$isa.lean" | sed 's/⸩$//'
  echo '.size lace_mark, .-lace_mark'
  echo '.section .note.GNU-stack,"",%progbits'
} > "$obj/mark.s"

cc=(clang "$@" -pthread -O3 -Wno-unused-command-line-argument)
cflags=(-std=c11 -Wall -Wextra -Werror -DKRAKEN_MARK -ffunction-sections -fdata-sections)
for name in "${models[@]}" mark; do
  "${cc[@]}" -c "$obj/$name.s" -o "$obj/$name.o"
done
for name in engine main models paxos_model; do
  "${cc[@]}" "${cflags[@]}" -I"$obj" -c "$src/$name.c" -o "$obj/$name.o"
done
"${cc[@]}" "${cflags[@]}" -DTEST_IGNORE_PRIOR_VOTES -c "$src/paxos_model.c" -o "$obj/unsafe.o"
"${cc[@]}" -fuse-ld=lld -Wl,--gc-sections "$obj"/{engine,mark,main,models,simple,philosophers,paxos_model,unsafe}.o -o "$out"

python3 "$src/linked.py" "$out" "$obj"
