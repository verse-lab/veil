# Optional AArch64 temporal regression

Run from the repository root with Python 3.10+, Clang with AArch64 support,
LLD and `qemu-aarch64` on `PATH`. No AArch64 sysroot is required.

Use the **Build directory** paths printed by successful `--arch arm64`
checks without `--run` or `--elf`. If you already have those paths, skip
to the final command. To generate them, follow the
[temporal checker setup](../../../../../../docs/TemporalChecker-Guide.md)
and run this Bash snippet.

```bash
base=Veil/Core/Tools/LivenessMC/Assembly
tasks=$(mktemp -d)
build() {
  local task="$tasks/$1" tool="$2" source="$3" solution="$4"
  shift 4
  local model="$(basename "$source" .lean).temporalAssemblyModel"
  local args=("$source" "$model" --out "$task" "$@")
  python3 "$tool" init "${args[@]}" >&2 || return
  cp "$solution/Common.lean" "$task/"
  for file in Predicates.lean Witness.lean; do
    if [[ -f "$solution/$file" ]]; then cp "$solution/$file" "$task/"; fi
  done
  cp "$solution"/Arm64/* "$task/Arm64/"
  python3 "$tool" check "${args[@]}" --arch arm64 > "$task/log" || { cat "$task/log" >&2; return 1; }
  sed -n 's/^Build directory: //p' "$task/log"
}
owner=$base/Cycle/Example/Rotor.lean
pulse=$(build pulse "$base/../../Assembly/lace.py" "$base/Example/Pulse.lean" "$base/Example" --temporal --interned)
rotor=$(build rotor "$base/../../Assembly/lace.py" "$owner" "$base/Interned/Rotor" --temporal --interned)
cycle=$(build cycle "$base/Cycle/cycle.py" "$owner" "$base/Cycle/Example" --custom-monitor)
```

```sh
python3 Veil/Core/Tools/LivenessMC/Assembly/Emulation/test.py \
  --pulse "$pulse" --rotor "$rotor" --cycle "$cycle"
```

The test relinks the assembly in a temporary directory and compares each
symbol with the checked ELF and Lean byte array before running it. Pulse
and Rotor exercise successors, predicates, fairness masks and DFS requests
through the assembly bridge with a mock C handler. Rotor's cycle test
compares 5,733 searches against an independent FIFO, including witnesses
and memory writes. The dynamic loader and Lean runtime remain outside
this regression.
