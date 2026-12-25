#!/usr/bin/env bash
# Build both targets. Run the native one and use QEMU for the other.
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for target in x86_64 aarch64; do
  case $target in
    x86_64) arch=X64; start='call main; mov %eax, %edi; mov $60, %eax; syscall' ;;
    aarch64) arch=Arm64; start='bl main; mov x8, #93; svc #0' ;;
  esac
  {
    echo '.text'
    echo '.globl _start, cache_slot_asm'
    echo "_start: $start"
    sed -n '/^cache_slot_asm:/,/ret⸩/ { s/⸩//; p; }' "$arch.lean"
  } > "$build/leaf.s"
  clang --target="$target-linux-gnu" -O3 -ffreestanding -static -nostdlib -fuse-ld=lld \
    "$build/leaf.s" smoke.c slot.c -o "$build/test"
  if [[ $(uname -m) == "$target" ]]; then
    "$build/test"
  else
    "qemu-$target" "$build/test"
  fi
  echo "$target passed"
done
