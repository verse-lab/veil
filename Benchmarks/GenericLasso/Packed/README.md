# Timing the generic packed Lasso search

Run this from the repository root on x86-64 or AArch64 Linux with two
completed packed `--run` builds for the host ISA. Use each build directory
printed by the checker, including its `runner` and `lace.s`.

```sh
b=Benchmarks/GenericLasso/Packed
python3 "$b/run.py" --build "$first" --build "$second" --cpu 10
```

One `--build` also works. Omit `--cpu` to leave scheduling to the OS.
The script obtains the property names and initial keys from
[`Inputs.lean`](../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Inputs.lean). To repeat a single build without
invoking Lean, pass its own unchanged `--inputs "$first/bench/inputs.jsonl"`.
Use trusted outputs of the checker. The driver relies on the proved
correspondence between the selected properties, keys and plug-in.

For each build, the script links `bench/Bench` with that build's assembly.
It checks the bytes of the *entire* executable `lace` function against
the original runner and independently checks the shared FIFO and monitor
prefix through `lasso_edge`. It prints the prefix length and hash for
comparison across plug-ins. For a Kraken proof at the measured address,
repeat the original packed check command with `--elf "$first/bench/Bench"`
in place of `--run`. The C timing harness and memory reset are trusted.

## Reading the numbers

Each sample times a batch of complete new searches for **one property**
using a monotonic wall clock. The default is 15 rounds of 100,000 calls
after a quarter-batch warmup. Change these with `--rounds` and `--checks`.
The report shows the median and range of the per-call averages. The raw
batch totals in nanoseconds are in `bench/results.json`.

Each call receives the original ordered roots and an empty arena. The
timer includes all edge and predicate evaluation in the assembly function,
reset of the marker table and queue, and consistency checks on the return
registers and discovery count. Compilation, proof checking, initial-key
export, allocation, first page faults, path recovery and witness decoding
are outside the measurement. Compare only with other search timings that
use the same boundaries.

The FIFO stores every discovered key, including popped keys and those
pending at early termination. New roots occupy consecutive slots below the
queue boundary and successors occupy slots above it. All legal keys are
nonzero. [The harness](Bench.c) walks each side to the first zero, clearing
each occupied slot and its corresponding marker. Extra zero sentinels cover
a completely full segment. Reset work scales with discoveries, even when
the virtual arena spans gigabytes. A discovery counts a packed monitor key,
which includes the saved vertex and outstanding marks. One model state can
correspond to many such keys.

## Runtime regressions and scaling on x86-64

```sh
python3 "$b/test.py" --scale 512 --cpu 10
```

[`Marked.s`](Marked.s) exercises multiple successors, the largest
12-bit vertex and a cycle that needs marks from different edges.
The tests also cover an indefinitely missing mark, repeated and empty initial
lists, full root storage, early exit and rejection of changed machine code.

The optional `--scale N` runs two acyclic graphs on 1 to 4,095 vertices.
The first has a single forward edge except at the last vertex. The second
also offers forward jumps by two and three vertices when in bounds. Both
generate their edges on demand. The program checks the discovery count
against `N + N*(N-1)/2` after the search. This illustrates the quadratic
cost of retaining all possible cycle starts on a path. These synthetic
fixtures test the shared assembly at runtime. Their plug-ins have no Veil
model or proof.

## Search timings for the two verified plug-ins

On a Linux x86-64 VM with Lean 4.36.0, both measurement ELFs passed
`cycle.py check --elf` at their benchmark addresses. Each result below
is a median across 15 batches pinned to CPU 10. The repeat used the same
executables with longer batches. These times include reset and exclude
decoding, unlike the [three-way Rotor comparison](../Compare/README.md).

| Model and property | Discoveries | 100,000 calls per batch (ns/call) | 1,000,000 calls per batch (ns/call) |
| --- | ---: | ---: | ---: |
| Rotor `high` | 6 | 98.04 | 163.89 |
| Rotor `readyHigh` | 9 | 132.56 | 165.64 |
| Branch `eventuallyBit` | 4 | 57.08 | 82.70 |

These small examples exhibit considerable VM scheduling noise.
The timed functions have the same 289-byte FIFO and monitor prefix.
