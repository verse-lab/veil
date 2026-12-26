# Experimental 32-bit FIFO

This is an unproved x86-64 variant of the sequential Lace search loop.
It halves the queue and discovery log from 16 to 8 bytes per state.
It also simplifies a few loads and branches. The verified loop and the
Veil commands are unchanged.

Run on Linux x86-64 with Clang and Python 3.10+ from the repository root.
Choose an available CPU and allow around 2.3 GiB for validation.

```sh
taskset -c 5 python3 Benchmarks/GenericLace/Scale/Compact/run.py
```

The runner assembles the original loop from [CodeX64](../../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CodeX64.lean)
and the [compact loop](compact.s) with the same [model code](../actions.s).
Both generate successors during the search. An independent [C search](../../fifo-run.c)
first checks the compact loop on the small safe and failing models, including
duplicate roots, fuel exhaustion and trace recovery. An untimed 100-million-state
run then compares every queue slot and decoded discovery marker between loops.

The default six pairs alternate which loop runs first. Timings include
fresh zero-initialized memory, search and release in the same native process.
They exclude Lean, process startup, compilation and validation. Use
`--pairs 0` for validation only or `--small` for just the small tests.

On one pinned CPU of the x86-64 Linux VM, the same instruction bytes
gave the following results over six pairs after warm-up. The compact
loop was 1.53× faster by median wall time. Compare within this table
because the full Lean benchmark also measures the host and process startup.

| Queue and marker width | Median | Range | Combined storage for 100M states |
| --- | ---: | ---: | ---: |
| 64 bits each | 4.674 s | 4.440–5.041 s | 1.49 GiB |
| 32 bits each | 3.045 s | 2.875–3.276 s | 0.75 GiB |

## Representation limits

The caller must establish these bounds. The experimental loop omits
runtime overflow checks.

* Every key is a positive multiple of eight below 2³² − 2²⁴.
* Each ordered row has at most eight successes, including duplicates.
* The input contains fewer than 2²⁴ initial entries, including duplicates.

The input list and model code still use the original 64-bit keys. The
queue stores `key / 2`, the byte offset of the four-byte marker. A marker
is zero for unseen states, the remaining root count for initial states,
or `2^24 + parentKey + successIndex` for later discoveries. Alignment
leaves the low three bits for the zero-based success index.
