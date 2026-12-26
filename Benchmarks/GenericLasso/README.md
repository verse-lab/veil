# Timing Lasso's interned search

[Bench.lean](Bench.lean) runs the installed Lasso library with native Lean
code generation. [Native.c](Native.c) supplies the same graph rows on demand
and drives the linked assembly. Both start at vertex zero, run
`streettRunM` and any required `pruneLoopM` passes, and stop at exhaustion
or the first accepting component. They include row generation and search
storage in the timed interval. Each uses its own in-memory representation.
No graph is built in advance.

| Graph | Edges and fairness | Expansions for even n |
| --- | --- | ---: |
| acyclic | Forward by 1, 7 and 97, omitting targets past the end | n |
| accepting | Ring plus two chords per vertex, satisfying both conjuncts | n |
| nested | Ring plus two chords, each violating a different conjunct. Two nested rechecks remove the chords | 3n |
| exhausted | Ring with alternating labels. Both alternatives break the cycle | 3n |

These are single-threaded, synthetic, integer-key graphs. The Lean program
uses Lean's arrays and hash tables. The assembly uses direct status pointers,
packed masks and contiguous buffers sized from the vertex bound. The C
driver supplies model rows and sets up these buffers. The assembly
controller handles all pending work and restarts the search. The difference in time includes these choices.
The harness checks the first-pass and total counts, a rolling checksum of
expansion order and row lengths, the anchor, component size, committed mask
and selected options. The proof driver checks full traces on smaller graphs.

## One million vertices on x86-64

These are median search times from five measured runs per graph with the
assembly controller in `1beeaa2a` and the harness in `c3fe699f`. Each
process ran on one pinned Linux KVM vCPU with Lean 4.36.0 and Clang 19.1.7.
All 1,929 bytes of the assembly search matched the proof executable.

| Graph | Expansions | Compiled Lean | Assembly | Speedup |
|---|---:|---:|---:|---:|
| acyclic | 1,000,000 | 1,640 ms | 244 ms | 6.73× |
| accepting | 1,000,000 | 2,683 ms | 521 ms | 5.15× |
| nested | 3,000,000 | 8,525 ms | 1,031 ms | 8.27× |
| exhausted | 3,000,000 | 4,705 ms | 378 ms | 12.44× |

These results measure search through component selection. Real protocol
models also pay for state interning, action execution and property
evaluation. Native ARM64 performance remains unmeasured.

## Reproduce

From the repository root, run the [proof driver](../../Veil/Core/Tools/LivenessMC/Assembly/Interned/Prune/README.md)
and pass its printed build directory to the benchmark.

```sh
python3 -B Veil/Core/Tools/LivenessMC/Assembly/Interned/Prune/check.py --trials 4096
python3 -B Benchmarks/GenericLasso/run.py "$BUILD_DIRECTORY" --size 250000 1000000 --repeats 5
```

The runner uses the host architecture on Linux. It links the measured binary
from the proof build's assembly source and compares the entire search
image byte for byte with that build. The benchmark executable has a
different harness and load addresses. Its harness has no machine proof.
The outer control loop has differential tests. The proofs of the DFS
pass and queue functions do not yet imply correctness of this loop.

The driver pins both processes to one allowed CPU (override with `--cpu`).
It alternates execution order, excludes a warm-up pair per graph size and
reports the median elapsed search time for each implementation. Each
sample runs in a fresh process. Timers exclude startup and printing. The
CSV files include warm-ups as repetition zero.

The benchmark omits LTL compilation, protocol state encoding, final cycle
reconstruction and validation. It does not time the complete
`#temporal_check` command.
