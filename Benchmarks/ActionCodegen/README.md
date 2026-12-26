# Does this binary return exactly what Lace would return?

For **every 64-bit search budget** and **every proposed answer**, the linked
`lace` function returns that answer under Kraken if and only if it equals
the result of running sequential Lace on the chosen Veil model.

```lean
def binary : File := elf_bytes "checker.elf"

theorem binary_correct (fuel : Word) (answer : Problem.model.Result) :
    returns loadElf Problem.decode binary fuel answer ↔
      answer = Problem.model.check fuel.toNat
```

This is the [statement checked by Lean](Binary/Proof.lean.in) on both x86-64
and ARM64. The two sides can be understood independently.

* **Left.** [`returns`](Binary/Equality.lean) loads the embedded file, decodes
  the instructions and requires a Kraken proof that every legal call with
  input `fuel` returns a word that the model owner's `decode` maps to
  `answer`. The call must preserve the calling convention. A rejected file
  has no answer.
* **Right.** [`model.check`](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Result.lean) runs the actual Lace search for up
  to `fuel` BFS steps. Its result is `none` if unfinished, or `some` of the
  complete model-checking result. Fuel counts Lace steps, including the final
  empty-queue check. It places no limit on the number of machine instructions.

Reading right to left guarantees that the call returns the expected answer.
Reading left to right rules out every other answer. The
[uniqueness proof](Binary/Unique.lean) accounts for Kraken's nondeterministic
effects. No compiler, action representation or search algorithm occurs in the
statement. The author of the assembly can fuse actions, replace data structures
or eliminate the search entirely if they prove the same result.

## Reproduce the linked example

The [Live model](../../Examples/LivenessMC/Trivial.lean) has two reachable
states. [Lace discovers the second state, sees its self-loop, then finishes
on the third step](Fixtures/Verdict.lean). The two example functions can
therefore implement the entire search with a comparison.

| Fuel | Return register | Answer after decoding |
| --- | --- | --- |
| 0, 1, 2 | 0 | `none` (search unfinished) |
| 3 through 2⁶⁴ − 1 | 3 | `some (.noViolationFound 2 .exploredAllReachableStates)` |

From the repository root on Linux, use Python 3, Clang with LLD, and
QEMU user-mode emulation for the other architecture. Choose a fresh output
directory. The [builder](Binary/build.py) links and runs both executables.
Each run reads and writes one little-endian 64-bit word. The loop then checks
the Lean proofs for all inputs.

```sh
lake build Examples.LivenessMC.Trivial
python3 Benchmarks/ActionCodegen/Binary/build.py .lake/lace-elf
for arch in X64 Arm64; do
  dir=".lake/lace-elf/$arch"
  Benchmarks/ActionCodegen/check.sh "$dir/LaceProblem.lean" "$dir/Submission.lean" "$dir/checker.elf"
done
```

## What ties the theorem to those bytes?

1. [`elf_bytes`](Binary/Elf.lean) reads the entire file into a Lean byte
   literal. Lean checks the [ELF header](https://gabi.xinuos.com/elf/02-eheader.html)
   and [program header](https://gabi.xinuos.com/elf/07-pheader.html) against
   a narrow format. It requires a little-endian ELF64 executable with a single
   read-execute load segment at `0x400000`. By our linker convention, the
   function starts immediately after the headers at `0x400078` and ends just
   before the process entry point `e_entry`.
2. The Lean [x86-64](Binary/DecodeX64.lean) or [ARM64](Binary/DecodeArm64.lean)
   decoder consumes the entire function. Both support a small register-only
   instruction subset. Unknown or truncated encodings fail. Lean checks by
   reduction that the decoded program equals the one proved correct in the
   submission. The Kraken layout uses the linked address and decoded lengths.
3. [`returns_iff`](Binary/Equality.lean) proves the equivalence for that image.
   Changing the threshold immediate from 3 to 2 or marking the segment writable
   broke the check on both architectures.

The theorem covers a call to the linked function. Its interpretation on a
physical machine assumes a faithful read of the file, correct opcode tables,
Kraken semantics and an OS that loads the image as described. The Linux
`_start` driver and its I/O are exercised by the smoke tests and lie outside
the proof. The experiment leaves stock Lace and Lasso unchanged.

## Give an LLM a fixed target

The owner writes `LaceProblem.lean`. This example requests the complete
result of a search that can only run out of fuel or complete cleanly.

```lean
import Examples.LivenessMC.Trivial
import LaceX64

open LaceSpec
namespace Problem
#lace_spec model := Live {} {}
def decode := decodeCleanCount model
def Goal : Program → Prop := ReturnsLaceResult model X64 decode
end Problem
```

For ARM64, import `LaceArm64` and use `Arm64`. The two Kraken syntax modules
require separate Lean processes at this revision. The command also handles
parameterized models, for example `#lace_spec model := TwoPhaseCommit { RM := Fin 3 } {}`.
The last argument supplies the theory. Build the imported model with Lake first.

The submitter writes `Submission.lean`, imports `LaceProblem` and supplies
`Submission.program : Program` and `Submission.correct : Problem.Goal Submission.program`.
Only the owner chooses the model, interface and decoder. A checker in a third
module requires this intermediate theorem and audits its axiom dependencies.

```lean
theorem accepted : Problem.Goal Submission.program := Submission.correct
```

Give an optimizer the fixed problem file, access to the model and Kraken,
and this request.

> Write `Submission.lean` importing `LaceProblem`. Define a fast Kraken
> assembly program called `Submission.program`. Prove
> `theorem Submission.correct : Problem.Goal Submission.program` for all
> inputs. You may choose any algorithm, internal representation and helper
> lemmas. Leave the owner file and dependencies unchanged. Use only kernel
> proofs with standard Lean axioms. Supply a linked `checker.elf` using the
> file format and supported instructions above. Run the three-argument check.
> Explain what work the program does and how to measure it.

Run from the repository root with Veil's Lean toolchain. The script builds
[pinned Kraken](../verify-native.sh) separately. It does not invoke the action
compiler, generate a table of rules or require CompCert.

```sh
Benchmarks/ActionCodegen/check.sh LaceProblem.lean Submission.lean checker.elf
Benchmarks/ActionCodegen/check.sh LaceProblem.lean Submission.lean  # Kraken program only
Benchmarks/ActionCodegen/check.sh  # bundled Kraken examples
```

The check allows `propext`, `Classical.choice` and `Quot.sound`. A submission
using `sorry` failed the audit. **Lean source can execute metaprograms during
elaboration.** Run unfamiliar submissions in an isolated environment and
review the imported definitions. The script is a development check, with no
sandbox or independent proof replay.

## Proof obligations for the submitted assembly

[Contract.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Contract.lean) defines the register interface directly.

```lean
def ReturnsLaceResult (decode : Word → model.Result) (program : cpu.Program) : Prop :=
  ∀ fuel : Word, ∃ result : Word,
    cpu.returnsWord "lace" program fuel result ∧ decode result = model.check fuel.toNat
```

`returnsWord` requires a well-formed layout and a Kraken `CallSpec` under the
chosen calling convention, for every well-formed layout, return address and
memory frame. For register calls the input and result use the first integer
argument and return registers, with zero scratch stack. The general memory
interface supports an arena in the second argument and a stack reservation.
It requires a legal entry state to exist for every input.

| Owner's goal | Required result |
| --- | --- |
| `ImplementsLace model X64 io` | One `lace` call writes the full bounded result to memory in the owner's format. The interface can cover violations, traces and picks. |
| `ReturnsLaceResult model X64 decode` | The entire result must be representable by one returned word. `decodeCleanCount` uses zero for exhaustion and otherwise one plus the number of distinct states. A proof must rule out violations, cutoffs and count overflow. |
| `ReturnsLaceVerdict model X64` | A fixed [verdict tag](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Result.lean) for each fuel value, omitting traces and counts. |
| `ImplementsActions model X64 io` | One `actions` call returns the complete ordered successes and failures for a state in a buffer. |
| `ImplementsWordActions model X64 format` | The same transitions with a one-word input and output. `word_actions_preserve_lace` lifts this to equality of bounded search results. |

[`#lace_spec`](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/LaceSpec.lean) reuses the same instantiation, actual
`enumerableTransitionSystem`, search parameters and logged pick source that
Veil builds for `#mc_config`. It fixes the default Nat fingerprints and
sequential search. [Result.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Result.lean) checks assumptions, restricts the
system by state constraints, runs Lace's actual [BFS step](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Search.lean) and
uses Veil's `searchResult` to recover a finished result. A finished search stays finished.
The result is the externally visible `ModelCheckingResult`, wrapped in an
option for fuel exhaustion. Intermediate queues, scheduling, cancellation,
timing and progress reports are outside that observation.

### An independent submission

The [test owner](Fixtures/Owner.lean) chooses [Live](../../Examples/LivenessMC/Trivial.lean).
Its state contains an unbounded Nat, which the experimental action compiler
cannot represent. The action always sets it to one. The independent
[x86-64](Fixtures/CheckX64.lean) and [ARM64](Fixtures/CheckArm64.lean)
proofs check the action for every state. Substituting a routine that copied
the input instead caused the proof to fail. At input zero it would return
zero while Veil returns one.

The [x86-64](Fixtures/ThresholdX64.lean) and [ARM64](Fixtures/ThresholdArm64.lean)
proofs supply the register-level arguments used for the linked example above.
The ELF check currently supports `ReturnsLaceResult`. The other interfaces
can be checked on Kraken programs with the two-argument command. A general
native BFS implementation and a submission returning a violation trace in
memory are still open.

## Separate experiment with generated action code

[run.py](run.py) specializes Veil's extracted actions as guarded bit updates
and emits C and two assembly targets. Each *rule* is one conditional update
from this experimental compiler, for example clearing a bit if it is set.
The name `ShortX64` in that experiment means an x86-64 encoding using
sign-extended immediate operands in place of separate literal loads. Both
ideas are private to that experiment. The public contracts above need neither.

### Checks on compiler output

1. [Compiler.lean](Compiler.lean) specializes the extracted action for each
   enumerated label in the [Veil dispatcher](../../Veil/Frontend/DSL/Action/Extract.lean).
   Unknown state cells start as opaque metavariables. When evaluation blocks
   on one cell, the compiler splits on its possible values. For each path it
   reconstructs the whole list of outcomes, including empty lists, with the
   other cells left arbitrary. Lean's kernel checks definitional equality.
   These local checks alone do not prove global coverage or packing.
2. Each enabled outcome becomes a guarded assignment
   `(x & g) == v ? (x & w) | b : UINT64_MAX`. [X64](X64.lean),
   [ShortX64](ShortX64.lean) and [Arm64](Arm64.lean) prove the same
   [operation](Spec.lean) in Kraken under SysV AMD64 and AAPCS64.
   [Clight](Clight.lean) proves existence of a silent terminating execution
   with unchanged memory in CompCert4Lean's `step2` for a hand-written AST.
   The C parser, compiler and generated C wrapper remain outside that proof.
3. For small scalar enumerations up to nine bits, Lean also proves the whole
   action list correct by constructor cases and reduction. Simple and
   Philosophers passed both ISAs, including both x86 variants. For the two
   array models the script emits the same goals and proves the generic
   execution and byte lemmas. The model-level refinement remains open.
4. [binary.py](binary.py) reads each linked `rule_N` from an executable ELF
   segment and tests rejection of a bit flip. The generated `bytes_match`
   compares these literals with [Lean encodings](Bytes.lean) by reduction.
   `linked_search` combines that equation and the search result for the same
   rules on the small models. ELF extraction, symbol dispatch and the manual
   correspondence between encodings and Kraken instructions remain trusted.
   The batched stores in `expand` are tested separately. There is no verified
   binary decoder or native BFS proof here.

### Measurements

Veil 5d18271a, Lean 4.36.0, Clang 19.1.7, Linux x86-64 KVM. Exhaustive
comparisons covered every valid input, including unreachable states. The
[driver](driver.c) compared every labelled successor against a separately
compiled [Veil oracle](reference.py), including repeated nondeterministic
choices. C, both x86-64 variants and AArch64 under QEMU matched.

| Instance | Inputs | Ordered edges | Labels | Rules | Symbolic nodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Simple | 16 | 32 | 4 | 4 | 12 |
| Philosophers | 512 | 1,536 | 9 | 9 | 39 |
| TwoPhaseCommit, 3 RMs | 49,152 | 264,192 | 17 | 17 | 80 |
| EWD840, 6 nodes | 49,152 | 926,720 | 14 | 58 | 94 |

Seven RMs produced 37 rules in 176 nodes. Seven-node EWD840 produced 75 rules
in 110 nodes. Those two runs tested generation only.

Median nanoseconds per input after warm-up over five rotating rounds pinned
to one logical CPU. Timings use native x86-64 only.

| Instance | Veil | C | x86-64 | x86-64 with immediates | Veil / C |
| --- | ---: | ---: | ---: | ---: | ---: |
| Simple | 227.87 | 3.05 | 16.56 | 13.29 | 74.7× |
| Philosophers | 395.53 | 10.55 | 22.22 | 20.93 | 37.5× |
| TwoPhaseCommit | 1,171.15 | 23.85 | 36.00 | 32.35 | 49.1× |
| EWD840 | 4,647.72 | 41.43 | 107.84 | 71.92 | 112.2× |

**This times action expansion and counting successes only.** Veil starts from
typed states and builds transition lists. Native code starts from prepacked
words and writes one slot per rule. Conversions, full output comparison,
invariant checks, hashing, deduplication and BFS are excluded. The 112×
measurement does not establish a whole-checker speedup. The strong C result
makes joint optimization of many rules a useful next step for assembly.

### Reproduce the compiler experiment

From the repository root, use Python 3, Veil's Lean toolchain, Linux Clang
with LLD and QEMU user mode for the other ISA. Pick a fresh output directory.

```sh
python3 Benchmarks/ActionCodegen/run.py --out .lake/actions-run
Benchmarks/ActionCodegen/verify.sh .lake/actions-run
```

The first command generates code, builds the Veil oracle, tests the linked
files and writes timings and Lean sources. Use `--only simple` for a quick run,
`--native-only` to skip cross-execution, or `--rounds 0` to skip timing.
The second command builds [pinned research dependencies](../verify-native.sh)
outside Veil's Lake graph, audits the common lemmas and checks the generated
files. Inspect the printed axioms and which theorems are present. Running it
without a directory checks just the common proofs.

For another closed instance, pass the Lean module, namespace and system
expression. Generation alone skips linking, byte extraction, exhaustive
comparison and timing.

```sh
python3 Benchmarks/ActionCodegen/run.py --generate-only \
  --instance Examples.TLA.EWD840 EWD840 \
  'EWD840.enumerableTransitionSystem 6 Color_IndT {}'
```

The current fragment supports finite scalars, `Fin` and sized Veil arrays
with at most 63 packed bits. It rejects unsupported reductions, assertion
failures, divergence and empty rule sets. Limits include 256 values per
cell, 1,024 labels, 1,024 outcomes per path and 4,096 symbolic nodes.
Exhaustive runs are capped at 1,048,576 inputs.

See the [Morrison and Breitner research notes](../KeptMarks/README.md#lessons-from-other-verified-programs)
and [Lace visited-map benchmarks](../CachedMapShard/README.md) for context.
