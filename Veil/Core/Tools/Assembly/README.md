# Assembly checkers

The engines and their Lean proofs live with the corresponding model checker.

| Command | Verified x86-64 code | Verified ARM64 code | Theorem for a linked model |
| --- | --- | --- | --- |
| [`#model_check assembly`](../ModelChecker/Concrete/Assembly/README.md) | [FIFO](../ModelChecker/Concrete/Assembly/CodeX64.lean) | [FIFO](../ModelChecker/Concrete/Assembly/CodeArm64.lean) | [`binary_correct`](../ModelChecker/Concrete/Assembly/Compare.lean.in) |
| [`#temporal_check assembly`](../LivenessMC/Assembly/README.md) | [FIFO monitor](../LivenessMC/Assembly/Cycle/Packed/X64/Monitor.s) | [FIFO monitor](../LivenessMC/Assembly/Cycle/Packed/Arm64/Monitor.s) | [`linked_correct`](../LivenessMC/Assembly/Cycle/Packed/templates/Check.lean.in) |

After `#gen_spec`, either command runs the host assembly with a trusted
compiled model. The temporal command runs the experimental linear-space
SCC search. Its generated proof task uses the accepting-cycle search
with a proof of completion. Both commands create a task under `assembly/`. Give the task's
`AGENT.md` to an agent to write and prove a faster model implementation.
The generated `Check.lean` files fix the theorem for each architecture.

This directory contains shared tools. [workspace.py](workspace.py) prepares
the task without overwriting existing work. [image.py](image.py) and
[elf.py](elf.py) bind the model and engine to the bytes of a linked function.
[library.py](library.py) builds the standalone proof modules with the
[pinned Kraken revision](kraken.sh). Verify only submissions you trust to
run locally. Lean elaboration can execute arbitrary code.

From the repository root, run these checks on Linux with Python 3.10+,
Clang, LLD and the project's Lean toolchain.

```sh
lake build VeilTest.Regression.AssemblyCompiled
python3 Veil/Core/Tools/Assembly/test_workspace.py
python3 Veil/Core/Tools/Assembly/test.py
python3 Veil/Core/Tools/LivenessMC/Assembly/Cycle/test.py
python3 Veil/Core/Tools/LivenessMC/Assembly/SCC/test.py
```
