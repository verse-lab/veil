# Assembly checkers

The engines and their Lean proofs live with the corresponding model checker.

| Command | Assembly for x86-64 | Assembly for ARM64 | Theorem for a linked model |
| --- | --- | --- | --- |
| [`#model_check assembly`](../ModelChecker/Concrete/Assembly/README.md) | [FIFO](../ModelChecker/Concrete/Assembly/CodeX64.lean) | [FIFO](../ModelChecker/Concrete/Assembly/CodeArm64.lean) | [`linked_correct`](../ModelChecker/Concrete/Assembly/templates/Check.lean.in) |
| [`#temporal_check assembly`](../LivenessMC/Assembly/README.md) | [SCC](../LivenessMC/Assembly/SCC/X64/Engine.s) | [SCC](../LivenessMC/Assembly/SCC/Arm64/Engine.s) | [`linked_correct`](../LivenessMC/Assembly/SCC/Check.lean.in) |

After `#gen_spec`, either command runs the host assembly with a trusted
compiled model. It also creates a task under `assembly/`. Give the task's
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
python3 Veil/Core/Tools/LivenessMC/Assembly/SCC/test.py
```
