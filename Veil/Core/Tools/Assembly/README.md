# Assembly checkers

The engines and their Lean proofs live with the corresponding model checker.

| Command | Verified code for x86-64 and ARM64 | Theorem for a linked model |
| --- | --- | --- |
| [`#model_check assembly`](../ModelChecker/Concrete/Assembly/README.md) | FIFO for [x86-64](../ModelChecker/Concrete/Assembly/CodeX64.lean) and [ARM64](../ModelChecker/Concrete/Assembly/CodeArm64.lean) | [`binary_correct`](../ModelChecker/Concrete/Assembly/Compare.lean.in) |
| [`#temporal_check assembly`](../LivenessMC/Assembly/README.md) | [Interned DFS, fairness and witnesses](../LivenessMC/Assembly/Interned/README.md) | [`Complete.binary_veil`](../LivenessMC/Assembly/Interned/Outer/Binary.lean.in) |

After `#gen_spec`, either command runs the host assembly with a trusted
[compiled model and C adapter](../ModelChecker/Concrete/Assembly/Compiled/README.md).
Both commands create a task under `assembly/`. Give the task's `AGENT.md`
to an agent to write and prove a faster model implementation. The [temporal task](../LivenessMC/Assembly/Interned/Compiled/README.md)
checks the combined program against the interned Lasso theorem.
The optional `cycle.py --product` workflow uses a separate [FIFO monitor](../LivenessMC/Assembly/README.md#fifo-with-an-accepting-cycle-monitor).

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
python3 -B Veil/Core/Tools/LivenessMC/Assembly/Interned/Linked/check.py
python3 Veil/Core/Tools/LivenessMC/Assembly/Cycle/test.py
python3 Veil/Core/Tools/LivenessMC/Assembly/SCC/test.py
```
