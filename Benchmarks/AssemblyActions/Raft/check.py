"""Verify the Raft actions against their own linked test executable."""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

import receive
import native
import script
import full_image

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "Veil/Core/Tools/Assembly"))
SNAPSHOTS = HERE.parents[2] / "Veil/Core/Tools/ModelChecker/Concrete/Assembly/Snapshots"
sys.path.insert(0, str(SNAPSHOTS))
import image
import library
import intern
import dispatch

MODULES = [
    "TimeoutWord", "TimeoutModel", "Rows", "RowsMemory", "RowsModel",
    "NetworkWord", "NetworkModel", "Packets", "PacketsModel",
    "ClientWord", "ClientModel", "Append", "AppendModel",
    "RaftElectionWord", "RaftElectionModel", "Election", "ElectionModel",
    "Vote", "VoteModel", "Replicate", "ReplicateModel", "Commit", "CommitModel",
    "Receive", "ReceiveBatch", "ReceiveModel", "ReceiveEffects", "ReceiveDecode", "Actions",
    "InvariantWord", "InvariantModel", "Validate", "ValidateModel",
    "Initialize", "InitializeModel", "StateWords", "StateModel", "StateInit", "StateStorage", "StateRead", "StateIntern",
    "Gather", "GatherModel", "History", "HistoryModel", "ImageWidths",
    "Cursor", "CursorModel", "Controller", "ControllerFlow", "ControllerState",
]
ROUTINES = [
    ("raft_local", "Rows"), ("raft_packets", "Packets"), ("raft_append", "Append"),
    ("raft_elect", "Elect"), ("raft_vote", "Vote"), ("raft_replicate", "Replicate"),
    ("raft_commit", "Commit"), ("raft_receive", "Receive"),
    ("raft_validate", "Validate"),
    ("raft_init", "Initialize"),
    ("raft_gather", "Gather"),
    ("raft_history", "History"),
    ("raft_cursor", "Cursor"),
]


def specialize(arch, template, *, multiline=False):
    target = ("X64", "SysV", "rsi", "rdx", "rcx", "r8", "r9") if arch == "X64" else (
        "AArch64", "AAPCS64", "X1", "X2", "X3", "X4", "X5")
    result = template.replace("@ARCH@", arch)
    result = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1 if arch == "X64" else 2], result, flags=re.DOTALL if multiline else 0)
    result = result.replace("@REG0@", "rdi" if arch == "X64" else "X0")
    for name, value in zip(["CPU", "ABI", "REG1", "REG2", "REG3", "REG4", "REG5"], target):
        result = result.replace(f"@{name}@", value)
    return result


def render(arch, module):
    return specialize(arch, (HERE / f"{module}Link.lean.in").read_text())


def routine(arch, module, source):
    if module == "Receive":
        body = receive.procedure(arch)
        proof = specialize(arch, receive.proof(arch))
    else:
        body = image._actions(source, arch)
        shared = HERE / f"{module}Proof.lean.in"
        proof = specialize(arch, shared.read_text()) if shared.exists() else (source.parent / shared.name).read_text()
    if module == "Validate":
        head, block = proof.split("@BEGIN_TERM@")
        block, tail = block.split("@END_TERM@")
        variants = []
        for term in range(3):
            flags = ", ".join("rfl" if j == term else f"h{j}" for j in range(3))
            variants.append(block.replace("@T@", str(term)).replace("@FLAGS@", flags)
                            .replace("@STEPS@", "2" if term == 0 else "3"))
        proof = head + "".join(variants) + tail
    if "@LOOKUP@" in proof:
        body += image._actions(source.parent / "Lookup.s", arch)
        proof = proof.replace("@LOOKUP@", (source.parent / "Lookup.lean.in").read_text())
    if module == "Replicate":
        body = body.replace("vote_", "rep_lookup_")
        proof = proof.replace("@pc:vote_", "@pc:rep_lookup_")
    lines = body.splitlines()
    proof = re.sub(r"@pc:([a-zA-Z0-9_]+)@", lambda m: str(lines.index(m[1] + ":")), proof)
    return body, proof


def execution(arch, program):
    """Reuse each leaf ABI verbatim, changing its machine program and entry proof."""
    lifted = []
    for module, params, argc in [
        ("Rows", "i op", 4), ("Packets", "duplicate", 6), ("Append", "i", 4),
        ("Elect", "i", 3), ("Vote", "i j spare", 4), ("Replicate", "i j spare", 4),
        ("Commit", "i", 4), ("Receive", "", 8),
    ]:
        source = render(arch, module)
        ns = source.split("namespace ")[1].splitlines()[0]
        preamble = source.split("namespace ")[1].split("set_option")[0].strip()
        returns = source.split("def Returns ")[1].split("\n\n")[0]
        signature = returns.split(" : Prop :=")[0]
        returns = returns.split("encoding code = some bytes ∧\n")[1]
        returns = returns.replace("CallSpec code ", "CallSpec (prog LaceImage.code) ")
        returns = returns.replace("(by decide)", "(by rw [LaceImage.names]; decide +kernel)")
        args = " ".join(["th", "s", *params.split(), "expected"])
        regs = " ".join(f"x{i}" for i in range(argc))
        row = "same, " if module == "Rows" else ""
        if module == "Receive":
            signature = "{n : Nat} [NeZero n] " + signature
        lifted.append(f'''namespace {preamble}
attribute [local instance] {module}Image.layout

def FullReturns {signature} : Prop :=
{returns}

theorem lifted {signature} (h : Returns {args}) : FullReturns {args} := by
  obtain ⟨_, {row}out, call, eq⟩ := h
  refine ⟨{row}out, ?_, eq⟩
  intro {regs}
  exact {module}Image.embedded (call {regs})

end {ns}
''')
    labels = [x.strip()[:-1] for x in program.splitlines() if x.endswith(":")]
    text = specialize(arch,(HERE / "Execution.lean.in").read_text())
    return text.replace("@LIFTS@", "\n".join(lifted)).replace("@LABELS@", json.dumps(labels))


def reference(paths):
    run = subprocess.run(["lean", HERE / "Reference.lean"], env={**os.environ, "LEAN_PATH":paths},
                         check=True, stdout=subprocess.PIPE, text=True)
    lines = iter(run.stdout.splitlines())
    tests = []
    for line in lines:
        if not line.startswith("run "):
            raise ValueError(f"Unexpected reference output {line!r}")
        _, n, limit, fuel, size = line.split()
        tests.append((n, limit, fuel, [line] + [next(lines) for _ in range(int(size))]))
    if len(tests) != 5:
        raise ValueError("Missing Raft reference output")
    return tests


def compare(cmd, tests):
    for n, limit, fuel, expected in tests:
        args = [*cmd, n, limit, "20000", "16", "1", fuel]
        found = subprocess.check_output(args, text=True).splitlines()
        for i, (actual, wanted) in enumerate(zip(found, expected, strict=True)):
            if actual != wanted:
                raise ValueError(f"{args} snapshot {i} differs: {actual} instead of {wanted}")
        print(f"{n} servers, MaxClientRequests {limit}, {fuel} fuel, "
              f"{len(expected)-1} complete snapshots match Lean", flush=True)
    for n, cap, arena in [(1, 2, 8), (1, 100000, 1), (8192, 10000, 8)]:
        args = [*cmd, str(n), "4", str(cap), str(arena), "1"]
        run = subprocess.run(args, text=True, capture_output=True)
        if run.returncode != 2 or "exhausted" not in run.stderr:
            raise ValueError(f"Failed exhaustion check for {args}")


def verify(arch, root, paths, cross, qemu, tests):
    out = root / arch
    out.mkdir()
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}", "-static"])
    exe = out / "raft"
    units = []
    asm = out / "raft.s"
    assembler = native.Assembly(arch)
    model = assembler.emit()
    routines = [dispatch.interner(arch)]
    inputs = [HERE / "Run.c", HERE / "Test.c", "-I", SNAPSHOTS, asm]
    for name, module in ROUTINES:
        body, template = routine(arch, module, HERE / arch / f"{name}.s")
        routines.append((name + "_entry", name, body))
        units.append((name, module, body, template))
        inputs.append(HERE / f"{module}Test.c")
    asm.write_text(dispatch.program(arch,model,routines))
    subprocess.run(["clang", *flags, *inputs, "-o", exe], check=True)
    cmd = [*([qemu] if cross else []), exe]
    for size in (1, 3, 7, 127, 1021):
        subprocess.run([*cmd, str(size)], check=True)
    compare(cmd, tests)
    provider = dispatch.provider(arch, model, routines)
    image.bind(arch, exe, out, "lace", dispatch.prefix(arch)+provider, asm, fifo_actions=provider)
    (out / "LaceImage.lean").rename(out / "Program.lean")
    path = os.pathsep.join([str(out), str(root), paths])
    intern.verify(arch, root, paths, exe, out)
    for name, module, body, template in units:
        image.bind(arch, exe, out, name, body, asm)
        # Each quotation gets its own namespace so all call specifications
        # can refer to their actual entry points in this one executable.
        quotation = out / "LaceImage.lean"
        files = {"Image": quotation.read_text(), "Proof": template, "Link": render(arch, module)}
        quotation.unlink()
        for suffix, source in files.items():
            file = out / f"{module}{suffix}.lean"
            file.write_text(source.replace("LaceImage", f"{module}Image"))
            library.compile_module(file, out, path, quiet=suffix != "Link")
    for module in ["Actions", "State", "Interned"]:
        link = out / f"{module}Link.lean"
        link.write_text(render(arch, module))
        library.compile_module(link, out, path)
    print(f"Verified Raft kernel calls in {exe}", flush=True)
    library.compile_module(HERE / f"Image{arch}.lean", out, path)
    template = (out / "Program.lean").read_text()
    program, encoding = full_image.expanded(template, dispatch.prefix(arch), arch)
    symbols = {"lace_intern":"InternImage", **{name:module+"Image" for name,module in ROUTINES}}
    linked = full_image.embeddings(template, dispatch.prefix(arch), arch, routines, symbols)
    modules = [
        ("RaftProgram", program), ("LaceImage", encoding),
        ("Embedding", intern.render(arch, "Embedding")),
        ("ImageSuffix", specialize(arch, (HERE / "ImageSuffix.lean.in").read_text())),
        ("LinkedImage", linked),
    ]
    for name, text in modules:
        source = out / (name + ".lean")
        source.write_text(text)
        print(f"Checking {arch} {source.name}", flush=True)
        subprocess.run(["lean", "-s", "262144", "-R", out, "-o", out / (name + ".olean"), source],
                       env={**os.environ, "LEAN_PATH":path, "LEAN_NUM_THREADS":"2"}, check=True)
    dispatch.prove_wrapper(arch, out, path)
    for part in ["Registers", "Loads", "Math", "Shift", "Expr", "Store", "Jump", "Sign", "Lower", "Branch", "Params"]:
        source = out / f"Controller{part}.lean"
        source.write_text(specialize(arch, (HERE / (source.name + ".in")).read_text(), multiline=True))
        library.compile_module(source, out, path, quiet=part != "Expr")
    start = len((dispatch.prefix(arch)+dispatch.wrapper(arch)).splitlines())
    stop = start + len(model.splitlines())
    sources = {"ControllerModel": script.source(assembler.commands),
               "ControllerLink": script.verify(arch, start, stop)}
    for module, text in sources.items():
        source = out / (module + ".lean")
        source.write_text(text)
        subprocess.run(["lean", "-s", "262144", "-R", out, "-o", out / (module + ".olean"), source],
                       env={**os.environ, "LEAN_PATH":path, "LEAN_NUM_THREADS":"2"}, check=True)
    proof = out / "Execution.lean"
    proof.write_text(execution(arch, dispatch.prefix(arch)+provider))
    subprocess.run(["lean", "-s", "262144", "-R", out, "-o", out / "Execution.olean", proof],
                   env={**os.environ, "LEAN_PATH":path, "LEAN_NUM_THREADS":"2"}, check=True)
    print(f"Verified encoding and kernel embeddings in {exe}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path, help="also cross-check ARM64 under QEMU")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    targets = {native: None}
    if native == "X64" and args.arm_sysroot:
        targets["Arm64"] = args.arm_sysroot.resolve()
    subprocess.run(["lake", "--log-level=error", "build", "+Examples.TLA.Raft"], check=True)
    paths = {arch: library.prepare(arch) for arch in targets}
    root = Path(tempfile.mkdtemp(prefix="raft-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    common = os.pathsep.join([str(root), paths[native]])
    for module in ["Intern", "InternTable"]:
        library.compile_module(SNAPSHOTS / f"{module}.lean", root, common, quiet=True)
    for module in MODULES:
        library.compile_module(HERE / f"{module}.lean", root, common, quiet=True)
    tests = reference(common)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, arch, root, paths[arch], cross, args.qemu, tests)
                for arch, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
