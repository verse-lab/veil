"""Link the interned Lasso routines, run the ELF and verify its function images."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "Assembly"))
import image
import library
import pass_asm

# Both architectures share logical modules. All theorems for one architecture
# import a single quotation of the full linked pass, including its helpers.
ROUTINES = {
    "Intern": ("intern", "Intern", ["InternTable"], ["intern"]),
    "Update": ("merge", "Merge", ["Merge"], ["update", "pop", "combine", "update_entry", "merge_entry"]),
    "Scan": ("scan", "Scan", ["Scan", "ScanFrame", "Region"], ["scan", "scan_entry"]),
    "Dispatch": ("dispatch", "Dispatch", ["Dispatch", "RetainFrame", "Header"], ["dispatch", "dispatch_entry", "route_edge", "retain"]),
    "Stack": ("push", "Stack", ["Stack", "CallerMemory"], ["push", "push_entry", "push_full"]),
    "Flush": ("flush", "Flush", ["Flush", "Restore"], ["flush", "found", "flush_call"]),
    "Select": ("select", "Select", ["Select", "Input"], ["select", "shift", "select_call", "shift_select"]),
}


PROOFS = {**ROUTINES, "Roots": (None, None, ["Roots"], ["roots"]),
          "Boundary": (None, None, ["Boundary"], ["entry", "return", "empty", "full", "pass"])}
CALLERS = {
    "Update": ["Combine"], "Dispatch": ["Caller", "Retain"], "Stack": ["Caller"], "Scan": ["Linked", "Caller"],
    "Select": ["Shift"], "Flush": ["Caller"],
}


def render(arch, text, lines):
    if arch == "X64":
        names = ("X64", "SysV", "rsi", "rdx", "rcx", "rax", "rdx")
    else:
        names = ("AArch64", "AAPCS64", "X1", "X2", "X3", "X0", "X1")
    text = text.replace("@ARCH@", arch)
    for var, name in zip(("CPU", "ABI", "LEN", "LOW", "ALIVE", "FST", "SND"), names):
        text = text.replace(f"@{var}@", name)
    cpu = ("rbx", "rdi", "_", "BitVec.zero 64", "(!(v == BitVec.zero 64))", ", BitVec.zero") \
        if arch == "X64" else ("X19", "X0", "", "0", "(v != 0)", "")
    for var, name in zip(("CTX", "ARG", "FLAGS", "ZERO", "NEZERO", "BV"), cpu):
        text = text.replace(f"@{var}@", name)

    text = text.replace("@DF@", "df," if arch == "X64" else "")
    text = text.replace("@FWD@", "df " if arch == "X64" else "")
    text = text.replace("@RESTORED@", "(df.trans inside.df.symm) " if arch == "X64" else "")
    text = text.replace("@FORWARD@", "inv.df " if arch == "X64" else "")

    def pc(match):
        name, _, delta = match[1].partition("+")
        return str(lines.index(name + ":") + int(delta or 0))

    return re.sub(r"@pc:([a-z0-9_+]+)@", pc, text)


def build(arch, out, cross):
    routines = {}
    chunks = []
    for folder, (op, stem, _, _) in ROUTINES.items():
        name = "lasso_" + op
        source = HERE / folder / arch / f"{stem}.s"
        body = image._actions(source, arch)
        chunks.append(f".globl {name}\n.type {name},%function\n"
                      f"{body}.size {name},.-{name}\n")
        routines[folder] = (name, body, source)
    asm, exe = out / "kernels.s", out / "test"
    driver = pass_asm.emit(arch)
    asm.write_text(".text\n.balign 4\n.globl lasso_pass\n.type lasso_pass,%function\n" +
                   driver + "".join(chunks) + ".size lasso_pass,.-lasso_pass\n" +
                   '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-static"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}"])
    subprocess.run(["clang", *flags, asm, HERE / "Test.c", "-o", exe], check=True)
    complete = driver + "".join(body for _, body, _ in routines.values())
    (out / "pass.s").write_text(complete)
    image.bind(arch, exe, out, "lasso_pass", complete, asm)
    check_binding(arch, exe, out, complete)
    quote = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
    quote = quote.replace("GenericLace.Native.", "GenericLasso.Interned.")
    (out / "PassImage.lean").write_text(quote.replace("LaceImage", "PassImage"))
    return exe


def check_binding(arch, exe, out, complete):
    """A changed byte anywhere in the controller or its helpers must be rejected."""
    machine = image.TARGETS[arch][1]
    symbols = ["lasso_pass", *("lasso_" + op for op, *_ in ROUTINES.values())]
    raw = bytearray(exe.read_bytes())
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        damaged = Path(tmp) / "changed"
        for symbol in symbols:
            offset, _, _ = image.function(exe, machine, symbol)
            raw[offset] ^= 1
            damaged.write_bytes(raw)
            raw[offset] ^= 1
            try:
                image.bind(arch, damaged, Path(tmp), "lasso_pass", complete, out / "kernels.s")
            except ValueError as exc:
                if "linked lasso_pass does not match" not in str(exc):
                    raise
            else:
                raise ValueError(f"{arch} accepted modified {symbol} bytes")
    print(f"{arch} rejected {len(symbols)} modified function images", flush=True)


def common(folder, root, paths):
    for name in PROOFS[folder][2]:
        library.compile_module(HERE / folder / f"{name}.lean", root, paths, quiet=True)


def program(arch, root, paths):
    out = root / arch
    paths = os.pathsep.join([str(out), str(root), paths])
    library.compile_module(HERE / "Encoding" / f"PassEncoding{arch}.lean", out, paths, quiet=True)
    library.compile_module(out / "PassImage.lean", out, paths, quiet=True)


def check(arch, folder, root, paths):
    out = root / arch
    lines = (out / "pass.s").read_text().splitlines()
    paths = os.pathsep.join([str(root), str(out), paths])
    prefix = f"GenericLasso.Interned.{arch}."
    nested = folder in ("Update", "Dispatch")
    if nested:
        prefix += folder + "Block."
    modules = ["Proof", *CALLERS.get(folder, [])]
    for part in modules:
        candidates = [where / (part + ext) for where in (HERE / folder / arch, HERE / folder)
                      for ext in (".lean", ".lean.in")]
        source = next(path for path in candidates if path.exists())
        text = render(arch, source.read_text(), lines)
        for dependency in modules:
            text = text.replace(f"import {dependency}\n", f"import {folder}{dependency}\n")
        if nested:
            begin = "@[expose] public section"
            text = text.replace(begin, f"{begin}\nnamespace {prefix[:-1]}", 1)
            text += f"\nend {prefix[:-1]}\n"
        module = folder + part
        src = out / (module + ".lean")
        src.write_text(text)
        library.compile_module(src, out, paths, quiet=True)
    names = ", ".join(f"``{prefix}linked_{n}" for n in PROOFS[folder][3])
    (out / f"{folder}Audit.lean").write_text(f"""import {module}
open Lean in
run_meta do
  for decl in [{names}] do
    let used ← collectAxioms decl
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms in {{decl}}: {{used}}"
    IO.println s!"{arch} {{decl}} uses {{used}}"
""")
    library.compile_module(out / f"{folder}Audit.lean", out, paths)


def combined(arch, root, paths):
    out = root / arch
    paths = os.pathsep.join([str(root), str(out), paths])
    lines = (out / "pass.s").read_text().splitlines()
    for folder, name, module in [
        ("Scan", "Closure", "Closure"), ("Flush", "AfterClose", "AfterClose"),
        ("Boundary", "State", "BoundaryState"), ("Boundary", "Start", "BoundaryStart"),
        ("Boundary", "Resume", "BoundaryResume"), ("Boundary", "Restart", "BoundaryRestart"),
        ("Dispatch", "Run", "DispatchRun"), ("Dispatch", "Edges", "DispatchEdges"),
        ("Boundary", "Child", "BoundaryChild"), ("Boundary", "Expand", "BoundaryExpand"),
        ("Dispatch", "Seen", "DispatchSeen"), ("Boundary", "Parent", "BoundaryParent"),
        ("Boundary", "Begin", "BoundaryBegin"), ("Flush", "Finish", "Finish"), ("Boundary", "Packed", "BoundaryPacked"),
        ("Loop", "Again", "PassAgain"),
        ("Loop", "Fresh", "PassFresh"),
        ("Loop", "Begin", "PassBegin"),
        ("Loop", "Session", "PassSession"), ("Loop", "Induction", "PassInduction"),
        ("Loop", "Release", "PassReleaseISA"), ("Loop", "Close", "PassClose"),
        ("Loop", "Verified", "PassVerified"),
        ("Loop", "Compose", "PassCompose"),
        ("Prune", "Candidate", "PruneCandidate"),
    ]:
        src = out / f"{module}.lean"
        source = HERE / folder / arch / f"{name}.lean.in"
        if not source.exists():
            source = HERE / folder / f"{name}.lean.in"
        src.write_text(render(arch, source.read_text(), lines))
        library.compile_module(src, out, paths, quiet=True)
    imports = "".join(f"import {folder}Audit\n" for folder in PROOFS)
    audit = out / "All.lean"
    audit.write_text(imports + f"""import AfterClose
import BoundaryRestart
import BoundaryExpand
import DispatchSeen
import BoundaryPacked
import BoundaryParent
import BoundaryBegin
import PassAgain
import PassFresh
import PassBegin
import PassVerified
import PassCompose
import PruneCandidate

open Lean GenericLasso.Interned.{arch} in
run_meta do
  for decl in [``linked_close, ``linked_after_close, ``linked_root_body, ``linked_start,
      ``linked_expand, ``linked_release, ``linked_pending, ``linked_routes, ``linked_live,
      ``linked_nonroot, ``linked_push_body, ``linked_restart_body, ``linked_restart,
      ``linked_discard, ``linked_finish, ``linked_skip, ``linked_seen, ``linked_child,
      ``linked_materialize, ``linked_expand_child, ``linked_packed_finish,
      ``linked_begin, ``linked_parent, ``linked_again, ``linked_up,
      ``linked_request, ``linked_receive, ``linked_roots_next,
      ``continue_pass, ``linked_streettRunM, ``linked_with_handlers,
      ``linked_candidateRunM, ``linked_candidate_with_handlers] do
    let used ← collectAxioms decl
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms in {{decl}}: {{used}}"
    IO.println s!"{arch} {{decl}} uses {{used}}"
""")
    library.compile_module(audit, out, paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=1024, help="number of on-demand differential searches")
    parser.add_argument("--arm-sysroot", type=Path, help="also check AArch64 under QEMU")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("--trials must be positive")
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    targets = {native: None}
    if args.arm_sysroot and native == "X64":
        targets["Arm64"] = args.arm_sysroot.resolve()
    paths = {arch: library.prepare(arch) for arch in targets}
    root = Path(tempfile.mkdtemp(prefix="interned-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    expected = subprocess.check_output(["lean", "--run", HERE / "Oracle.lean", str(args.trials)],
        env={**os.environ, "LEAN_PATH": paths[native]}, text=True).splitlines()
    if len(expected) != args.trials:
        raise ValueError(f"expected {args.trials} reference traces, got {len(expected)}")
    for arch, cross in targets.items():
        (root / arch).mkdir()
        exe = build(arch, root / arch, cross)
        actual = subprocess.check_output([*([args.qemu] if cross else []), exe, str(args.trials)],
                                         text=True).splitlines()
        for i, (a, e) in enumerate(zip(actual, expected, strict=True)):
            if a != e:
                raise ValueError(f"{arch} mismatch on trial {i}\nLean {e}\nAssembly {a}")
        print(f"{arch} matched streettRunM for {len(actual)} passes", flush=True)
    verify_pass(root, targets, paths, native)


def verify_pass(root, targets, paths, native, *, quoted=False):
    """Check all the pass proofs for the executable quoted in each target directory."""
    with ThreadPoolExecutor(max_workers=2) as pool:
        shared = os.pathsep.join([str(root), paths[native]])
        if not quoted:
            list(pool.map(lambda arch: program(arch, root, paths[arch]), targets))
        common("Stack", root, shared)
        list(pool.map(lambda f: common(f, root, shared), [f for f in PROOFS if f != "Stack"]))
        for name in ("Pass", "Close", "Counts", "Recorded", "Scan/Retained", "Boundary/StartMemory",
                     "Boundary/ResumeMemory", "Boundary/Reuse", "Boundary/ChildMemory",
                     "Boundary/ExpansionMemory", "Flush/Component", "RecordedInv", "Boundary/Slices",
                     "Boundary/Cut", "Boundary/Witness", "Boundary/Stem", "Boundary/RootList", "Boundary/ParentMemory",
                     "Loop/PassTrace", "Loop/PassHistory", "Loop/PassBuffer", "Loop/PassInvariant",
                     "Loop/PassArena", "Loop/PassControl", "Loop/PassEdgeMemory",
                     "Loop/PassLease", "Loop/PassChild", "Loop/PassDelivery", "Loop/PassAppend",
                     "Loop/PassRoots", "Loop/PassReclaim", "Loop/PassClosing",
                     "Loop/PassRelease", "Loop/PassSelection", "Loop/PassFrame",
                     "Loop/PassReuse", "Loop/PassCandidate", "Prune/Drain", "Prune/CandidatePass"):
            if quoted and (root / (Path(name).name + ".olean")).exists():
                continue
            # A common module shadowing an imported library can create a cycle
            # during .olean loading, before Lean has a chance to diagnose it.
            for path in shared.split(os.pathsep):
                if (Path(path) / (Path(name).name + ".olean")).exists():
                    raise ValueError(f"{name} shadows a compiled module in {path}")
            library.compile_module(HERE / f"{name}.lean", root, shared, quiet=True)
        library.compile_module(HERE / "AuditPass.lean", root, shared)
        jobs = [pool.submit(check, arch, f, root, paths[arch]) for f in PROOFS for arch in targets]
        for job in jobs:
            job.result()
        list(pool.map(lambda arch: combined(arch, root, paths[arch]), targets))


if __name__ == "__main__":
    main()
