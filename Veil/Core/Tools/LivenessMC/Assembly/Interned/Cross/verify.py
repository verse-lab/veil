"""Eager Dijkstra DFS of the non-pruning Lasso route."""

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
BASE = HERE.parent
sys.path.insert(0, str(BASE))
sys.path.insert(1, str(HERE))
import check as dfs
from check import image, library


def labels(text):
    return [s[:-1] for s in text.splitlines() if s.endswith(":")]


def namespaced(text, mapping):
    return re.sub(r"[a-zA-Z_][a-zA-Z0-9_]*", lambda m: mapping.get(m[0], m[0]), text)


def program(arch):
    driver = dfs.pass_asm.emit(arch, "Cross/Driver.txt", "cross")
    update = image._actions(HERE / arch / "Update.s", arch)
    helpers = {}
    mapping = {}
    for folder in ("Stack", "Dispatch", "Flush"):
        op, stem, _, _ = dfs.ROUTINES[folder]
        body = image._actions(BASE / folder / arch / f"{stem}.s", arch)
        for label in labels(body):
            mapping[label] = "lasso_cross_" + op if label == "lasso_" + op else "cross_" + label
        helpers[folder] = namespaced(body, mapping)
    return driver + update + "".join(helpers.values()), mapping


def build(arch, out, cross):
    out.mkdir(parents=True, exist_ok=True)
    body, _ = program(arch)
    asm = out / "cross.s"
    asm.write_text(".text\n.balign 4\n.globl lasso_cross\n.type lasso_cross,%function\n"
        ".globl lasso_cross_update\n" + body + ".size lasso_cross,.-lasso_cross\n"
        '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-static"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}"])
    exe = out / "test"
    subprocess.run(["clang", *flags, asm, HERE / "Test.c", "-o", exe], check=True)
    image.bind(arch, exe, out, "lasso_cross", body, asm)
    text = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
    text = text.replace("GenericLace.Native.", "GenericLasso.Interned.")
    (out / "DijkstraImage.lean").write_text(text.replace("LaceImage", "DijkstraImage"))
    return exe


def reference(paths, trials):
    return subprocess.check_output(["lean", "--run", HERE / "Oracle.lean", str(trials)], text=True,
        env={**os.environ, "LEAN_PATH": paths}).splitlines()


def run(arch, exe, cross, qemu, expected):
    cmd = [*([qemu] if cross else []), exe, str(len(expected))]
    got = subprocess.check_output(cmd, text=True).splitlines()
    for i, (a, b) in enumerate(zip(expected, got, strict=True)):
        if a != b:
            raise ValueError(f"{arch} mismatch at trial {i}\nLean {a}\nAssembly {b}")
    print(f"{arch} Dijkstra matched Lasso for {len(got)} trials", flush=True)


def render(arch, out, name):
    body, mapping = program(arch)
    if name == "Dispatch":
        text = (BASE / name / arch / "Proof.lean.in").read_text()
        text = namespaced(text, mapping).replace("PassImage", "DijkstraImage")
        namespace = f"GenericLasso.Interned.{arch}.Cross.DispatchBlock"
        text = text.replace("@[expose] public section", f"@[expose] public section\nnamespace {namespace}")
        text += f"\nend {namespace}\n"
    else:
        text = (HERE / f"{name}.lean.in").read_text()
    if name == "Boundary":
        # ABI saves, control selection, restore and return are the same
        # as for the interned pass, with the PENDING arm omitted.
        shared = (BASE / name / arch / "Proof.lean.in").read_text()
        start = shared.index("private theorem off24_8")
        selector = shared.index("  split\n", shared.index("have test :"))
        both = shared.index("  all_goals", selector)
        end = shared.index("theorem linked_full")
        proof = shared[start:selector] + "  split\n" + shared[both:end]
        proof = proof.replace("linked_", "abi_").replace("resumePC", "nextPC")
        proof = proof.replace("lasso_pass", "lasso_cross").replace("pass_", "cross_")
        text = text.replace("@ABI_PROOFS@", proof)
    if name == "Flush":
        shared = (BASE / name / arch / "Proof.lean.in").read_text()
        start = shared.index("private def active")
        stop = shared.index("/--", shared.index("private theorem run"))
        text = text.replace("@SWEEP@", namespaced(shared[start:stop], mapping))
    if name == "Invoke":
        # The same sequence fills the new frame from the row pool.
        shared = (BASE / "Stack" / arch / "Caller.lean.in").read_text()
        start = shared.index("local macro")
        stop = shared.index("/-- Start", start)
        finish = shared[start:stop].replace("pass_return", "cross_return")
        finish = finish.replace("pass_push+14", "cross_push+24")
        text = text.replace("@AFTER_CALL@", finish)
    if name == "Route":
        from edge import edge_proof
        text = text.replace("@EDGE@", edge_proof(arch))
    text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], text)
    mod = out / f"Cross{name}.lean"
    mod.write_text(dfs.render(arch, text, body.splitlines()))
    return mod


def verify_image(arch, out, paths):
    library.compile_module(BASE / "Encoding" / f"PassEncoding{arch}.lean", out, paths, quiet=True)
    library.compile_module(out / "DijkstraImage.lean", out, paths, quiet=True)


def verify_common(root, paths):
    for name in ("Trace", "RootStack", "RootMemory", "Heap", "Invariant", "RootCursor",
                 "PushMemory", "FlushMemory", "PopMemory", "Readback", "RouteMemory",
                 "MergeMemory", "RequestMemory", "RetainMemory"):
        library.compile_module(HERE / f"{name}.lean", root, paths, quiet=True)


def verify_proofs(arch, out, paths):
    for name in ("Api", "Boundary", "Roots", "Push", "Flush", "Dispatch", "Update", "Route",
                 "DispatchRun", "Result", "Pop", "Merge", "Invoke", "Request", "Retain", "Verified"):
        library.compile_module(render(arch, out, name), out, paths, quiet=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path)
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument("--trials", type=int, default=1024)
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    if args.trials < 1:
        parser.error("--trials must be positive")
    targets = {native: None}
    if native == "X64" and args.arm_sysroot:
        targets["Arm64"] = args.arm_sysroot.resolve()
    paths = {arch: library.prepare(arch) for arch in targets}
    root = Path(tempfile.mkdtemp(prefix="lasso-cross-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    expected = reference(paths[native], args.trials)
    if len(expected) != args.trials:
        raise ValueError(f"expected {args.trials} Lean traces")

    def verify(arch):
        out = root / arch
        exe = build(arch, out, targets[arch])
        run(arch, exe, targets[arch], args.qemu, expected)
        verify_image(arch, out, os.pathsep.join([str(out), paths[arch]]))

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(verify, targets))


if __name__ == "__main__":
    main()
