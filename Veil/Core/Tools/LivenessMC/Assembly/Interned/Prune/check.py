"""Link and check the interned Lasso candidate queue on x86-64 and AArch64."""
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
sys.path.insert(0, str(HERE.parent))
import check as dfs
from check import image, library


def program(arch):
    return "".join(image._actions(HERE / arch / name, arch)
                   for name in ("Prune.s", "Keep.s", "Start.s", "Capture.s"))


def build(arch, out, cross):
    asm, exe = out / "prune.s", out / "test"
    body = program(arch)
    symbols = ["lasso_offer", "lasso_next", "lasso_filter", "lasso_restart", "lasso_capture"]
    declarations = "".join(f".globl {name}\n.type {name},%function\n" for name in symbols)
    lengths = "".join(f".size {name},.-{name}\n" for name in symbols)
    asm.write_text(".text\n.balign 4\n" + declarations + body + lengths +
                   '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-static"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}"])
    # Reuse the DFS assembly from its own driver and bind both groups at their
    # final addresses in the executable that runs the combined rechecks.
    base = out / "dfs"
    base.mkdir(exist_ok=True)
    dfs.build(arch, base, cross)
    subprocess.run(["clang", *flags, base / "kernels.s", asm, HERE / "Test.c", HERE / "Recheck.c",
                    "-o", exe], check=True)
    full = (base / "pass.s").read_text()
    image.bind(arch, exe, out, "lasso_pass", full, base / "kernels.s")
    quote = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
    quote = quote.replace("GenericLace.Native.", "GenericLasso.Interned.")
    (out / "PassImage.lean").write_text(quote.replace("LaceImage", "PassImage"))
    (out / "pass.s").write_text(full)
    image.bind(arch, exe, out, "lasso_offer", body, asm)
    quote = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
    quote = quote.replace("GenericLace.Native.", "GenericLasso.Interned.")
    (out / "PruneImage.lean").write_text(quote.replace("LaceImage", "PruneImage"))
    return exe


def render(arch, out):
    lines = (program(arch)).splitlines()
    for module in ("Proof", "Linked", "Keep", "Restart", "Capture"):
        src = HERE / arch / f"{module}.lean.in"
        if not src.is_file():
            src = HERE / f"{module}.lean.in"
        text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], src.read_text())
        (out / f"Prune{module}.lean").write_text(dfs.render(arch, text, lines))


def verify(arch, root, paths, cross, qemu, expected):
    out = root / arch
    out.mkdir()
    exe = build(arch, out, cross)
    cmd = [*([qemu] if cross else []), exe]
    subprocess.run(cmd, check=True)
    actual = subprocess.check_output([*cmd, str(len(expected))], text=True).splitlines()
    for i, (a, e) in enumerate(zip(actual, expected, strict=True)):
        if a != e:
            raise ValueError(f"{arch} recheck mismatch on trial {i}\nLean {e}\nAssembly {a}")
    print(f"{arch} matched the Lean pass and pruneLoopM on {len(actual)} searches", flush=True)
    render(arch, out)
    paths = os.pathsep.join([str(root), str(out), paths])
    dfs.program(arch, root, paths)
    for name in ("PruneImage", "PruneProof", "PruneKeep", "PruneRestart", "PruneCapture", "PruneLinked"):
        library.compile_module(out / f"{name}.lean", out, paths, quiet=name not in ("PruneLinked",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=1024)
    parser.add_argument("--arm-sysroot", type=Path)
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    if args.trials < 1:
        parser.error("--trials must be positive")
    targets = {native: None}
    if args.arm_sysroot and native == "X64":
        targets["Arm64"] = args.arm_sysroot.resolve()
    paths = {arch: library.prepare(arch) for arch in targets}
    root = Path(tempfile.mkdtemp(prefix="prune-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    common = os.pathsep.join([str(root), paths[native]])
    for module in ("Scan/Scan", "Scan/ScanFrame", "Select/Select", "Close", "Pass",
                   "Stack/Stack", "Scan/Region", "Flush/Flush", "Flush/Restore", "Scan/Retained"):
        library.compile_module(HERE.parent / f"{module}.lean", root, common, quiet=True)
    for name in ("Options", "Queue", "Schedule", "Drain", "Keep", "KeepMemory", "PruneStart", "Order", "CaptureMemory"):
        library.compile_module(HERE / f"{name}.lean", root, common)
    expected = subprocess.check_output(["lean", "--run", HERE / "Recheck.lean", str(args.trials)],
        env={**os.environ, "LEAN_PATH": common}, text=True).splitlines()
    if len(expected) != args.trials:
        raise ValueError("unexpected number of Lean recheck traces")
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, a, root, paths[a], cross, args.qemu, expected) for a, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
