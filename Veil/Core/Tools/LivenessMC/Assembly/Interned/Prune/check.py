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


def build(arch, out, cross):
    asm, exe = out / "prune.s", out / "test"
    body = image._actions(HERE / arch / "Prune.s", arch) + image._actions(HERE / arch / "Keep.s", arch)
    asm.write_text(".text\n.balign 4\n.globl lasso_offer,lasso_next,lasso_filter\n"
                   ".type lasso_offer,%function\n.type lasso_next,%function\n.type lasso_filter,%function\n" + body +
                   ".size lasso_filter,.-lasso_filter\n.size lasso_next,.-lasso_next\n.size lasso_offer,.-lasso_offer\n"
                   '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-static"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}"])
    subprocess.run(["clang", *flags, asm, HERE / "Test.c", "-o", exe], check=True)
    image.bind(arch, exe, out, "lasso_offer", body, asm)
    quote = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
    quote = quote.replace("GenericLace.Native.", "GenericLasso.Interned.")
    (out / "PruneImage.lean").write_text(quote.replace("LaceImage", "PruneImage"))
    return exe


def render(arch, out):
    lines = (image._actions(HERE / arch / "Prune.s", arch) + image._actions(HERE / arch / "Keep.s", arch)).splitlines()
    for module in ("Proof", "Linked", "Keep"):
        src = HERE / arch / f"{module}.lean.in"
        if not src.is_file():
            src = HERE / f"{module}.lean.in"
        text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], src.read_text())
        (out / f"Prune{module}.lean").write_text(dfs.render(arch, text, lines))


def verify(arch, root, paths, cross, qemu):
    out = root / arch
    out.mkdir()
    exe = build(arch, out, cross)
    subprocess.run([*([qemu] if cross else []), exe], check=True)
    render(arch, out)
    paths = os.pathsep.join([str(root), str(out), paths])
    library.compile_module(HERE.parent / "Encoding" / f"PassEncoding{arch}.lean", out, paths, quiet=True)
    for name in ("PruneImage", "PruneProof", "PruneKeep", "PruneLinked"):
        library.compile_module(out / f"{name}.lean", out, paths, quiet=name not in ("PruneLinked",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path)
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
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
    for name in ("Options", "Queue", "Schedule", "Drain", "Keep", "KeepMemory"):
        library.compile_module(HERE / f"{name}.lean", root, common)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, a, root, paths[a], cross, args.qemu) for a, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
