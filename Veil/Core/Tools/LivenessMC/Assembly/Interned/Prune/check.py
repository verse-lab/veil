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
    full = (base / "pass.s").read_text()
    drive = dfs.pass_asm.emit(arch, "Prune/Drive.txt", "drive")
    search = out / "search.s"
    # Preserve the individual ELF symbols while giving Kraken an additional
    # symbol for the contiguous pass, queue routines and outer control loop.
    kernels = (base / "kernels.s").read_text().partition(".section .note")[0]
    kernels = kernels.replace("lasso_pass:\n", "lasso_search_image:\nlasso_pass:\n", 1)
    search.write_text(".globl lasso_search_image\n.type lasso_search_image,%function\n" +
                      kernels + declarations + body + lengths +
                      ".globl lasso_drive\n.type lasso_drive,%function\n" + drive +
                      ".size lasso_drive,.-lasso_drive\n.size lasso_search_image,.-lasso_search_image\n" +
                      '.section .note.GNU-stack,"",%progbits\n')
    subprocess.run(["clang", *flags, search, HERE / "Test.c", HERE / "Recheck.c",
                    "-o", exe], check=True)

    def bind(name, source, namespace, offset=None):
        image.bind(arch, exe, out, name, source, search)
        quote = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
        quote = quote.replace("GenericLace.Native.", "GenericLasso.Interned.")
        # Layout.take retains the entire width function, even past the
        # prefix. Sharing it lets Kraken lift the proofs to the full image.
        if offset is not None and arch == "X64":
            quote = quote.replace("public import PassEncoding", "public import DriveImage\npublic import PassEncoding")
            index = "i" if offset == 0 else f"(i + {offset})"
            quote = re.sub(r"def widths .*\ndef width .*", f"def width (i : Nat) := DriveImage.width {index}", quote)
        (out / f"{namespace}.lean").write_text(quote.replace("LaceImage", namespace))

    (out / "pass.s").write_text(full)
    (out / "drive.s").write_text(drive)
    bind("lasso_search_image", full + body + drive, "DriveImage")
    bind("lasso_pass", full, "PassImage", 0)
    bind("lasso_offer", body, "PruneImage", len(full.splitlines()))
    return exe


# Controller proofs are checked only after the nested pass. Every instruction
# address in these modules is relative to the complete linked search image.
CONTROLLER = (
    ("", ("Receive", "Resume", "Caller", "Shell", "Launch")),
    ("Dequeue", ("Record", "Pop", "Generation", "Restart", "Finish", "Candidate", "Handoff")),
    ("Pending", ("PendingSize", "PendingCapture", "PendingOffer", "PendingLink", "PendingStored")),
    ("", ("Outcome", "Model", "Round", "Next", "Advance", "Recheck", "Initial", "Search", "Binary")),
)


def controller_modules():
    for folder, names in CONTROLLER:
        for name in names:
            yield HERE / folder, name, name if folder == "Pending" else (folder or "Prune") + name


def render(arch, out):
    lines = program(arch).splitlines()
    drive = (out / "drive.s").read_text()
    linked = (out / "pass.s").read_text().splitlines() + lines + drive.splitlines()

    def emit(directory, name, module, labels):
        src = directory / arch / f"{name}.lean.in"
        if not src.is_file():
            src = directory / f"{name}.lean.in"
        text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], src.read_text())
        text = text.replace("@DRIVER@", drive)
        (out / f"{module}.lean").write_text(dfs.render(arch, text, labels))

    for name in ("Proof", "Linked", "Keep", "Restart", "Capture", "Embedded", "Width"):
        emit(HERE, name, "Prune" + name, linked if name == "Width" else lines)
    for directory, name, module in controller_modules():
        emit(directory, name, module, linked)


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
    library.compile_module(HERE.parent / "Encoding" / f"PassEncoding{arch}.lean", out, paths, quiet=True)
    for name in ("DriveImage", "PassImage", "PruneImage"):
        library.compile_module(out / f"{name}.lean", out, paths, quiet=True)
    verify_proofs(arch, out, paths)


def verify_proofs(arch, out, paths):
    """Check the rendered routines against either the standalone or combined ELF."""
    for name in ("PruneEmbedded", "PruneWidth", "PruneProof", "PruneKeep", "PruneRestart",
                 "PruneCapture", "PruneLinked"):
        library.compile_module(out / f"{name}.lean", out, paths, quiet=name not in ("PruneLinked", "PruneWidth"))


def verify_controller(root, targets, paths, native):
    """Check the linked controller against the ABI and DFS proofs."""
    common = os.pathsep.join([str(root), paths[native]])
    for module in ("Supply", "Dequeue/Partition", "Dequeue/Tags", "Dequeue/Raw",
                   "Pending/PendingSpace", "Pending/PendingSlice", "Pending/PendingWrites",
                   "Pending/Storage", "Capacity", "Archive", "Pending/Budget",
                   "Pending/PassBudget", "Pending/QueueBudget", "../Outer/OuterSearch", "../Outer/OuterMap"):
        library.compile_module(HERE / f"{module}.lean", root, common, quiet=True)

    def verify_arch(arch):
        out = root / arch
        path = os.pathsep.join([str(root), str(out), paths[arch]])
        for _, _, module in controller_modules():
            library.compile_module(out / f"{module}.lean", out, path, quiet=module != "PruneBinary")

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(verify_arch, targets))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=1024)
    parser.add_argument("--with-pass", action="store_true",
                        help="also check all DFS and restricted-pass proofs at their linked addresses")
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
    for name in ("Options", "Queue", "Schedule", "Drain", "Keep", "KeepMemory", "PruneStart", "Order", "CaptureMemory", "BucketSize"):
        library.compile_module(HERE / f"{name}.lean", root, common)
    expected = subprocess.check_output(["lean", "--run", HERE / "Recheck.lean", str(args.trials)],
        env={**os.environ, "LEAN_PATH": common}, text=True).splitlines()
    if len(expected) != args.trials:
        raise ValueError("unexpected number of Lean recheck traces")
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, a, root, paths[a], cross, args.qemu, expected) for a, cross in targets.items()]
        for job in jobs:
            job.result()
    if args.with_pass:
        dfs.verify_pass(root, targets, paths, native, quoted=True)
        verify_controller(root, targets, paths, native)


if __name__ == "__main__":
    main()
