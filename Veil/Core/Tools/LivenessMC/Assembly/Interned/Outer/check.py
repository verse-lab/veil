"""Check the interned Lasso branch controller and the public result correspondence."""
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


def dependency(args, cache, source, *flags):
    if cache:
        return cache.resolve()
    cmd = [sys.executable, "-B", HERE.parent / source, *flags,
           "--qemu", args.qemu, "--trials", str(args.trials)]
    if args.arm_sysroot:
        cmd.extend(["--arm-sysroot", args.arm_sysroot])
    root = None
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            if line.startswith("Build directory: "):
                root = Path(line.partition(": ")[2].strip())
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, cmd)
    if root is None:
        raise RuntimeError(f"No build directory from {source}")
    return root


def build(arch, out, cross, qemu):
    out.mkdir(exist_ok=True)
    asm, exe = out / "branches.s", out / "test"
    body = image._actions(HERE / arch / "Branches.s", arch)
    asm.write_text(".text\n.balign 4\n.globl lasso_branches\n.type lasso_branches,%function\n"
                   + body + ".size lasso_branches,.-lasso_branches\n"
                   + '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-static"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}"])
    subprocess.run(["clang", *flags, asm, HERE / "Test.c", "-o", exe], check=True)
    subprocess.run([*([qemu] if cross else []), exe], check=True)
    image.bind(arch, exe, out, "lasso_branches", body, asm)
    quote = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
    quote = quote.replace("GenericLace.Native.", "GenericLasso.Interned.")
    (out / "BranchImage.lean").write_text(quote.replace("LaceImage", "BranchImage"))
    return body


def render(arch, out, name, body):
    src = (HERE / f"{name}.lean.in").read_text()
    text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], src)
    target = out / f"Outer{name}.lean"
    target.write_text(dfs.render(arch, text, body.splitlines()))
    return target


def check(arch, out, cross, args, common, paths):
    body = build(arch, out, cross, args.qemu)
    search = os.pathsep.join([str(out), common, str(args.prune_root / arch),
                              str(args.path_root / arch), paths])
    library.compile_module(out / "BranchImage.lean", out, search, quiet=True)
    verify_proofs(arch, out, search, body)


def verify_cross(arch, out, search, body):
    for name in ("CrossCycle", "CrossRead", "CrossRun", "CrossTransfer"):
        library.compile_module(render(arch, out, name, body), out, search, quiet=True)


def verify_top(arch, out, search, body):
    """Compile the two-route theorems after both machine libraries are available."""
    for name in ("Complete", "Link", "Adapter", "Installed", "Binary", "Provider"):
        library.compile_module(render(arch, out, name, body), out, search)


def verify_proofs(arch, out, search, body):
    for name in ("Controller", "Branch", "Intern", "Stem", "StemReady"):
        library.compile_module(render(arch, out, name, body), out, search, quiet=True)
    verify_cross(arch, out, search, body)
    audit = out / "AuditOuter.lean"
    audit.write_text(f"""import OuterVeil
import OuterResult
import OuterBranch
import OuterCrossTransfer
import OuterIntern
import OuterStemReady
open Lean GenericLasso.Interned.Outer GenericLasso.Interned.{arch}.Outer in
run_meta do
  for decl in [``Search.executes, ``Pool.Closed.executes, ``linked_seed, ``linked_step,
               ``linked_branches, ``linked_branch, ``candidate_path, ``linked_stem,
               ``Prepared.execute_candidate, ``Finish.of_verdict, ``checkSplit_of_search,
               ``Backend.Branches.exact, ``Backend.Check.exact, ``Backend.Check.count,
               ``Backend.FairRun.exact, ``Backend.Check.no_retry, ``Backend.FairRun.pruning,
               ``Cross.Task.accepted, ``Cross.Task.empty, ``Cross.checkFair_of_cross,
               ``Cross.Check.run, ``Cross.Issued.run, ``Cross.Returned.read, ``Cross.report, ``Cross.run_check,
               ``Run.exact, ``Run.empty_unsat, ``Run.nonEmpty_sat] do
    let used ← collectAxioms decl
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms in {{decl}}: {{used}}"
    IO.println s!"{arch} {{decl}} uses {{used}}"
""")
    library.compile_module(audit, out, search)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path)
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument("--trials", type=int, default=1024)
    parser.add_argument("--prune-root", type=Path, help="reuse a completed Prune/check.py --with-pass root")
    parser.add_argument("--path-root", type=Path, help="reuse a completed Path/verify.py root")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    if args.trials < 1:
        parser.error("--trials must be positive")
    targets = {native: None}
    if args.arm_sysroot and native == "X64":
        targets["Arm64"] = args.arm_sysroot.resolve()
    args.prune_root = dependency(args, args.prune_root, "Prune/check.py", "--with-pass")
    args.path_root = dependency(args, args.path_root, "Path/verify.py")
    paths = {arch: library.prepare(arch) for arch in targets}
    root = Path(tempfile.mkdtemp(prefix="lasso-outer-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    common = os.pathsep.join(map(str, (root, args.prune_root, args.path_root)))
    for module in ("OuterSearch", "OuterMap", "OuterPool", "OuterSplit", "OuterBranches",
                   "OuterFair", "OuterVeil", "OuterWitness", "OuterHit", "OuterResult", "OuterCross", "OuterDijkstra",
                   "Interner", "Branch", "../Prune/Pending/StemDomain",
                   "../Prune/Pending/StemSnapshot"):
        source = (HERE / f"{module}.lean").resolve()
        library.compile_module(source, root, common + os.pathsep + paths[native])
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(check, arch, root / arch, cross, args, common, paths[arch])
                for arch, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
