"""Check the recursive witness searches against their linked instruction bytes."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import os
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as dfs
from check import image, library

ROUTINES = [("Pick", "lasso_pick"), ("Enqueue", "lasso_enqueue"), ("Restore", "lasso_restore"),
            ("Bfs", "lasso_bfs"), ("Stitch", "lasso_stitch"), ("Probe", "lasso_probe"), ("Emit", "lasso_emit"),
            ("Shape", "lasso_shape"), ("Select", "lasso_select"), ("Accept", "lasso_accept"),
            ("Validate", "lasso_validate"), ("Driver", "lasso_report")]
COMMON = ["WitnessPick", "WitnessQueue", "WitnessAppend", "WitnessRestore", "WitnessCursor",
          "WitnessWindow", "WitnessSearch", "WitnessReuse", "WitnessStitch", "WitnessControl", "WitnessCapacity", "WitnessSteps", "WitnessProbe", "WitnessEmit",
          "WitnessResult", "WitnessFair", "WitnessValidate", "WitnessShape", "WitnessSummary", "WitnessWalker", "WitnessReport", "WitnessVerdict", "WitnessDriver", "WitnessRun", "WitnessPlan"]
PROOFS = [*ROUTINES[:-1], ("Wrapper", "lasso_report_abi"), ("DriverShape", "lasso_report_shape"), ("Search", "lasso_bfsFindPath"), ("Compose", "lasso_bfs_with_handlers"),
          ("Route", "lasso_stitchCycleAt"), ("Report", "lasso_validationWalk"),
          ("DriverSend", "lasso_report_accept"), ("DriverStart", "lasso_report_start"), ("DriverRoute", "lasso_report_route"),
          ("DriverInvoke", "lasso_report_invoke"), ("DriverComplete", "lasso_buildResult"),
          ("DriverCompose", "lasso_buildResult_with_handler")]


def build(arch, out, cross):
    asm, exe = out / "path.s", out / "test"
    body = "".join(image._actions((HERE.parent / "Select" if stem == "Select" else HERE)
                                  / arch / (stem + ".s"), arch) for stem, _ in ROUTINES[:-1])
    body += dfs.pass_asm.emit(arch, "Path/Driver.txt", "report")
    decls = "".join(f".globl {f}\n.type {f},%function\n" for _, f in ROUTINES)
    sizes = "".join(f".size {f},.-{f}\n" for _, f in ROUTINES)
    asm.write_text(".text\n.balign 4\n" + decls + body + sizes +
                   '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-static"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}"])
    subprocess.run(["clang", *flags, asm, HERE / "Test.c", "-o", exe], check=True)
    image.bind(arch, exe, out, ROUTINES[0][1], body, asm)
    quote = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
    quote = quote.replace("GenericLace.Native.", "GenericLasso.Interned.")
    (out / "PathImage.lean").write_text(quote.replace("LaceImage", "PathImage"))
    return exe, body


def render(arch, out, body):
    for stem, _ in PROOFS:
        if stem == "Wrapper":
            # Instantiate the DFS prologue, dispatch and epilogue for the
            # same ABI header at offsets 0 and 32. The body is a separate proof.
            for src, dst in [("Proof", "Wrapper"), ("State", "State")]:
                text = (HERE.parent / "Boundary" / arch / (src + ".lean.in")).read_text()
                text = text.replace("PassImage", "PathImage").replace("BoundaryProof", "PathWrapper")
                for keyword in ["namespace", "end"]:
                    header = f"{keyword} GenericLasso.Interned.{arch}"
                    text = text.replace(header + "\n", header + ".Path\n")
                for original, site in [("retain", "stem"), ("flush", "loop"), ("root", "shape"),
                                       ("return", "return"), ("empty", "empty"), ("full", "full")]:
                    text = text.replace(f'"pass_{original}"', f'"report_{site}"')
                text = text.replace("lasso_pass", "lasso_report").replace("linked_pass", "linked_report_abi")
                (out / f"Path{dst}.lean").write_text(dfs.render(arch, text, body.splitlines()))
            continue
        if stem == "Select":
            # Instantiate the DFS selector proof against the witness image.
            text = (HERE.parent / "Select" / arch / "Proof.lean.in").read_text()
            text = text.replace("PassImage", "PathImage")
            for keyword in ["namespace", "end"]:
                header = f"{keyword} GenericLasso.Interned.{arch}"
                text = text.replace(header + "\n", header + ".Path\n")
            (out / "PathSelect.lean").write_text(dfs.render(arch, text, body.splitlines()))
            continue
        src = HERE / (stem + ".lean.in")
        text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], src.read_text())
        (out / f"Path{stem}.lean").write_text(dfs.render(arch, text, body.splitlines()))


def verify(arch, root, paths, cross, qemu):
    out = root / arch
    out.mkdir()
    exe, body = build(arch, out, cross)
    subprocess.run([*([qemu] if cross else []), exe], check=True)
    render(arch, out, body)
    paths = os.pathsep.join([str(root), str(out), paths])
    library.compile_module(HERE.parent / "Encoding" / f"PassEncoding{arch}.lean", out, paths, quiet=True)
    library.compile_module(out / "PathImage.lean", out, paths, quiet=True)
    for stem, _ in PROOFS:
        library.compile_module(out / f"Path{stem}.lean", out, paths, quiet=True)
        if stem == "Wrapper":
            library.compile_module(out / "PathState.lean", out, paths, quiet=True)
    names = ", ".join(f"``linked_{name.removeprefix('lasso_')}" for _, name in PROOFS)
    imports = "import WitnessVerdict\n" + "".join(f"import Path{stem}\n" for stem, _ in PROOFS)
    src = out / "AuditPath.lean"
    src.write_text(imports + f"""
open Lean GenericLasso.Interned.{arch}.Path GenericLasso.Interned.Path in
run_meta do
  for decl in [{names}, ``Stitch.Snapshot.result_eq, ``Validate.check_iff, ``Validate.build_iff, ``linked_report] do
    let used ← collectAxioms decl
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms in {{decl}}: {{used}}"
    IO.println s!"{arch} {{decl}} uses {{used}}"
""")
    library.compile_module(src, out, paths)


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
    root = Path(tempfile.mkdtemp(prefix="lasso-path-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    common = os.pathsep.join([str(root), paths[native]])
    library.compile_module(HERE.parent / "Scan/Scan.lean", root, common, quiet=True)
    library.compile_module(HERE.parent / "Stack/Stack.lean", root, common, quiet=True)
    library.compile_module(HERE.parent / "Select/Select.lean", root, common, quiet=True)
    library.compile_module(HERE.parent / "Select/Input.lean", root, common, quiet=True)
    library.compile_module(HERE.parent / "Boundary/Boundary.lean", root, common, quiet=True)
    for module in COMMON:
        library.compile_module(HERE / f"{module}.lean", root, common)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, a, root, paths[a], cross, args.qemu) for a, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
