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
            ("Validate", "lasso_validate"), ("Driver", "lasso_report"), ("Builder", "lasso_reconstruct")]
COMMON = ["WitnessPick", "WitnessQueue", "WitnessAppend", "WitnessRestore", "WitnessCursor",
          "WitnessWindow", "WitnessSearch", "WitnessReuse", "WitnessStitch", "WitnessControl", "WitnessCapacity", "WitnessSteps", "WitnessProbe", "WitnessEmit",
          "WitnessResult", "WitnessFair", "WitnessValidate", "WitnessShape", "WitnessSummary", "WitnessWalker", "WitnessReport", "WitnessVerdict", "WitnessDriver", "WitnessRun", "WitnessPlan", "WitnessBuilder", "WitnessMatch", "WitnessRoute", "WitnessTransfer"]
PROOFS = [*ROUTINES[:-2], ("Wrapper", "lasso_report_abi"), ("DriverShape", "lasso_report_shape"), ("Search", "lasso_bfsFindPath"), ("Compose", "lasso_bfs_with_handlers"),
          ("Route", "lasso_stitchCycleAt"), ("Report", "lasso_validationWalk"),
          ("DriverSend", "lasso_report_accept"), ("DriverStart", "lasso_report_start"), ("DriverRoute", "lasso_report_route"),
          ("DriverInvoke", "lasso_report_invoke"), ("DriverComplete", "lasso_buildResult"),
          ("DriverCompose", "lasso_buildResult_with_handler"), ("BuilderWrapper", "lasso_reconstruct_abi"),
          ("BuilderStitch", "lasso_reconstruct_stitch"),
          ("BuilderBfs", "lasso_reconstruct_bfs"),
          ("BuilderProbe", "lasso_reconstruct_probe"),
          ("BuilderEmit", "lasso_reconstruct_emit"),
          ("BuilderDispatch", "lasso_reconstruct_dispatch"),
          ("BuilderReplies", "lasso_reconstruct_replies"),
          ("BuilderTest", "lasso_reconstruct_test"),
          ("BuilderSeed", "lasso_reconstruct_seed"),
          ("BuilderRun", "lasso_reconstruct_run"),
          ("BuilderRow", "lasso_reconstruct_row"),
          ("BuilderExpand", "lasso_reconstruct_expand"),
          ("BuilderMatch", "lasso_reconstruct_match"),
          ("BuilderSearch", "lasso_reconstruct_search"),
          ("BuilderLaunch", "lasso_reconstruct_launch"),
          ("BuilderContract", "lasso_reconstruct_contract"),
          ("BuilderRelease", "lasso_reconstruct_release"),
          ("BuilderAppend", "lasso_reconstruct_append"),
          ("BuilderFirst", "lasso_reconstruct_first"),
          ("BuilderConnector", "lasso_reconstruct_connector"),
          ("BuilderFinish", "lasso_reconstruct_finish"),
          ("BuilderRoute", "lasso_reconstruct_route"),
          ("BuilderComplete", "lasso_reconstruct"),
          ("BuilderTransfer", "lasso_reconstruct_transfer")]


def handoff(arch):
    """Wrapper appended after the existing images, including all Path routines."""
    return dfs.pass_asm.emit(arch, "Path/Handoff.txt", "handoff").replace(
        "handoff_lasso_begin_report:", "lasso_begin_report:")


def render_handoff(arch, out, body):
    """Instantiate the wrapper proof against the full image and label addresses."""
    for stem in ("Handoff", "ABI", "Adapter"):
        text = (HERE / f"Builder{stem}.lean.in").read_text()
        text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], text, flags=re.S)
        (out / f"PathBuilder{stem}.lean").write_text(dfs.render(arch, text, body.splitlines()))


def program(arch):
    body = "".join(image._actions((HERE.parent / "Select" if stem == "Select" else HERE)
                                  / arch / (stem + ".s"), arch) for stem, _ in ROUTINES[:-2])
    body += dfs.pass_asm.emit(arch, "Path/Driver.txt", "report")
    body += dfs.pass_asm.emit(arch, "Path/Builder.txt", "reconstruct")
    return body


def build(arch, out, cross):
    asm, exe = out / "path.s", out / "test"
    body = program(arch)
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
        if stem in ("Wrapper", "BuilderWrapper"):
            # Instantiate the DFS prologue, dispatch and epilogue for the
            # same ABI header at offsets 0 and 32. The body is a separate proof.
            prefix = "Builder" if stem == "BuilderWrapper" else ""
            controller = "reconstruct" if prefix else "report"
            ns = ".Path.Build" if prefix else ".Path"
            sites = ("probe", "expand", "initial") if prefix else ("stem", "loop", "shape")
            for src, dst in [("Proof", "Wrapper"), ("State", "State")]:
                text = (HERE.parent / "Boundary" / arch / (src + ".lean.in")).read_text()
                text = text.replace("PassImage", "PathImage").replace("BoundaryProof", f"Path{prefix}Wrapper")
                for keyword in ["namespace", "end"]:
                    header = f"{keyword} GenericLasso.Interned.{arch}"
                    text = text.replace(header + "\n", header + ns + "\n")
                for original, site in [("retain", sites[0]), ("flush", sites[1]), ("root", sites[2]),
                                       ("return", "return"), ("empty", "empty"), ("full", "full")]:
                    text = text.replace(f'"pass_{original}"', f'"{controller}_{site}"')
                text = text.replace("lasso_pass", f"lasso_{controller}").replace("linked_pass", f"linked_{controller}_abi")
                (out / f"Path{prefix}{dst}.lean").write_text(dfs.render(arch, text, body.splitlines()))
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


def verify(arch, root, paths, cross, qemu, trials):
    out = root / arch
    out.mkdir()
    exe, body = build(arch, out, cross)
    cmd = [*([qemu] if cross else []), exe]
    subprocess.run(cmd, check=True)
    data = "".join(params + "\n" for params, _ in trials)
    actual = subprocess.check_output([*cmd, "trial"], input=data, text=True).splitlines()
    for i, ((_, expected), output) in enumerate(zip(trials, actual, strict=True)):
        if expected != output:
            raise ValueError(f"{arch} cycle mismatch at seed {i}\nLean {expected}\nAssembly {output}")
    print(f"{arch} matched stitchCycleAt on {len(actual)} searches", flush=True)
    render(arch, out, body)
    paths = os.pathsep.join([str(root), str(out), paths])
    library.compile_module(HERE.parent / "Encoding" / f"PassEncoding{arch}.lean", out, paths, quiet=True)
    library.compile_module(out / "PathImage.lean", out, paths, quiet=True)
    verify_proofs(arch, out, paths)


def verify_proofs(arch, out, paths):
    for stem, _ in PROOFS:
        library.compile_module(out / f"Path{stem}.lean", out, paths, quiet=True)
        if stem in ("Wrapper", "BuilderWrapper"):
            library.compile_module(out / ("Path" + stem.replace("Wrapper", "State.lean")), out, paths, quiet=True)
    names = ", ".join(f"``{'Build.' if stem.startswith('Builder') else ''}linked_{name.removeprefix('lasso_')}" for stem, name in PROOFS)
    imports = "import WitnessVerdict\n" + "".join(f"import Path{stem}\n" for stem, _ in PROOFS)
    src = out / "AuditPath.lean"
    src.write_text(imports + f"""
open Lean GenericLasso.Interned.{arch}.Path GenericLasso.Interned.Path in
run_meta do
  for decl in [{names}, ``Stitch.Snapshot.result_eq, ``Validate.check_iff, ``Validate.build_iff, ``linked_report, ``Build.linked_reconstruct_with_handler] do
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
    parser.add_argument("--trials", type=int, default=1024)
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
    data = subprocess.check_output(["lean", "--run", HERE / "Cycle.lean", str(args.trials)],
        env={**os.environ, "LEAN_PATH": common}, text=True)
    trials = [line.split("|") for line in data.splitlines()]
    if len(trials) != args.trials:
        raise ValueError("unexpected number of Lean witness trials")
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, a, root, paths[a], cross, args.qemu, trials) for a, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
