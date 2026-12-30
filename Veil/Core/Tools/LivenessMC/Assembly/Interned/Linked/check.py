"""Bind Lasso search, witness and branch proofs to a single linked ELF."""

from concurrent.futures import ThreadPoolExecutor
import argparse
import ast
import importlib.util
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
import check as dfs
from check import image, library


def driver(name, file):
    """Reuse the independent proof drivers without changing their modules."""
    loader = importlib.util.spec_from_file_location(name, BASE / file)
    obj = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(obj)
    return obj


prune = driver("lasso_prune", "Prune/check.py")
path = driver("lasso_path", "Path/verify.py")
outer = driver("lasso_outer", "Outer/check.py")
dijkstra = driver("lasso_cross", "Cross/verify.py")
native_proofs = driver("lasso_native", "Native/proofs.py")


def labels(body):
    return [line[:-1] for line in body.splitlines() if line.endswith(":")]


def rename(text, replacements):
    return re.sub(r"[a-zA-Z_][a-zA-Z0-9_]*", lambda m: replacements.get(m[0], m[0]), text)


def function(names, body):
    decls = "".join(f".globl {f}\n.type {f},%function\n" for f in names)
    sizes = "".join(f".size {f},.-{f}\n" for f in names)
    return decls + body + sizes


def sections(arch, out):
    """The tag on the full image and the component symbol sizes are
    assembler directives only. Kraken's program includes every instruction."""
    driver = dfs.pass_asm.emit(arch)
    chunks = [("lasso_" + op, image._actions(BASE / folder / arch / f"{stem}.s", arch))
              for folder, (op, stem, _, _) in dfs.ROUTINES.items()]
    code = driver + "".join(body for _, body in chunks)
    queue = prune.program(arch)
    drive = dfs.pass_asm.emit(arch, "Prune/Drive.txt", "drive")
    search = code + queue + drive
    (out / "pass.s").write_text(code)
    (out / "drive.s").write_text(drive)
    routines = ["lasso_offer", "lasso_next", "lasso_filter", "lasso_restart", "lasso_capture"]
    dfs_text = driver + "".join(function([n], body) for n, body in chunks)
    text = function(["lasso_pass"], dfs_text) + function(routines, queue) + function(["lasso_drive"], drive)
    (out / "search.s").write_text(function(["lasso_search_image"], "lasso_search_image:\n" + text))

    original = path.program(arch)
    branches = image._actions(outer.HERE / arch / "Branches.s", arch)
    # Both programs have a local copy of the packed selector. Change its
    # labels and every local use, keeping the proof's instruction indices.
    used = set(labels(search) + labels(branches))
    renamed = {n: "path_" + n for n in labels(original) if n in used}
    witness = rename(original, renamed)
    if labels(witness) != [renamed.get(n, n) for n in labels(original)]:
        raise ValueError("unexpected label rewriting")
    names = [renamed.get(n, n) for _, n in path.ROUTINES]
    (out / "path.s").write_text(function(names, witness))
    (out / "branches.s").write_text(function(["lasso_branches"], branches))
    complete = search + witness + branches
    handoff = path.handoff(arch)
    (out / "handoff.s").write_text(function(["lasso_begin_report"], handoff))
    full = complete + handoff
    crossing, _ = dijkstra.program(arch)
    (out / "cross.s").write_text(function(["lasso_cross", "lasso_cross_update"], crossing))
    single = full + crossing
    if len(labels(single)) != len(set(labels(single))):
        raise ValueError("duplicate label in combined image")
    assembly = "".join((out / f"{part}.s").read_text() for part in ("search", "path", "branches"))
    assembly = function(["lasso_combined"], "lasso_combined:\n" + assembly) + (out / "handoff.s").read_text()
    assembly = function(["lasso_full"], "lasso_full:\n" + assembly) + (out / "cross.s").read_text()
    (out / "combined.s").write_text(".text\n.balign 4\n" +
        function(["lasso_single"], "lasso_single:\n" + assembly) +
        '.section .note.GNU-stack,"",%progbits\n')
    programs = {
        "CombinedImage": ("lasso_combined", complete, None),
        "HandoffImage": ("lasso_full", full, None),
        "DijkstraImage": ("lasso_cross", crossing, None),
        "SingleImage": ("lasso_single", single, None),
        "DriveImage": ("lasso_search_image", search, 0),
        "PassImage": ("lasso_pass", code, 0),
        "PruneImage": ("lasso_offer", queue, len(code.splitlines())),
        "PathImage": (names[0], witness, len(search.splitlines())),
        "BranchImage": ("lasso_branches", branches, len((search + witness).splitlines())),
    }
    return programs, original, renamed


def build(arch, out, cross):
    out.mkdir(parents=True, exist_ok=True)
    programs, original, renamed = sections(arch, out)
    exe = out / "test"
    flags = ["-DVEIL_LASSO_HANDOFF", "-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-static"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}"])
    # The existing tests run as separate commands of the same executable.
    sources = []
    for group, folder in (("pass", BASE), ("search", prune.HERE),
                          ("path", path.HERE), ("branches", outer.HERE), ("cross", dijkstra.HERE)):
        test = (folder / "Test.c").read_text()
        # A renamed C main no longer has the implicit return of zero.
        test = test.replace("int main(", f"int test_{group}(", 1).rstrip()
        if not test.endswith("}"):
            raise ValueError(f"{folder}: expected main as the final function")
        src = out / f"test_{group}.c"
        src.write_text(test[:-1] + "    return 0;\n}\n")
        sources.extend(["-I", folder, src])
    subprocess.run(["clang", *flags, out / "combined.s", HERE / "Test.c",
                    *sources, prune.HERE / "Recheck.c", "-o", exe], check=True)

    for name, (symbol, body, offset) in programs.items():
        image.bind(arch, exe, out, symbol, body, out / "combined.s")
        text = (out / "LaceImage.lean").read_text().replace("import Encoding", "import PassEncoding")
        text = text.replace("GenericLace.Native.", "GenericLasso.Interned.")
        text = text.replace("maxHeartbeats 4000000", "maxHeartbeats 32000000")
        text = text.replace("maxRecDepth 8192", "maxRecDepth 32768")
        text = text.replace("public import PassEncoding", "public import LinkedSize\npublic import PassEncoding")
        text = text.replace("no_overflow := by decide +kernel",
            "no_overflow := by rw [GenericLasso.Interned.LinkedSize.size]; decide +kernel")
        if name == "SingleImage":
            split = len(programs["HandoffImage"][1].splitlines())
            text = text.replace("public import PassEncoding",
                "public import HandoffImage\npublic import DijkstraImage\npublic import PassEncoding")
            text = re.sub(r"def code : Program := ⸨prog\|.*?⸩",
                "def code : Program := HandoffImage.code ++ DijkstraImage.code", text, flags=re.S)
            if arch == "X64":
                text = re.sub(r"def widths .*\ndef width .*", f"def width (i : Nat) := "
                    f"if i < {split} then HandoffImage.width i else DijkstraImage.width (i - {split})", text)
                text = text.replace("instrSize_pos _ := Nat.le_max_left _ _",
                    "instrSize_pos i := by unfold width; split; exact HandoffImage.layout.instrSize_pos i; "
                    f"exact DijkstraImage.layout.instrSize_pos (i - {split})")
        elif name == "HandoffImage":
            split = len(programs["CombinedImage"][1].splitlines())
            text = text.replace("public import PassEncoding", "public import CombinedImage\npublic import PassEncoding")
            quote = re.search(r"def code : Program := ⸨prog\|(.*?)⸩", text, flags=re.S)
            trailing = "\n".join(quote[1].strip().splitlines()[split:])
            definition = ("def wrapper : Program := ⸨prog|\n" + trailing + "\n⸩\n\n"
                          "def code : Program := CombinedImage.code ++ wrapper")
            text = text[:quote.start()] + definition + text[quote.end():]
            if arch == "X64":
                text = text.replace("def width (i : Nat) := max 1 (widths[i]?.getD 0)",
                    f"def width (i : Nat) := if i < {split} then CombinedImage.width i else max 1 (widths[i]?.getD 0)")
                text = text.replace("instrSize_pos _ := Nat.le_max_left _ _",
                    "instrSize_pos i := by unfold width; split <;> exact Nat.le_max_left _ _")
        elif arch == "X64" and name != "DijkstraImage":
            # Use one width schedule across all projections. Packed nibbles
            # avoid quadratic reduction of list indexing in the Lean kernel.
            if name == "CombinedImage":
                widths = ast.literal_eval(re.search(r"def widths : List Nat := (.*)", text)[1])
                if any(w < 0 or w > 15 for w in widths):
                    raise ValueError("x86 instruction length outside architectural range")
                packed = sum(w << (4 * i) for i, w in enumerate(widths))
                (out / "CombinedWidth.lean").write_text(f"""module
@[expose] public section
namespace CombinedWidth
def widths : Nat := {packed:#x}
def width (i : Nat) := max 1 ((widths >>> (4 * i)) % 16)
end CombinedWidth
""")
            index = "i" if not offset else f"(i + {offset})"
            text = text.replace("public import PassEncoding", "public import CombinedWidth\npublic import PassEncoding")
            text = re.sub(r"def widths .*\ndef width .*", f"def width (i : Nat) := CombinedWidth.width {index}", text)
        if name == "CombinedImage":
            # Quote and check the three segments separately. Their concatenation
            # is checked again by the whole-program encoder against the ELF.
            text = text.replace("public import PassEncoding",
                "public import DriveImage\npublic import PathImage\npublic import BranchImage\npublic import PassEncoding")
            text = re.sub(r"def code : Program := ⸨prog\|.*?⸩",
                "def code : Program := DriveImage.code ++ PathImage.code ++ BranchImage.code", text, flags=re.S)
        (out / f"{name}.lean").write_text(text.replace("LaceImage", name))
    path.render(arch, out, original)
    for src in out.glob("Path*.lean"):
        if src.name != "PathImage.lean":
            src.write_text(rename(src.read_text(), renamed))
    print(f"{arch} linked {len(programs['SingleImage'][1].splitlines())} directives in {exe}", flush=True)
    return exe, programs


def reference(paths, trials):
    def run(src):
        lines = subprocess.check_output(["lean", "--run", src, str(trials)], text=True,
            env={**os.environ, "LEAN_PATH": paths}).splitlines()
        if len(lines) != trials:
            raise ValueError(f"{src.name} generated {len(lines)} traces instead of {trials}")
        return lines

    cycles = [line.split("|") for line in run(path.HERE / "Cycle.lean")]
    return (run(BASE / "Oracle.lean"), run(prune.HERE / "Recheck.lean"), run(dijkstra.HERE / "Oracle.lean"),
            "".join(params + "\n" for params, _ in cycles), [cycle for _, cycle in cycles])


def exercise(arch, exe, cross, qemu, expected):
    cmd = [*([qemu] if cross else []), exe]
    for suite in ("search", "path", "branches"):
        subprocess.run([*cmd, suite], check=True)

    def verify(suite, arg, traces, data=None):
        actual = subprocess.check_output([*cmd, suite, arg], input=data, text=True).splitlines()
        for i, (want, got) in enumerate(zip(traces, actual, strict=True)):
            if want != got:
                raise ValueError(f"{arch} {suite} mismatch at trial {i}\nLean {want}\nAssembly {got}")
        print(f"{arch} {suite} matched Lean for {len(actual)} trials", flush=True)

    passes, searches, crossings, data, cycles = expected
    verify("pass", str(len(passes)), passes)
    verify("search", str(len(searches)), searches)
    verify("path", "trial", cycles, data)
    verify("cross", str(len(crossings)), crossings)


def mutation_tests(arch, exe, out, programs):
    """Faults in any of the three ranges must invalidate the full quotation."""
    machine = image.TARGETS[arch][1]
    full, body, _ = programs["SingleImage"]
    original = bytearray(exe.read_bytes())
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tmp = Path(tmp)
        changed = tmp / "changed"
        for symbol in ("lasso_search_image", "lasso_offer", "lasso_pick", "lasso_branches", "lasso_begin_report", "lasso_cross"):
            offset, _, _ = image.function(exe, machine, symbol)
            original[offset] ^= 1
            changed.write_bytes(original)
            original[offset] ^= 1
            try:
                image.bind(arch, changed, tmp, full, body, out / "combined.s")
            except ValueError as exc:
                if f"linked {full} does not match" not in str(exc):
                    raise
            else:
                raise ValueError(f"{arch} failed to reject modified {symbol}")
    print(f"{arch} rejected changed search, queue, path, branch, wrapper and crossing bytes", flush=True)


def joined(root, arch, path):
    return os.pathsep.join([str(root / arch), str(root), path])


def verify_image(arch, out, search, programs):
    library.compile_module(BASE / "Encoding" / f"PassEncoding{arch}.lean", out, search, quiet=True)
    if arch == "X64":
        library.compile_module(out / "CombinedWidth.lean", out, search, quiet=True)
    aggregates = ["CombinedImage", "HandoffImage", "SingleImage"]
    for name in [n for n in programs if n not in aggregates] + aggregates:
        library.compile_module(out / f"{name}.lean", out, search, quiet=True)
    src = out / "Combined.lean"
    src.write_text(dfs.render(arch, (HERE / "Combined.lean.in").read_text(), []))
    library.compile_module(src, out, search)
    split = len(programs["CombinedImage"][1].splitlines())
    proof = (f"change i < {split} at hi\n  unfold HandoffImage.width\n  exact ite_eq_left hi"
             if arch == "X64" else "rfl")
    src = out / "Handoff.lean"
    source = (HERE / "Handoff.lean.in").read_text().replace("@WIDTH@", proof)
    src.write_text(dfs.render(arch, source, []))
    library.compile_module(src, out, search)
    src = out / "Single.lean"
    source = (HERE / "Single.lean.in").read_text()
    source = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], source, flags=re.S)
    source = source.replace("@SPLIT@", str(len(programs["HandoffImage"][1].splitlines())))
    src.write_text(dfs.render(arch, source, []))
    library.compile_module(src, out, search)


def common_proofs(root, shared):
    for module in ("Scan/Scan", "Scan/ScanFrame", "Select/Select", "Close", "Pass", "Stack/Stack",
                   "Scan/Region", "Flush/Flush", "Flush/Restore", "Scan/Retained", "Select/Input",
                   "Boundary/Boundary"):
        library.compile_module(BASE / f"{module}.lean", root, shared, quiet=True)
    for module in ("Options", "Queue", "Schedule", "Drain", "Keep", "KeepMemory",
                   "PruneStart", "Order", "CaptureMemory", "BucketSize"):
        library.compile_module(prune.HERE / f"{module}.lean", root, shared, quiet=True)
    for module in path.COMMON:
        library.compile_module(path.HERE / f"{module}.lean", root, shared, quiet=True)


def together(targets, job):
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(job, targets))


def components(root, targets, paths, native, programs):
    def verify_prune(arch):
        out = root / arch
        prune.render(arch, out)
        prune.verify_proofs(arch, out, joined(root, arch, paths[arch]))

    together(targets, verify_prune)
    dfs.verify_pass(root, targets, paths, native, quoted=True)
    prune.verify_controller(root, targets, paths, native)
    together(targets, lambda arch: path.verify_proofs(arch, root / arch, joined(root, arch, paths[arch])))
    shared = os.pathsep.join([str(root), paths[native]])
    for module in ("StemDomain", "StemSnapshot", "StemArena"):
        library.compile_module(prune.HERE / "Pending" / f"{module}.lean", root, shared, quiet=True)
    for module in ("OuterPool", "OuterSplit", "OuterBranches", "OuterFair", "OuterWitness", "OuterHit",
                   "OuterResult", "OuterCross", "OuterDijkstra", "OuterVeil", "Interner", "Branch"):
        library.compile_module(outer.HERE / f"{module}.lean", root, shared, quiet=True)

    dijkstra.verify_common(root, shared)

    def verify_outer(arch):
        out = root / arch
        search = joined(root, arch, paths[arch])
        body = programs[arch]["BranchImage"][1]
        outer.verify_proofs(arch, out, search, body)
        path.render_handoff(arch, out, programs[arch]["HandoffImage"][1])
        for stem in ("Handoff", "ABI", "Adapter"):
            library.compile_module(out / f"PathBuilder{stem}.lean", out, search, quiet=True)
        dijkstra.verify_proofs(arch, out, search)
        native_proofs.verify(arch, out, search)
        outer.verify_top(arch, out, search, body)

    together(targets, verify_outer)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path)
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument("--trials", type=int, default=1024)
    parser.add_argument("--images-only", action="store_true",
                        help="run differential tests, prove encodings and embeddings, omit algorithm proofs")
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
    root = Path(tempfile.mkdtemp(prefix="lasso-linked-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    expected = reference(paths[native], args.trials)
    programs = {}
    for arch, cross in targets.items():
        out = root / arch
        exe, programs[arch] = build(arch, out, cross)
        exercise(arch, exe, cross, args.qemu, expected)
        mutation_tests(arch, exe, out, programs[arch])
    library.compile_module(HERE / "LinkedSize.lean", root, paths[native], quiet=True)
    together(targets, lambda arch: verify_image(arch, root / arch,
             joined(root, arch, paths[arch]), programs[arch]))
    if not args.images_only:
        common_proofs(root, os.pathsep.join([str(root), paths[native]]))
        components(root, targets, paths, native, programs)


if __name__ == "__main__":
    main()
