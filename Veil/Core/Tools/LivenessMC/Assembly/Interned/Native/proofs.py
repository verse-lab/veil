"""Check the composition of the interned Lasso routines at their linked addresses."""

from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check as dfs

MODULES = ("Search", "Validation", "Cycle", "Split", "Recovery", "Branches", "Check", "Read", "Decode", "Fair", "Seed", "Binary", "Bridge")


def verify(arch, out, paths):
    for name in MODULES:
        src = (HERE / f"{name}.lean.in").read_text()
        text = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if arch == "X64" else m[2], src)
        target = out / f"Native{name}.lean"
        target.write_text(dfs.render(arch, text, []))
        dfs.library.compile_module(target, out, paths)
