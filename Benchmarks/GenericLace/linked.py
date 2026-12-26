"""Extract the bitmap function and all 13 action leaves from a linked ELF."""

import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ActionCodegen"))
sys.path.insert(0, str(HERE.parents[1] / "Veil/Core/Tools/Assembly"))
from elf import function
from binary import linked_bytes
from cases import CASES
from certificate import certificate

def adapter(tag):
    text = (HERE / "Adapter.lean.in").read_text()
    if tag == "simple":
        return (text.replace("@MODEL@", "BoolProgSimple").replace("@INIT@", "15")
                .replace("@FAILURES@", "[]").replace("@FIELDS@", "v0 v1 v2 v3")
                .replace("@SPLIT@", "cases v0"))
    conditions = """(if s.eat0 && s.eat1 then [`mutex01] else []) ++
      (if s.eat1 && s.eat2 then [`mutex12] else []) ++
      (if s.eat2 && s.eat0 then [`mutex20] else [])"""
    return (text.replace("@MODEL@", "BoolProgPhilosophers").replace("@INIT@", "7")
            .replace("@FAILURES@", conditions).replace("@FIELDS@", "a b c d e f x y z")
            .replace("@SPLIT@", "cases x <;> cases y <;> cases z"))


exe, dest = map(Path, sys.argv[1:])
obj = Path(str(exe) + ".d")
with exe.open("rb") as f:
    machine = int.from_bytes(f.read(20)[18:20], "little")
isa = {62: "X64", 183: "Arm64"}[machine]
arch = {"X64": "x86_64", "Arm64": "aarch64"}[isa]
models = {tag: json.loads((obj / f"{tag}.json").read_text()) for tag in ("simple", "philosophers")}
rules = [r for m in models.values() for r in m["rules"]]
bodies = linked_bytes({"rules": rules}, arch, exe)
offset = 0
for tag, model in models.items():
    end = offset + len(model["rules"])
    proof = certificate(model, CASES[tag], isa, bodies=bodies[offset:end])
    (dest / tag).mkdir(parents=True, exist_ok=True)
    (dest / tag / f"Check{isa}.lean").write_text("import Engine\n" + proof + adapter(tag))
    offset = end
_, address, code = function(exe, machine, "lace_mark")
if not code or (isa == "Arm64" and address % 4):
    raise ValueError("Empty or misaligned mark function")
template = (HERE / "LinkedMark.lean.in").read_text()
(dest / "LinkedMark.lean").write_text(template.replace("@ISA@", isa)
    .replace("@BYTES@", str(list(code))).replace("@ADDRESS@", hex(address)))
print(isa)
