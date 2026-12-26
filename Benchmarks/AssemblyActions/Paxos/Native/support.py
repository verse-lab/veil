"""Link and check the routines for Paxos snapshots and invariant evaluation."""
from pathlib import Path
import os
import subprocess
import sys
import fused

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "Veil/Core/Tools/Assembly"))
import image
import library


def build(arch, out, cross, module, protocol=None):
    name = "paxos_" + module.lower()
    src = HERE / arch / (module.lower()+".s")
    body = image._actions(src,arch)
    asm, exe = out / (name+".s"), out / name
    asm.write_text(f".text\n.balign 4\n.globl {name}\n.type {name},%function\n"
                   f"{body}.size {name},.-{name}\n" +
                   '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}", "-static"])
    subprocess.run(["clang", *flags, asm, HERE / f"{module}Test.c", "-o", exe], check=True)
    image.bind(arch, protocol or exe, out, name, body, src)
    source = out / 'LaceImage.lean'
    (out / (module+"Image.lean")).write_text(source.read_text().replace('LaceImage',module+"Image"))
    return exe


def verify(arch, root, paths, cross, qemu, protocol=None):
    out = root / (arch+'State')
    out.mkdir()
    paths = os.pathsep.join([str(out), str(root), paths])
    for module, units in [
        ('Maps', ['MapsCases', 'MapsProof', 'MapsLink']),
        ('Insert', ['InsertCompare', 'InsertStore', 'InsertProof', 'InsertLink']),
        ('Consistent', ['ConsistentVote', 'ConsistentMembers', 'ConsistentQuorum',
                        'ConsistentScan', 'ConsistentLink']),
    ]:
        exe = build(arch,out,cross,module,protocol)
        subprocess.run([*([qemu] if cross else []),exe],check=True)
        library.compile_module(out / f"{module}Image.lean", out, paths, quiet=True)
        for unit in units:
            source = out / (unit + ".lean")
            source.write_text(fused.render(arch,unit))
            library.compile_module(source,out,paths,quiet=unit!=units[-1])
