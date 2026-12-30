"""Link and verify the shared online snapshot interner."""
from pathlib import Path
import argparse
import os
import platform
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / 'Assembly'))
import image
import library


def body(isa):
    return image._actions(HERE / f'Intern{isa}.s', isa)


def render(isa, module):
    x = isa == 'X64'
    regs = ('rdi','rsi','rdx','rcx','r8','r9','r10','r11','rax') if x else tuple(
        f'X{i}' for i in range(9))
    source = (HERE / (module+'.lean.in')).read_text()
    for i,reg in enumerate(regs):
        source = source.replace(f'@R{i}@',reg)
    source = source.replace('@ISA@',isa).replace('@CPU@','X64' if x else 'AArch64')
    source = source.replace('@ABI@','SysV' if x else 'AAPCS64')
    lines = body(isa).splitlines()
    source = re.sub(r'@pc:(\w+)@',lambda m:str(lines.index(m[1]+':')),source)
    return re.sub(r'@\{(.*?)\|(.*?)\}@',lambda m:m[1] if x else m[2],source,flags=re.DOTALL)


def bind(isa, out, exe):
    image.bind(isa, exe, out, 'lace_intern', body(isa), HERE / f'Intern{isa}.s')
    src = out / 'LaceImage.lean'
    (out / 'InternImage.lean').write_text(src.read_text().replace('LaceImage','InternImage'))


def build(isa, out, cross):
    asm, exe = out / 'intern.s', out / 'intern'
    asm.write_text('.text\n.balign 4\n.globl lace_intern\n.type lace_intern,%function\n' +
                   body(isa) + '.size lace_intern,.-lace_intern\n' +
                   '.section .note.GNU-stack,"",%progbits\n')
    flags = ['-O2','-Wall','-Wextra','-Werror','-fuse-ld=lld']
    if cross:
        flags.extend(['--target=aarch64-linux-gnu', f'--sysroot={cross}',
                      f"--gcc-toolchain={cross / 'usr'}", '-static'])
    subprocess.run(['clang', *flags, asm, HERE / 'InternTest.c', '-o',exe],check=True)
    return exe


def verify(isa, root, paths, exe, out):
    """Check all proof obligations at the actual addresses of this ELF."""
    bind(isa,out,exe)
    path = os.pathsep.join([str(out),str(root),paths])
    library.compile_module(out / 'InternImage.lean',out,path,quiet=True)
    for module in ['InternHash','InternCompare','InternProbe','InternUpdate','InternLink','InternTableLink']:
        src = out / (module+'.lean')
        src.write_text(render(isa,module))
        library.compile_module(src,out,path,quiet=module!='InternTableLink')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--arm-sysroot', type=Path)
    parser.add_argument('--qemu', default='qemu-aarch64')
    args = parser.parse_args()
    native = {'x86_64':'X64','aarch64':'Arm64'}[platform.machine()]
    targets = {native:None}
    if native == 'X64' and args.arm_sysroot:
        targets['Arm64'] = args.arm_sysroot.resolve()
    paths = {i:library.prepare(i) for i in targets}
    root = Path(tempfile.mkdtemp(prefix='snapshots-',dir=library.CACHE))
    print(f'Build directory: {root}',flush=True)
    library.compile_module(HERE / "Intern.lean",root,paths[native],quiet=True)
    library.compile_module(HERE / 'InternTable.lean',root,os.pathsep.join([str(root),paths[native]]),quiet=True)
    for isa,cross in targets.items():
        out = root/isa
        out.mkdir()
        exe = build(isa,out,cross)
        subprocess.run([*([args.qemu] if cross else []),exe],check=True)
        verify(isa,root,paths[isa],exe,out)


if __name__ == '__main__':
    main()
